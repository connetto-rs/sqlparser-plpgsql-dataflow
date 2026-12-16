//! Catalog answers retained by the procedural value analysis.
use core::convert::Infallible;

use sqlparser::{
    ast::{BinaryOperator, DataType, Expr, Function, InTarget, Statement},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_expr_eval::{
    self as eval, Callee, Evaluation, Guarantees, Raises, Resolved, Type,
    sql_values::postgres::{BuiltinType, PgArray, PgValue},
};
use sqlparser_plpgsql::{
    embedded::{NodeKind, embedded_sql},
    namespace::{FunctionKind, Name, Signature, Sql},
};
use sqlparser_plpgsql_dataflow::{Catalog, Ending, Transactions, values};

#[derive(Default)]
struct Schema {
    labels: Vec<String>,
    fields: Vec<(String, Type<u32>)>,
}

impl Schema {
    /// A catalog with an enum, its array, and a composite containing it.
    fn new() -> Self {
        Self {
            labels: vec!["happy".into(), "sad".into()],
            fields: vec![("mood".into(), Type::Catalog(1))],
        }
    }
}

impl Catalog for Schema {
    fn holds_row(&self, _: &Name) -> bool {
        false
    }
    fn written_back(&mut self, _: &Statement) -> Option<Vec<bool>> {
        None
    }
}

/// The selected integer comparison with literal input conversion.
fn comparison(operator: BinaryOperator) -> eval::OperatorCoercions<BinaryOperator, (), u32> {
    eval::OperatorCoercions { operator, left: Some(integer_input()), right: Some(integer_input()) }
}

/// A catalog-selected integer input conversion.
fn integer_input() -> eval::Coercion<(), u32> {
    let target = Type::Builtin(BuiltinType::Integer);
    eval::Coercion {
        target: target.clone(),
        steps: vec![eval::CoercionStep::LiteralInput { type_name: target }],
    }
}

impl eval::Context for Schema {
    type Reference = String;
    type Error = Infallible;
    type Type = u32;
    type Operator = BinaryOperator;
    type Function = ();
    type Cast = ();
    type OperatorFamily = Infallible;

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<String, u32>>, Infallible> {
        let Expr::Identifier(identifier) = expression else { return Ok(None) };
        let identity = match identifier.value.as_str() {
            "mood" => 1,
            "moods" => 2,
            "record" => 3,
            _ => return Ok(None),
        };
        Ok(Some(Resolved {
            reference: identifier.value.clone(),
            evaluation: Evaluation::unknown(Type::Catalog(identity))
                .with_null(false)
                .with_raises(Raises::Never),
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Infallible> {
        Ok(Vec::new())
    }
    fn has_catalog(&self) -> bool {
        true
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<u32>> {
        if data_type.to_string() == "mood" {
            Some(Type::Catalog(1))
        } else if data_type.to_string() == "mood[]" {
            Some(Type::Catalog(2))
        } else {
            eval::builtin_type(data_type).map(Type::Builtin)
        }
    }

    fn function(&mut self, (): &()) -> Result<Option<Callee<u32>>, Infallible> {
        Ok(Some(Callee::new(
            Some(eval::Builtin::Abs),
            eval::NullInput::Strict,
            eval::NullResult::OnlyOnNullInput,
            eval::Volatility::Immutable,
            eval::CalleeKind::Normal,
            Type::Builtin(BuiltinType::Integer),
            false,
            true,
            false,
            0,
        )))
    }

    fn call_resolution(
        &mut self,
        _: &Expr,
    ) -> Result<Option<eval::CallResolution<(), (), u32>>, Infallible> {
        Ok(Some(eval::CallResolution::Function(eval::CallCoercions {
            function: (),
            arguments: vec![None],
            parameters: None,
        })))
    }

    fn cast(
        &mut self,
        (): &(),
        _: Option<i32>,
    ) -> Result<Option<eval::CastDescription<()>>, Infallible> {
        Ok(Some(eval::CastDescription::Builtin {
            source: BuiltinType::Integer,
            target: BuiltinType::Bigint,
        }))
    }

    fn explicit_cast(
        &mut self,
        expression: &Expr,
        source: &Type<u32>,
    ) -> Result<eval::CastResolution<(), u32>, Infallible> {
        let Expr::Cast { data_type, .. } = expression else {
            return Ok(eval::CastResolution::Unresolved);
        };
        let Some(target) = self.data_type(data_type) else {
            return Ok(eval::CastResolution::Unresolved);
        };
        if target != Type::Builtin(BuiltinType::Bigint) {
            let steps = vec![eval::CoercionStep::LiteralInput { type_name: target.clone() }];
            return Ok(eval::CastResolution::Coercion(eval::Coercion { target, steps }));
        }
        if *source == Type::Builtin(BuiltinType::Boolean) {
            return Ok(eval::CastResolution::Missing);
        }
        let steps = vec![eval::CoercionStep::Function(())];
        Ok(eval::CastResolution::Coercion(eval::Coercion { target, steps }))
    }

    fn explicit_coercion(
        &mut self,
        _: &Type<u32>,
        target: &Type<u32>,
    ) -> Result<eval::CastResolution<(), u32>, Infallible> {
        Ok(eval::CastResolution::Coercion(eval::Coercion {
            target: target.clone(),
            steps: vec![eval::CoercionStep::Function(())],
        }))
    }

    fn case_comparison(
        &mut self,
        _: &Expr,
        _: usize,
    ) -> Result<Option<eval::OperatorCoercions<BinaryOperator, (), u32>>, Infallible> {
        Ok(Some(comparison(BinaryOperator::Eq)))
    }

    fn root_conversion(
        &mut self,
        root: &Expr,
    ) -> Result<Option<eval::Coercion<(), u32>>, Infallible> {
        Ok((root.to_string() == "'42'").then(integer_input))
    }

    fn operator(
        &mut self,
        operator: &BinaryOperator,
    ) -> Result<Option<eval::OperatorDescription<BinaryOperator, (), Infallible, u32>>, Infallible>
    {
        Ok(Some(eval::OperatorDescription::builtin(
            operator.clone(),
            Type::Builtin(BuiltinType::Boolean),
        )))
    }

    fn membership_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<eval::MembershipCoercions<BinaryOperator, (), u32>>, Infallible> {
        let Expr::In { target: InTarget::List(elements), .. } = expression else { return Ok(None) };
        Ok(Some(eval::MembershipCoercions {
            array: None,
            elements: elements
                .iter()
                .map(|_| eval::MembershipElement::Comparison(comparison(BinaryOperator::Eq)))
                .collect(),
        }))
    }

    fn quantified_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<eval::QuantifiedCoercions<BinaryOperator, (), u32>>, Infallible> {
        Ok(Some(eval::QuantifiedCoercions::Scalar {
            comparison: if expression.to_string().contains("mood") {
                eval::OperatorCoercions { operator: BinaryOperator::Eq, left: None, right: None }
            } else {
                comparison(BinaryOperator::Eq)
            },
            elements: eval::QuantifiedElements::Whole,
            array: None,
        }))
    }

    fn range_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<eval::RangeCoercions<BinaryOperator, (), u32>>, Infallible> {
        Ok(Some(eval::RangeCoercions {
            low: comparison(BinaryOperator::GtEq),
            high: comparison(BinaryOperator::LtEq),
        }))
    }

    fn pattern_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<eval::PatternCoercions<BinaryOperator, (), (), u32>>, Infallible> {
        Ok(Some(eval::PatternCoercions {
            operator: BinaryOperator::PGLikeMatch,
            subject: None,
            pattern: None,
            escape: None,
            escape_function: None,
        }))
    }

    fn common_type(
        &mut self,
        kind: eval::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<eval::CommonType<(), u32>>, Infallible> {
        if kind != eval::CommonTypeKind::Case {
            let target = if inputs.iter().any(|input| input.to_string().contains("mood")) {
                Type::Catalog(1)
            } else {
                Type::Builtin(BuiltinType::Integer)
            };
            return Ok(Some(eval::CommonType {
                target: target.clone(),
                inputs: inputs
                    .iter()
                    .map(|_| eval::Coercion { target: target.clone(), steps: Vec::new() })
                    .collect(),
            }));
        }
        Ok(Some(eval::CommonType {
            target: Type::Builtin(BuiltinType::Bigint),
            inputs: inputs
                .iter()
                .map(|_| {
                    eval::Coercion {
                        target: Type::Builtin(BuiltinType::Bigint),
                        steps: vec![eval::CoercionStep::Function(())],
                    }
                })
                .collect(),
        }))
    }

    fn enum_labels(&self, handle: &u32) -> Option<&[String]> {
        (*handle == 1).then_some(self.labels.as_slice())
    }
    fn composite_fields(&self, handle: &u32) -> Option<&[(String, Type<u32>)]> {
        (*handle == 3).then_some(self.fields.as_slice())
    }
    fn array_element(&self, handle: &u32) -> Option<Type<u32>> {
        (*handle == 2).then_some(Type::Catalog(1))
    }
    fn array_type(&self, element: &Type<u32>) -> Option<Type<u32>> {
        (*element == Type::Catalog(1)).then_some(Type::Catalog(2))
    }
}

impl values::Context for Schema {}

/// Evaluate an expression through both the procedural wrapper and its catalog.
fn parity(source: &str) -> Evaluation<u32> {
    let block = embedded_sql(&format!("BEGIN RETURN {source}; END")).unwrap();
    let NodeKind::Return { value: Some(query) } = &block.statements[0].kind else {
        panic!("return expression")
    };
    let signature =
        Signature { name: "f".into(), parameters: Vec::new(), kind: FunctionKind::Plain };
    let mut analysis = values::analyze(
        &block,
        &signature,
        Transactions::Refused,
        Ending::Raises,
        &mut Schema::new(),
        Schema::new(),
    )
    .unwrap();
    let expression =
        Parser::new(&PostgreSqlDialect {}).try_with_sql(source).unwrap().parse_expr().unwrap();
    let expected = eval::evaluate(
        &expression,
        &PostgreSqlDialect {},
        &eval::PostgreSqlOptions::default(),
        &mut Schema::new(),
        &Guarantees::new(),
    )
    .unwrap();
    let actual = analysis.truth_under(Sql::Expression(query), &expression).unwrap().unwrap();
    assert_eq!(actual, expected, "{source}");
    actual
}

#[test]
fn resolved_function_uses_catalog_implementation() {
    assert_eq!(parity("catalog_abs(-7)").constant(), Some(&PgValue::Integer(7)));
}

#[test]
fn explicit_cast_uses_catalog_conversion() {
    let result = parity("7::bigint");
    assert_eq!(result.constant(), Some(&PgValue::Integer(7)));
    assert_eq!(result.ty(), Some(&Type::Builtin(BuiltinType::Bigint)));
}

#[test]
fn missing_explicit_cast_raises_cannot_coerce() {
    let result = parity("true::bigint");
    assert!(result.always_raises());
    assert_eq!(result.raises(), Raises::Only(sqlstate::pg::CANNOT_COERCE));
}

#[test]
fn membership_uses_catalog_input_conversion() {
    assert_eq!(parity("'7' IN (7, 8)").constant(), Some(&PgValue::Boolean(true)));
}

#[test]
fn quantified_comparison_uses_catalog_input_conversion() {
    assert_eq!(parity("'7' = ANY(ARRAY[7, 8])").constant(), Some(&PgValue::Boolean(true)));
}

#[test]
fn range_uses_catalog_input_conversion() {
    assert_eq!(parity("'7' BETWEEN 6 AND 8").constant(), Some(&PgValue::Boolean(true)));
}

#[test]
fn pattern_uses_catalog_operator() {
    assert!(!parity("'abc' LIKE 'a%'").may_be_null());
}

#[test]
fn common_type_preserves_catalog_width() {
    let result = parity("CASE WHEN true THEN 7 ELSE 8 END");
    assert_eq!(result.ty(), Some(&Type::Builtin(BuiltinType::Bigint)));
    assert_eq!(result.constant(), Some(&PgValue::Integer(7)));
}

#[test]
fn enum_input_rejects_unknown_labels() {
    assert!(parity("'missing'::mood").always_raises());
}

#[test]
fn composite_field_preserves_catalog_identity() {
    assert_eq!(parity("(record).mood").ty(), Some(&Type::Catalog(1)));
}

#[test]
fn array_comparison_preserves_element_identity() {
    let result = parity("'happy'::mood = ANY(ARRAY['happy'::mood])");
    assert_eq!(result.constant(), Some(&PgValue::Boolean(true)));
}

#[test]
fn array_constructor_preserves_catalog_identity() {
    assert_eq!(parity("ARRAY[mood]").ty(), Some(&Type::Catalog(2)));
}

#[test]
fn enum_assignment_retains_the_selected_label() {
    let block =
        embedded_sql("DECLARE selected mood := 'happy'::mood; BEGIN RETURN selected; END").unwrap();
    let NodeKind::Return { value: Some(query) } = &block.statements[0].kind else {
        panic!("return expression")
    };
    let signature =
        Signature { name: "f".into(), parameters: Vec::new(), kind: FunctionKind::Plain };
    let mut analysis = values::analyze(
        &block,
        &signature,
        Transactions::Refused,
        Ending::Raises,
        &mut Schema::new(),
        Schema::new(),
    )
    .unwrap();
    let expression = sqlparser_plpgsql::embedded::expression(query);
    let result = analysis.truth_under(Sql::Expression(query), &expression).unwrap().unwrap();
    assert_eq!(result.ty(), Some(&Type::Catalog(1)));
    assert_eq!(result.constant(), Some(&PgValue::Text("happy".into())));
    assert!(!result.may_raise());
}

#[test]
fn array_cast_uses_catalog_element_coercion() {
    let result = parity("ARRAY[7, 8]::bigint[]");
    assert_eq!(
        result.constant(),
        Some(&PgValue::Array(PgArray::new(vec![
            Some(PgValue::Integer(7)),
            Some(PgValue::Integer(8)),
        ])))
    );
    assert!(!result.may_raise());
}

#[test]
fn simple_case_uses_catalog_equality() {
    let result = parity("CASE '7' WHEN 6 THEN 1 WHEN 7 THEN 2 ELSE 3 END");
    assert_eq!(result.constant(), Some(&PgValue::Integer(2)));
    assert!(!result.may_raise());
}

#[test]
fn stored_root_uses_catalog_conversion() {
    let result = parity("'42'");
    assert_eq!(result.constant(), Some(&PgValue::Integer(42)));
    assert_eq!(result.ty(), Some(&Type::Builtin(BuiltinType::Integer)));
    assert!(!result.may_raise());
}
