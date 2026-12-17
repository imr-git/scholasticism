import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLII.1 §§4–8. A quality makes a difference to what its bearer is like in itself. Having a shape,
    for example, is a settled feature of a body. A reference to something else, a process still under
    way, and the extension that gives a body size each require a different analysis. -/
theorem dm_42_1_absolute_perfection {Feature : Type u}
    (quality intrinsicSettledAccident absolute quantitative positiveQuietPerfection mereReference
        mereTransition : Feature → Prop)
    (q : Feature)
    (criterion_for_quality : quality q ↔ intrinsicSettledAccident q ∧ absolute q ∧ ¬ quantitative q)
    (settled_intrinsic_feature : positiveQuietPerfection q → intrinsicSettledAccident q ∧ absolute q)
    (reference_requires_counterpart : mereReference q → ¬ absolute q)
    (transition_differs_from_state : mereTransition q → ¬ intrinsicSettledAccident q)
    : (positiveQuietPerfection q ∧ ¬ quantitative q → quality q) ∧ (quality q → ¬ mereReference q ∧ ¬
        mereTransition q) := by
  classical
  aesop

/-- DM XLII.2 §§1–8. Suárez tests a four-way classification of qualities into acquired dispositions,
    natural capacities, qualities such as heat, and shapes. Its adequacy requires both directions. Every
    item in those classes must qualify its bearer, and every quality must belong to some class. -/
theorem dm_42_2_division_put_to_test {Feature : Type u}
    (quality primarilyEnablesAction primarilyDeterminesCharacter acquiredStateOrDisposition naturalPower
        sensibleQuality shape intrinsicallyQualifies : Feature → Prop)
    (q : Feature)
    (division_by_role : quality q → primarilyEnablesAction q ∨ primarilyDeterminesCharacter q)
    (operative_cases : primarilyEnablesAction q → acquiredStateOrDisposition q ∨ naturalPower q)
    (formal_cases : primarilyDeterminesCharacter q → sensibleQuality q ∨ shape q)
    (classes_qualify : acquiredStateOrDisposition q ∨ naturalPower q ∨ sensibleQuality q ∨ shape q →
        intrinsicallyQualifies q)
    (qualifying_features_are_qualities : intrinsicallyQualifies q → quality q)
    : quality q ↔ acquiredStateOrDisposition q ∨ naturalPower q ∨ sensibleQuality q ∨ shape q := by
  classical
  aesop

/-- DM XLII.3 §§2–5, 9–18. The four classes require a positive feature of a bearer. A weak capacity
    still gives its bearer some ability, so it belongs among powers. Merely lacking an ability supplies
    no such feature. Similar restrictions govern what counts as a disposition, a sensible quality or a
    shape. -/
theorem dm_42_3_positive_power {Feature : Type u}
    (powerClass positiveCapacity absenceOfCapacity weakFaculty strictHabit operativeDisposition
        featureEnablingPerformance sensibleModification intrinsicSensibleQuality bodilyShape
        intrinsicBoundary quality : Feature → Prop)
    (q : Feature)
    (power_confers_capacity : powerClass q → positiveCapacity q)
    (lack_gives_no_capacity : absenceOfCapacity q → ¬ positiveCapacity q)
    (weakness_preserves_capacity : weakFaculty q → powerClass q)
    (acquired_operational_features : strictHabit q ∨ operativeDisposition q → featureEnablingPerformance q)
    (sensible_affection : sensibleModification q → intrinsicSensibleQuality q)
    (bodily_shape : bodilyShape q → intrinsicBoundary q)
    (quality_criteria : featureEnablingPerformance q ∨ powerClass q ∨ intrinsicSensibleQuality q ∨
        intrinsicBoundary q → quality q)
    : ((absenceOfCapacity q → ¬ powerClass q) ∧ (weakFaculty q → positiveCapacity q)) ∧ (strictHabit q ∨
        operativeDisposition q ∨ powerClass q ∨ sensibleModification q ∨ bodilyShape q → quality q) := by
  classical
  aesop

/-- DM XLII.4 §§5–9, 15–24. Suárez classifies a particular simple quality by its primary role. The same
    quality may help produce a further effect and so satisfy several descriptions. That overlap among
    predicates leaves the primary classification of the particular quality intact. -/
theorem dm_42_4_essential_office {Entity : Type u}
    (acquiredOperativeDisposition primarilyImprovesExistingCapacity naturalPower alsoAssistsOperation :
        Entity → Prop)
    (primaryKind samePrimaryRole distinctKinds : Entity → Entity → Prop)
    (q a b : Entity)
    (acquired_readiness : acquiredOperativeDisposition q → primarilyImprovesExistingCapacity q)
    (original_ability : naturalPower q → ¬ primarilyImprovesExistingCapacity q)
    (secondary_role : acquiredOperativeDisposition q ∧ alsoAssistsOperation q)
    (primary_role_unique : primaryKind q a ∧ primaryKind q b → samePrimaryRole a b)
    (kinds_differ_in_role : distinctKinds a b → ¬ samePrimaryRole a b)
    : (alsoAssistsOperation q ∧ ¬ naturalPower q) ∧ (primaryKind q a ∧ distinctKinds a b → ¬ primaryKind q b)
        := by
  classical
  aesop

/-- DM XLII.5 §§7–9, 12–17. Suárez’s preferred argument classifies a quality by what it primarily does.
    It equips its bearer to act or makes the bearer a certain way, with a further division on each side.
    A use that merely accompanies one of these roles supplies no independent fifth class. -/
theorem dm_42_5_exhaustion_by_office {Feature : Type u}
    (quality primarilyEnablesAction primarilyDeterminesCharacter internalOperation innatePrinciple
        acquiredEnablingFeature habitOrDisposition naturalPower boundaryOfMagnitude
        distinctQualitativeFeature figure sensibleQuality : Feature → Prop)
    (q : Feature)
    (division_by_role : quality q → primarilyEnablesAction q ∨ primarilyDeterminesCharacter q)
    (operational_cases : primarilyEnablesAction q → internalOperation q ∨ innatePrinciple q ∨
        acquiredEnablingFeature q)
    (acquired_dispositions : internalOperation q ∨ acquiredEnablingFeature q → habitOrDisposition q)
    (original_capacity : innatePrinciple q → naturalPower q)
    (structural_cases : primarilyDeterminesCharacter q → boundaryOfMagnitude q ∨ distinctQualitativeFeature q)
    (boundary_is_shape : boundaryOfMagnitude q → figure q)
    (sensible_feature : distinctQualitativeFeature q → sensibleQuality q)
    : quality q → habitOrDisposition q ∨ naturalPower q ∨ sensibleQuality q ∨ figure q := by
  classical
  aesop

/-- DM XLII.6 §§4–11, 15–18. Many pairs of terms distinguish stronger from weaker conditions within one
    class. A weak capacity still gives some ability. An acquired readiness to act and an operation
    already accomplished can differ in kind. How long they last cannot settle which distinction applies. -/
theorem dm_42_6_paired_names {Feature : Type u}
    (weakFaculty givesAbility power actualExercise enablesThatExercise acquiredReadiness : Feature → Prop)
    (q : Feature)
    (residual_ability : weakFaculty q → givesAbility q)
    (ability_is_power : givesAbility q → power q)
    (exercise_differs_from_source : actualExercise q → ¬ enablesThatExercise q)
    (habit_enables_act : acquiredReadiness q → enablesThatExercise q)
    : (weakFaculty q → power q) ∧ (actualExercise q → ¬ acquiredReadiness q) := by
  classical
  aesop

/-- DM XLII.7 §§3–5. Any quality gives a basis for saying how its bearer resembles or differs from
    something else. Only some qualities admit degrees or have contraries. Two bodies can resemble one
    another in shape even when that shape has no contrary. -/
theorem dm_42_7_qualitative_comparison {Feature : Type u}
    (shape quality hasContrary canGroundResemblance : Feature → Prop)
    (q : Feature)
    (shape_case : shape q → quality q ∧ ¬ hasContrary q)
    (quality_allows_comparison : quality q → canGroundResemblance q)
    : shape q → canGroundResemblance q ∧ ¬ hasContrary q := by
  classical
  aesop

end Suarez.Accidents
