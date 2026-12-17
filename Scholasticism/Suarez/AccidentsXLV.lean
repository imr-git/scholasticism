import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLV.1 §§2–10. Suárez distinguishes four kinds of opposition. Correlative and contrary pairs have
    positive terms. A privation concerns a missing feature in a bearer suited to have it. A
    contradictory denial requires no such suitability. -/
theorem dm_45_1_division_of_opposition {Extreme : Type u}
    (opposed positivePair negativeExtreme correlative contrary oppositionByAbsence contradictory : Extreme →
        Extreme → Prop)
    (a b : Extreme)
    (positive_or_negative : opposed a b → positivePair a b ∨ negativeExtreme a b)
    (positive_cases : positivePair a b → correlative a b ∨ contrary a b)
    (negative_cases : negativeExtreme a b → oppositionByAbsence a b ∨ contradictory a b)
    : opposed a b → (correlative a b ∨ contrary a b) ∨ oppositionByAbsence a b ∨ contradictory a b := by
  classical
  aesop

/-- DM XLV.2 §§4–10, 14–20. Strict contraries are positive extremes within one kind. They exclude one
    another from the same suitable bearer at their full strength. Mere difference, the absence of a
    feature and the converse descriptions of a relation each fail to meet the full set of conditions. -/
theorem dm_45_2_strict_contrariety {Extreme : Type u}
    (strictContraries positiveExtremes maximallyDistant mutuallyExpel mereCorrelatives privativePair :
        Extreme → Extreme → Prop)
    (a b : Extreme)
    (requirements_for_contraries : strictContraries a b → positiveExtremes a b ∧ maximallyDistant a b ∧
        mutuallyExpel a b)
    (correlatives_can_coexist : mereCorrelatives a b → ¬ mutuallyExpel a b)
    (privation_is_absence : privativePair a b → ¬ positiveExtremes a b)
    : (mereCorrelatives a b ∨ privativePair a b) → ¬ strictContraries a b := by
  classical
  aesop

/-- DM XLV.3 §§2–8. Some qualities have no contrary. Where changes such as heating and cooling count as
    contraries, their opposition derives from the qualities toward which they tend. The direction of
    explanation runs from the outcomes to the processes. -/
theorem dm_45_3_root_of_contrariety {Entity : Type u}
    (dispositionToAcceptFirstPrinciples quality hasContrary : Entity → Prop)
    (contraryChanges opposedOutcomes oppositionGroundedInQualities : Entity → Entity → Prop)
    (a b h : Entity)
    (opposition_of_results : contraryChanges a b → opposedOutcomes a b)
    (qualitative_basis : opposedOutcomes a b → oppositionGroundedInQualities a b)
    (disposition_without_contrary : dispositionToAcceptFirstPrinciples h → quality h ∧ ¬ hasContrary h)
    : (contraryChanges a b → oppositionGroundedInQualities a b) ∧ (dispositionToAcceptFirstPrinciples h →
        quality h ∧ ¬ hasContrary h) := by
  classical
  aesop

/-- DM XLV.4 §§3–8, 13–16. During a natural change, opposed qualities can coexist at partial strength.
    Their natural tendency to displace one another prevents both from being present at maximum strength.
    Suárez allows that divine power could suspend that tendency and distinguishes this possibility from
    a logical contradiction. -/
theorem dm_45_4_degrees_of_contraries {Situation : Type u}
    (mixedDuringChange hasOpposedDegrees naturallyMixed bothAtMaximum formalContradiction
        possibleByDivinePower naturalExclusionSuspended coexistingFullDegrees : Situation → Prop)
    (s w : Situation)
    (partial_mixture : mixedDuringChange s → hasOpposedDegrees s)
    (natural_limit : hasOpposedDegrees s ∧ naturallyMixed s → ¬ bothAtMaximum s)
    (changing_subject : mixedDuringChange s ∧ naturallyMixed s)
    (contradiction_is_impossible : formalContradiction w → ¬ possibleByDivinePower w)
    (suspension_possible : naturalExclusionSuspended w → possibleByDivinePower w)
    (full_strength_under_suspension : naturalExclusionSuspended w → coexistingFullDegrees w)
    : (hasOpposedDegrees s ∧ ¬ bothAtMaximum s) ∧ (naturalExclusionSuspended w → coexistingFullDegrees w ∧ ¬
        formalContradiction w) := by
  classical
  aesop

end Suarez.Accidents
