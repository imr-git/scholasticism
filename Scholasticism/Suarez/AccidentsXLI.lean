import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLI.1 §§9–17, 20. When two objects coexist, counting them yields one answer about the pair.
    Suárez takes the unity of the count to come from considering precisely those objects together.
    Counting introduces no further entity alongside them. -/
theorem dm_41_1_unity_of_number {Collection : Type u}
    (coexistingUnits additionalConcreteEntity hasDefiniteCardinality consideredAsOneCollection : Collection →
        Prop)
    (n : Collection)
    (coexisting_units : coexistingUnits n → ¬ additionalConcreteEntity n)
    (counting_unifies : hasDefiniteCardinality n → consideredAsOneCollection n)
    (determinate_collection : coexistingUnits n ∧ hasDefiniteCardinality n)
    : consideredAsOneCollection n ∧ ¬ additionalConcreteEntity n := by
  classical
  aesop

/-- DM XLI.2 §§5–6. Angels can be counted because one angel is distinct from another. Suárez restricts
    the metaphysical category of discrete quantity to collections of spatially extended units. Numerical
    predication therefore applies more widely than that category. -/
theorem dm_41_2_countable_spirits {Collection : Type u}
    (collectionOfSpirits countable hasExtendedMembers discreteBodilyQuantity : Collection → Prop)
    (multitude : Collection)
    (countability_of_spirits : collectionOfSpirits multitude → countable multitude ∧ ¬ hasExtendedMembers
        multitude)
    (extension_requirement : discreteBodilyQuantity multitude → hasExtendedMembers multitude)
    : collectionOfSpirits multitude → countable multitude ∧ ¬ discreteBodilyQuantity multitude := by
  classical
  aesop

/-- DM XLI.3 §§1–3. One can ask how many syllables were spoken and how long the utterance took. These
    questions concern the number of syllables and their temporal succession. Linguistic order gives no
    reason to add another kind of quantity. -/
theorem dm_41_3_counting_syllables {Utterance : Type u}
    (speech successivelyCounted measuredByDurationAndCount independentKindOfQuantity : Utterance → Prop)
    (s : Utterance)
    (sequence_of_syllables : speech s → successivelyCounted s ∧ measuredByDurationAndCount s)
    (independent_quantity_test : independentKindOfQuantity s → ¬ measuredByDurationAndCount s)
    : speech s → successivelyCounted s ∧ ¬ independentKindOfQuantity s := by
  classical
  aesop

/-- DM XLI.4 §§4–6, 9–14. Lengths of different sizes belong to the same dimensional kind. A count of
    two and a count of three differ precisely in how many units are taken together. Suárez uses this
    difference to distinguish continuous magnitude from discrete number. -/
theorem dm_41_4_coordination_of_quantities {Entity : Type u}
    (quantity continuous discrete line surface body determinedByUnitCount : Entity → Prop)
    (differentLengthsOnly sameDimension sameContinuousSpecies differentUnitCounts sameNumericSpecies : Entity
        → Entity → Prop)
    (q a b c d : Entity)
    (division_of_quantity : quantity q → continuous q ∨ discrete q)
    (dimensions_of_magnitude : continuous q → line q ∨ surface q ∨ body q)
    (count_fixes_number : discrete q → determinedByUnitCount q)
    (length_preserves_dimension : differentLengthsOnly a b → sameDimension a b)
    (dimension_fixes_kind : sameDimension a b → sameContinuousSpecies a b)
    (unequal_unit_counts : differentUnitCounts c d → ¬ sameNumericSpecies c d)
    : (quantity q → (line q ∨ surface q ∨ body q) ∨ determinedByUnitCount q) ∧ ((differentLengthsOnly a b →
        sameContinuousSpecies a b) ∧ (differentUnitCounts c d → ¬ sameNumericSpecies c d)) := by
  classical
  aesop

/-- DM XLI.5 §§2–7, 10–14. A magnitude has a size even if there is nothing else present to compare it
    with. Actual equality and inequality each require a second quantity. Greater and lesser lengths
    differ in extent. Differences in length do not make one quantity a contrary that expels another from
    its bearer. -/
theorem dm_41_5_equality_needs_comparator {Entity : Type u}
    (quantity canBeCompared hasDegreesOfIntensity actualComparison availableOtherQuantity : Entity → Prop)
    (strictContraries mutuallyDisplace differentKinds quantitativeForms : Entity → Entity → Prop)
    (q a b : Entity)
    (extent_and_comparability : quantity q → canBeCompared q ∧ ¬ hasDegreesOfIntensity q)
    (comparison_requires_counterpart : actualComparison q → availableOtherQuantity q)
    (no_counterpart : ¬ availableOtherQuantity q)
    (contrary_conditions : strictContraries a b → mutuallyDisplace a b ∧ differentKinds a b)
    (distinct_sizes_coexist : quantitativeForms a b ∧ differentKinds a b → ¬ mutuallyDisplace a b)
    : (quantity q → canBeCompared q ∧ ¬ hasDegreesOfIntensity q ∧ ¬ actualComparison q) ∧ (quantitativeForms
        a b → ¬ strictContraries a b) := by
  classical
  aesop

end Suarez.Accidents
