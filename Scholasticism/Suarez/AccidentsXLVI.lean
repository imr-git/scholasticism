import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLVI.1 §§30–40. When a quality intensifies, the higher degree presupposes the lower one. That
    ordering explains both the increase and the persistence of one quality through it. Counting
    interchangeable units would leave the ordering unexplained. -/
theorem dm_46_1_ordered_degrees {Degree : Type u}
    (higherDegree requiresLowerDegree interchangeableUnits : Degree → Degree → Prop)
    (high low : Degree)
    (ordered_dependence : higherDegree high low → requiresLowerDegree high low)
    (exchangeability_test : interchangeableUnits high low → ¬ requiresLowerDegree high low)
    (degree_order : higherDegree high low)
    : requiresLowerDegree high low ∧ ¬ interchangeableUnits high low := by
  classical
  aesop

/-- DM XLVI.2 §§1–6, 9–14. Heat can vary by degree in its own right. A relation can vary because the
    feature grounding it changes. A shape is a quality too, but fixing its defining boundary leaves no
    room for the same shape to grow more intense. -/
theorem dm_46_2_primary_intensification {Entity : Type u}
    (derivativeVariation variesThroughItsGround admitsIntrinsicIntensification figure quality
        hasDefiningBoundary primaryIntensiveGrowth intrinsicallyVariesByDegree : Entity → Prop)
    (r f x : Entity)
    (variation_in_ground : derivativeVariation r → variesThroughItsGround r)
    (independent_intensity : admitsIntrinsicIntensification r → ¬ variesThroughItsGround r)
    (boundary_of_shape : figure f → quality f ∧ hasDefiningBoundary f)
    (fixed_shape : hasDefiningBoundary f → ¬ admitsIntrinsicIntensification f)
    (increase_in_degree : primaryIntensiveGrowth x → intrinsicallyVariesByDegree x)
    (degree_belongs_to_quality : intrinsicallyVariesByDegree x → quality x)
    : ((derivativeVariation r → ¬ admitsIntrinsicIntensification r) ∧ (figure f → quality f ∧ ¬
        admitsIntrinsicIntensification f)) ∧ (primaryIntensiveGrowth x → quality x) := by
  classical
  aesop

/-- DM XLVI.3 §§2–5, 8–13, 16–22. A quality’s increasing intensity requires the production of a further
    degree while the previous degree is retained. The bearer consequently changes even though the
    quality persists. Gradual action against resistance can make the increase continuous. -/
theorem dm_46_3_intensification_as_change {Process : Type u} {Feature : Type v}
    (resistance : Feature → Prop)
    (gradualProduction addsDegree retainsPriorDegree positiveChange replacesExistingQuality
        actsGraduallyAgainstResistance continuousAcquisition intensifiesOverTime : Process → Feature → Prop)
    (a : Process)
    (q : Feature)
    (ordered_increase : gradualProduction a q → addsDegree a q ∧ retainsPriorDegree a q)
    (production_of_degree : addsDegree a q → positiveChange a q)
    (prior_degree_retained : retainsPriorDegree a q → ¬ replacesExistingQuality a q)
    (gradual_cause : actsGraduallyAgainstResistance a q ∧ resistance q → continuousAcquisition a q)
    (continuous_increase : continuousAcquisition a q → intensifiesOverTime a q)
    : (gradualProduction a q → positiveChange a q ∧ ¬ replacesExistingQuality a q) ∧
        (actsGraduallyAgainstResistance a q ∧ resistance q → intensifiesOverTime a q) := by
  classical
  aesop

/-- DM XLVI.4 §§5–10, 18–19. Suárez favors a model in which every positive divisible degree admits a
    smaller one. An indivisible limit can still bound the range. For a natural quality of a given kind,
    he also accepts a determinate upper bound on intensity in the natural order. -/
theorem dm_46_4_bounds_of_intensity {Entity : Type u}
    (positiveDivisibleDegree admitsSmaller leastPositiveDegree naturalQuality hasDeterminateNaturalRange
        boundedAbove : Entity → Prop)
    (g q : Entity)
    (subdivisibility : positiveDivisibleDegree g → admitsSmaller g)
    (minimum_test : leastPositiveDegree g → ¬ admitsSmaller g)
    (natural_limit : naturalQuality q → hasDeterminateNaturalRange q)
    (finite_range : hasDeterminateNaturalRange q → boundedAbove q)
    : (positiveDivisibleDegree g → ¬ leastPositiveDegree g) ∧ (naturalQuality q → boundedAbove q) := by
  classical
  aesop

end Suarez.Accidents
