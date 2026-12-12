theory AccidentsXLVI
  imports Main
begin

text \<open>DM XLVI.1, paragraphs 30–40. When a quality intensifies, the higher degree presupposes the
    lower one. That ordering explains both the increase and the persistence of one quality through it.
    Counting interchangeable units would leave the ordering unexplained.\<close>
lemma dm_46_1_ordered_degrees:
  fixes higherDegree requiresLowerDegree interchangeableUnits :: "'degree \<Rightarrow> 'degree \<Rightarrow> bool"
    and high low :: "'degree"
  assumes ordered_dependence: "higherDegree high low \<longrightarrow> requiresLowerDegree high low"
    and exchangeability_test: "interchangeableUnits high low \<longrightarrow> \<not> requiresLowerDegree high low"
    and degree_order: "higherDegree high low"
  shows "requiresLowerDegree high low \<and> \<not> interchangeableUnits high low"
  using assms by blast

text \<open>DM XLVI.2, paragraphs 1–6, 9–14. Heat can vary by degree in its own right. A relation can
    vary because the feature grounding it changes. A shape is a quality too, but fixing its defining
    boundary leaves no room for the same shape to grow more intense.\<close>
lemma dm_46_2_primary_intensification:
  fixes derivativeVariation variesThroughItsGround admitsIntrinsicIntensification figure quality
        hasDefiningBoundary primaryIntensiveGrowth intrinsicallyVariesByDegree :: "'a \<Rightarrow> bool"
    and r f x :: "'a"
  assumes variation_in_ground: "derivativeVariation r \<longrightarrow> variesThroughItsGround r"
    and independent_intensity: "admitsIntrinsicIntensification r \<longrightarrow> \<not> variesThroughItsGround r"
    and boundary_of_shape: "figure f \<longrightarrow> quality f \<and> hasDefiningBoundary f"
    and fixed_shape: "hasDefiningBoundary f \<longrightarrow> \<not> admitsIntrinsicIntensification f"
    and increase_in_degree: "primaryIntensiveGrowth x \<longrightarrow> intrinsicallyVariesByDegree x"
    and degree_belongs_to_quality: "intrinsicallyVariesByDegree x \<longrightarrow> quality x"
  shows "((derivativeVariation r \<longrightarrow> \<not> admitsIntrinsicIntensification r) \<and> (figure f \<longrightarrow> quality f \<and> \<not>
        admitsIntrinsicIntensification f)) \<and> (primaryIntensiveGrowth x \<longrightarrow> quality x)"
  using assms by blast

text \<open>DM XLVI.3, paragraphs 2–5, 8–13, 16–22. A quality’s increasing intensity requires the
    production of a further degree while the previous degree is retained. The bearer consequently
    changes even though the quality persists. Gradual action against resistance can make the increase
    continuous.\<close>
lemma dm_46_3_intensification_as_change:
  fixes resistance :: "'feature \<Rightarrow> bool"
    and gradualProduction addsDegree retainsPriorDegree positiveChange replacesExistingQuality
        actsGraduallyAgainstResistance continuousAcquisition intensifiesOverTime :: "'process \<Rightarrow> 'feature \<Rightarrow>
        bool"
    and a :: "'process"
    and q :: "'feature"
  assumes ordered_increase: "gradualProduction a q \<longrightarrow> addsDegree a q \<and> retainsPriorDegree a q"
    and production_of_degree: "addsDegree a q \<longrightarrow> positiveChange a q"
    and prior_degree_retained: "retainsPriorDegree a q \<longrightarrow> \<not> replacesExistingQuality a q"
    and gradual_cause: "actsGraduallyAgainstResistance a q \<and> resistance q \<longrightarrow> continuousAcquisition a q"
    and continuous_increase: "continuousAcquisition a q \<longrightarrow> intensifiesOverTime a q"
  shows "(gradualProduction a q \<longrightarrow> positiveChange a q \<and> \<not> replacesExistingQuality a q) \<and>
        (actsGraduallyAgainstResistance a q \<and> resistance q \<longrightarrow> intensifiesOverTime a q)"
  using assms by blast

text \<open>DM XLVI.4, paragraphs 5–10, 18–19. Suárez favors a model in which every positive divisible
    degree admits a smaller one. An indivisible limit can still bound the range. For a natural quality
    of a given kind, he also accepts a determinate upper bound on intensity in the natural order.\<close>
lemma dm_46_4_bounds_of_intensity:
  fixes positiveDivisibleDegree admitsSmaller leastPositiveDegree naturalQuality hasDeterminateNaturalRange
        boundedAbove :: "'a \<Rightarrow> bool"
    and g q :: "'a"
  assumes subdivisibility: "positiveDivisibleDegree g \<longrightarrow> admitsSmaller g"
    and minimum_test: "leastPositiveDegree g \<longrightarrow> \<not> admitsSmaller g"
    and natural_limit: "naturalQuality q \<longrightarrow> hasDeterminateNaturalRange q"
    and finite_range: "hasDeterminateNaturalRange q \<longrightarrow> boundedAbove q"
  shows "(positiveDivisibleDegree g \<longrightarrow> \<not> leastPositiveDegree g) \<and> (naturalQuality q \<longrightarrow> boundedAbove q)"
  using assms by blast

end
