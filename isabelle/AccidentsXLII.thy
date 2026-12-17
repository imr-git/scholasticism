theory AccidentsXLII
  imports Main
begin

text \<open>DM XLII.1, paragraphs 4–8. A quality makes a difference to what its bearer is like in
    itself. Having a shape, for example, is a settled feature of a body. A reference to something else,
    a process still under way, and the extension that gives a body size each require a different
    analysis.\<close>
lemma dm_42_1_absolute_perfection:
  fixes quality intrinsicSettledAccident absolute quantitative positiveQuietPerfection mereReference
        mereTransition :: "'feature \<Rightarrow> bool"
    and q :: "'feature"
  assumes criterion_for_quality: "quality q \<longleftrightarrow> intrinsicSettledAccident q \<and> absolute q \<and> \<not> quantitative q"
    and settled_intrinsic_feature: "positiveQuietPerfection q \<longrightarrow> intrinsicSettledAccident q \<and> absolute q"
    and reference_requires_counterpart: "mereReference q \<longrightarrow> \<not> absolute q"
    and transition_differs_from_state: "mereTransition q \<longrightarrow> \<not> intrinsicSettledAccident q"
  shows "(positiveQuietPerfection q \<and> \<not> quantitative q \<longrightarrow> quality q) \<and> (quality q \<longrightarrow> \<not> mereReference q \<and> \<not>
        mereTransition q)"
  using assms by blast

text \<open>DM XLII.2, paragraphs 1–8. Suárez tests a four-way classification of qualities into acquired
    dispositions, natural capacities, qualities such as heat, and shapes. Its adequacy requires both
    directions. Every item in those classes must qualify its bearer, and every quality must belong to
    some class.\<close>
lemma dm_42_2_division_put_to_test:
  fixes quality primarilyEnablesAction primarilyDeterminesCharacter acquiredStateOrDisposition naturalPower
        sensibleQuality shape intrinsicallyQualifies :: "'feature \<Rightarrow> bool"
    and q :: "'feature"
  assumes division_by_role: "quality q \<longrightarrow> primarilyEnablesAction q \<or> primarilyDeterminesCharacter q"
    and operative_cases: "primarilyEnablesAction q \<longrightarrow> acquiredStateOrDisposition q \<or> naturalPower q"
    and formal_cases: "primarilyDeterminesCharacter q \<longrightarrow> sensibleQuality q \<or> shape q"
    and classes_qualify: "acquiredStateOrDisposition q \<or> naturalPower q \<or> sensibleQuality q \<or> shape q \<longrightarrow>
        intrinsicallyQualifies q"
    and qualifying_features_are_qualities: "intrinsicallyQualifies q \<longrightarrow> quality q"
  shows "quality q \<longleftrightarrow> acquiredStateOrDisposition q \<or> naturalPower q \<or> sensibleQuality q \<or> shape q"
  using assms by blast

text \<open>DM XLII.3, paragraphs 2–5, 9–18. The four classes require a positive feature of a bearer. A
    weak capacity still gives its bearer some ability, so it belongs among powers. Merely lacking an
    ability supplies no such feature. Similar restrictions govern what counts as a disposition, a
    sensible quality or a shape.\<close>
lemma dm_42_3_positive_power:
  fixes powerClass positiveCapacity absenceOfCapacity weakFaculty strictHabit operativeDisposition
        featureEnablingPerformance sensibleModification intrinsicSensibleQuality bodilyShape
        intrinsicBoundary quality :: "'feature \<Rightarrow> bool"
    and q :: "'feature"
  assumes power_confers_capacity: "powerClass q \<longrightarrow> positiveCapacity q"
    and lack_gives_no_capacity: "absenceOfCapacity q \<longrightarrow> \<not> positiveCapacity q"
    and weakness_preserves_capacity: "weakFaculty q \<longrightarrow> powerClass q"
    and acquired_operational_features: "strictHabit q \<or> operativeDisposition q \<longrightarrow> featureEnablingPerformance q"
    and sensible_affection: "sensibleModification q \<longrightarrow> intrinsicSensibleQuality q"
    and bodily_shape: "bodilyShape q \<longrightarrow> intrinsicBoundary q"
    and quality_criteria: "featureEnablingPerformance q \<or> powerClass q \<or> intrinsicSensibleQuality q \<or>
        intrinsicBoundary q \<longrightarrow> quality q"
  shows "((absenceOfCapacity q \<longrightarrow> \<not> powerClass q) \<and> (weakFaculty q \<longrightarrow> positiveCapacity q)) \<and> (strictHabit q \<or>
        operativeDisposition q \<or> powerClass q \<or> sensibleModification q \<or> bodilyShape q \<longrightarrow> quality q)"
  using assms by blast

text \<open>DM XLII.4, paragraphs 5–9, 15–24. Suárez classifies a particular simple quality by its
    primary role. The same quality may help produce a further effect and so satisfy several
    descriptions. That overlap among predicates leaves the primary classification of the particular
    quality intact.\<close>
lemma dm_42_4_essential_office:
  fixes acquiredOperativeDisposition primarilyImprovesExistingCapacity naturalPower alsoAssistsOperation ::
        "'a \<Rightarrow> bool"
    and primaryKind samePrimaryRole distinctKinds :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and q a b :: "'a"
  assumes acquired_readiness: "acquiredOperativeDisposition q \<longrightarrow> primarilyImprovesExistingCapacity q"
    and original_ability: "naturalPower q \<longrightarrow> \<not> primarilyImprovesExistingCapacity q"
    and secondary_role: "acquiredOperativeDisposition q \<and> alsoAssistsOperation q"
    and primary_role_unique: "primaryKind q a \<and> primaryKind q b \<longrightarrow> samePrimaryRole a b"
    and kinds_differ_in_role: "distinctKinds a b \<longrightarrow> \<not> samePrimaryRole a b"
  shows "(alsoAssistsOperation q \<and> \<not> naturalPower q) \<and> (primaryKind q a \<and> distinctKinds a b \<longrightarrow> \<not> primaryKind q
        b)"
  using assms by blast

text \<open>DM XLII.5, paragraphs 7–9, 12–17. Suárez’s preferred argument classifies a quality by what
    it primarily does. It equips its bearer to act or makes the bearer a certain way, with a further
    division on each side. A use that merely accompanies one of these roles supplies no independent
    fifth class.\<close>
lemma dm_42_5_exhaustion_by_office:
  fixes quality primarilyEnablesAction primarilyDeterminesCharacter internalOperation innatePrinciple
        acquiredEnablingFeature habitOrDisposition naturalPower boundaryOfMagnitude
        distinctQualitativeFeature figure sensibleQuality :: "'feature \<Rightarrow> bool"
    and q :: "'feature"
  assumes division_by_role: "quality q \<longrightarrow> primarilyEnablesAction q \<or> primarilyDeterminesCharacter q"
    and operational_cases: "primarilyEnablesAction q \<longrightarrow> internalOperation q \<or> innatePrinciple q \<or>
        acquiredEnablingFeature q"
    and acquired_dispositions: "internalOperation q \<or> acquiredEnablingFeature q \<longrightarrow> habitOrDisposition q"
    and original_capacity: "innatePrinciple q \<longrightarrow> naturalPower q"
    and structural_cases: "primarilyDeterminesCharacter q \<longrightarrow> boundaryOfMagnitude q \<or>
        distinctQualitativeFeature q"
    and boundary_is_shape: "boundaryOfMagnitude q \<longrightarrow> figure q"
    and sensible_feature: "distinctQualitativeFeature q \<longrightarrow> sensibleQuality q"
  shows "quality q \<longrightarrow> habitOrDisposition q \<or> naturalPower q \<or> sensibleQuality q \<or> figure q"
  using assms by blast

text \<open>DM XLII.6, paragraphs 4–11, 15–18. Many pairs of terms distinguish stronger from weaker
    conditions within one class. A weak capacity still gives some ability. An acquired readiness to act
    and an operation already accomplished can differ in kind. How long they last cannot settle which
    distinction applies.\<close>
lemma dm_42_6_paired_names:
  fixes weakFaculty givesAbility power actualExercise enablesThatExercise acquiredReadiness :: "'feature \<Rightarrow>
        bool"
    and q :: "'feature"
  assumes residual_ability: "weakFaculty q \<longrightarrow> givesAbility q"
    and ability_is_power: "givesAbility q \<longrightarrow> power q"
    and exercise_differs_from_source: "actualExercise q \<longrightarrow> \<not> enablesThatExercise q"
    and habit_enables_act: "acquiredReadiness q \<longrightarrow> enablesThatExercise q"
  shows "(weakFaculty q \<longrightarrow> power q) \<and> (actualExercise q \<longrightarrow> \<not> acquiredReadiness q)"
  using assms by blast

text \<open>DM XLII.7, paragraphs 3–5. Any quality gives a basis for saying how its bearer resembles or
    differs from something else. Only some qualities admit degrees or have contraries. Two bodies can
    resemble one another in shape even when that shape has no contrary.\<close>
lemma dm_42_7_qualitative_comparison:
  fixes shape quality hasContrary canGroundResemblance :: "'feature \<Rightarrow> bool"
    and q :: "'feature"
  assumes shape_case: "shape q \<longrightarrow> quality q \<and> \<not> hasContrary q"
    and quality_allows_comparison: "quality q \<longrightarrow> canGroundResemblance q"
  shows "shape q \<longrightarrow> canGroundResemblance q \<and> \<not> hasContrary q"
  using assms by blast

end
