theory False_Signification_And_Three_Divisions_Of_Lying_Disputed
  imports Trust_Testimony_And_Modest_Disclosure_Disputed Lying_And_Signification
begin

lemma a_statement_can_be_factually_true_even_when_its_deliberate_assertion_conflicts_with_belief:
  "\<exists>a. formally_false a \<and> \<not> materially_false a"
  by (rule conjunct2[OF material_and_formal_falsehood_can_each_occur_without_the_other])

lemma a_nonverbal_sign_falls_outside_the_objectors_definition_limited_to_vocal_signs:
  fixes significant vocal :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "significant deed"
    "\<not> vocal deed"
  shows "\<not> (\<forall> a. significant a \<longrightarrow> vocal a)"
  using assms by blast

lemma placing_the_desire_to_deceive_under_injustice_does_not_settle_the_genus_of_the_sign_itself:
  fixes seeksDeception opposedToJustice opposedToTruth :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "seeksDeception act"
    "\<forall> a. seeksDeception a \<longrightarrow> opposedToJustice a"
    "\<forall> a. opposedToJustice a \<longrightarrow> \<not> opposedToTruth a"
  shows "\<not> opposedToTruth act"
  using assms by blast

lemma augustines_case_unites_a_false_content_a_contrary_belief_and_an_intention_to_deceive:
  fixes contraryToBelief intendsDeception classifiedAsLie :: "'a \<Rightarrow> bool"
    and assertion :: "'a"
  assumes "contraryToBelief assertion"
    "intendsDeception assertion"
    "\<forall> a. contraryToBelief a \<longrightarrow> classifiedAsLie a"
  shows "classifiedAsLie assertion \<and> intendsDeception assertion"
  using assms by blast

lemma the_honest_error_and_the_accidentally_true_lie_defeat_both_substitutions_of_fact_for_form:
  "(\<not> (\<forall>a. materially_false a \<longrightarrow> formally_false a)) \<and> (\<not> (\<forall>b. formally_false b \<longrightarrow> materially_false b))"
  using material_and_formal_falsehood_can_each_occur_without_the_other by blast

lemma the_signification_criterion_applies_to_deliberate_nonverbal_expression:
  fixes medium :: "'s \<Rightarrow> 'm"
    and vocal :: "'m"
    and deliberate contraryToBelief lie :: "'s \<Rightarrow> bool"
    and gesture :: "'s"
  assumes "medium gesture \<noteq> vocal"
    "deliberate gesture"
    "contraryToBelief gesture"
    "\<forall> s. deliberate s \<longrightarrow> contraryToBelief s \<longrightarrow> lie s"
  shows "\<exists> s. lie s \<and> medium s \<noteq> vocal"
  using assms by blast

lemma an_effect_can_be_absent_even_when_the_formal_ground_of_the_act_is_present:
  fixes contraryToBelief lie furtherAim :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "contraryToBelief act"
    "\<not> furtherAim act"
    "\<forall> a. contraryToBelief a \<longrightarrow> lie a"
  shows "\<not> (\<forall> a. lie a \<longrightarrow> furtherAim a)"
  using assms by blast

lemma indefinitely_many_unintended_effects_do_not_supply_a_division_by_intended_end:
  fixes purpose :: "'a \<Rightarrow> 'e"
    and follows :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and effect :: "'e"
  assumes "follows act effect"
    "effect \<noteq> purpose act"
  shows "\<not> (\<forall> a e. follows a e \<longrightarrow> e = purpose a)"
  using assms by blast

datatype augustinian_lie_case = ReligiousTeaching | HarmAlone | MixedHarmAndBenefit | DelightInLying | Pleasing | PropertyGood | LifeGood | IntegrityGood
datatype guilt_classification = Aggravates | Unmodified | LessensThroughPleasure | LessensThroughBenefit
fun effect_on_guilt :: "augustinian_lie_case \<Rightarrow> guilt_classification" where
  "effect_on_guilt ReligiousTeaching = Aggravates" |
  "effect_on_guilt HarmAlone = Aggravates" |
  "effect_on_guilt MixedHarmAndBenefit = Aggravates" |
  "effect_on_guilt DelightInLying = Unmodified" |
  "effect_on_guilt Pleasing = LessensThroughPleasure" |
  "effect_on_guilt PropertyGood = LessensThroughBenefit" |
  "effect_on_guilt LifeGood = LessensThroughBenefit" |
  "effect_on_guilt IntegrityGood = LessensThroughBenefit"

lemma augustines_eight_cases_include_a_fourth_case_with_the_baseline_gravity_and_distinct_helpful_ends:
  "(effect_on_guilt c = Unmodified \<longleftrightarrow> c = DelightInLying) \<and>
    (effect_on_guilt c = LessensThroughBenefit \<longleftrightarrow> c = PropertyGood \<or> c = LifeGood \<or> c = IntegrityGood)"
  by (cases c) simp_all

lemma excess_or_defect_in_what_is_asserted_and_the_purpose_of_asserting_are_different_coordinates:
  fixes direction :: "'a \<Rightarrow> 'd"
    and purpose :: "'a \<Rightarrow> 'e"
    and first second :: "'a"
  assumes "direction first \<noteq> direction second"
    "purpose first = purpose second"
  shows "\<not> (\<forall> a b. purpose a = purpose b \<longrightarrow> direction a = direction b)"
  using assms by blast

lemma the_gloss_classification_by_aggravating_and_mitigating_ends_groups_the_first_three_cases_together:
  "(effect_on_guilt c = Aggravates \<longleftrightarrow> c = ReligiousTeaching \<or> c = HarmAlone \<or> c = MixedHarmAndBenefit) \<and>
    (effect_on_guilt c = LessensThroughPleasure \<longleftrightarrow> c = Pleasing)"
  by (cases c) simp_all

end
