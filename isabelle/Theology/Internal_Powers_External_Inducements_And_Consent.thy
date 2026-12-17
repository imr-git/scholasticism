theory Internal_Powers_External_Inducements_And_Consent
  imports The_Cause_Of_An_Act_And_The_Absence_Of_Its_Rule
begin

lemma treating_a_permanent_inner_power_as_an_always_sufficient_cause_would_make_sin_continuous:
  fixes sinful hasPower :: "'t \<Rightarrow> bool"
    and quiet :: "'t"
  assumes "\<forall> t. hasPower t"
    "\<not> sinful quiet"
  shows "\<not> (\<forall> t. hasPower t \<longrightarrow> sinful t)"
  using assms by blast

lemma the_same_will_can_be_present_when_a_prior_movement_is_active_and_when_it_is_at_rest:
  fixes active quiet :: "'t"
    and hasWill movement completes :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. hasWill t"
    "movement active \<and> \<not> movement quiet"
    "completes active"
    "\<forall> t. completes t \<longrightarrow> movement t"
  shows "(hasWill active \<and> completes active) \<and> (hasWill quiet \<and> \<not> completes quiet) \<and> \<not> (\<forall> t. hasWill t \<longrightarrow> completes t)"
  using assms by blast

lemma a_movement_identical_with_the_fault_would_be_excluded_as_its_own_cause:
  fixes fault :: "'a"
    and inner :: "'a \<Rightarrow> bool"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "\<forall> a. inner a \<longrightarrow> a = fault"
    "\<forall> a. \<not> causes a a"
  shows "\<forall> a. inner a \<longrightarrow> \<not> causes a fault"
  using assms by metis

lemma an_interior_antecedent_and_an_interior_consequence_are_each_distinct_from_the_voluntary_choice_between_them:
  fixes attraction choice aftereffect :: "'a"
    and inner :: "'a \<Rightarrow> bool"
    and earlier :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "inner attraction \<and> inner choice \<and> inner aftereffect"
    "earlier attraction choice \<and> earlier choice aftereffect"
    "\<forall> a. \<not> earlier a a"
  shows "(inner attraction \<and> attraction \<noteq> choice) \<and> (inner aftereffect \<and> aftereffect \<noteq> choice) \<and> \<not> (\<forall> a. inner a \<longrightarrow> a = choice)"
  using assms by metis

lemma excluding_what_is_natural_and_what_is_already_disordered_exhausts_first_inner_causes_only_on_the_objectors_division:
  fixes natural priorFault firstCause :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. firstCause a \<longrightarrow> natural a \<or> priorFault a"
    "\<forall> a. natural a \<longrightarrow> \<not> firstCause a"
    "\<forall> a. priorFault a \<longrightarrow> \<not> firstCause a"
  shows "\<not> (\<exists> a. firstCause a)"
  using assms by blast

lemma a_natural_appetite_for_food_can_be_common_to_a_measured_act_and_a_choice_that_fails_to_observe_its_due_rule:
  fixes moderate immoderate :: "'a"
    and hunger followsRule disorder :: "'a \<Rightarrow> bool"
  assumes "hunger moderate \<and> hunger immoderate"
    "followsRule moderate \<and> \<not> followsRule immoderate"
    "\<forall> a. disorder a \<longleftrightarrow> \<not> followsRule a"
  shows "(hunger moderate \<and> \<not> disorder moderate) \<and> (hunger immoderate \<and> disorder immoderate) \<and> \<not> (\<forall> a. hunger a \<longrightarrow> disorder a)"
  using assms by blast

lemma augustines_attribution_of_causality_to_the_will_supplies_an_interior_cause:
  fixes will :: "'p"
    and fault :: "'a"
    and inner :: "'p \<Rightarrow> bool"
    and causes :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "causes will fault"
    "inner will"
  shows "\<exists> p. inner p \<and> causes p fault"
  using assms by blast

lemma an_imagined_good_can_attract_in_two_cases_while_only_the_choice_completed_without_its_rule_is_a_fault:
  fixes chosen resisted :: "'a"
    and good lacksRule elects attracts fault :: "'a \<Rightarrow> bool"
  assumes "good chosen \<and> good resisted"
    "lacksRule chosen"
    "elects chosen"
    "\<forall> a. good a \<longrightarrow> attracts a"
    "\<forall> a. attracts a \<longrightarrow> lacksRule a \<longrightarrow> elects a \<longrightarrow> fault a"
    "\<not> elects resisted"
    "\<forall> a. fault a \<longrightarrow> elects a"
  shows "(attracts chosen \<and> fault chosen) \<and> (attracts resisted \<and> \<not> fault resisted) \<and> \<not> (\<forall> a. attracts a \<longrightarrow> fault a)"
proof -
  have g: "good chosen" using assms(1) by blast
  note f = an_apparent_good_needs_voluntary_completion[where apparentGood=good and lacksRule=lacksRule and elects=elects and attraction=attracts and sin=fault and a=chosen, OF g assms(2-5)]
  from f assms(1,4,6,7) show ?thesis by blast
qed

lemma the_interiority_of_a_voluntary_act_excludes_external_input_only_if_every_cause_of_that_act_must_be_intrinsic:
  fixes deed :: "'a"
    and voluntary :: "'a \<Rightarrow> bool"
    and inner :: "'c \<Rightarrow> bool"
    and contributes :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "voluntary deed"
    "\<forall> c a. voluntary a \<longrightarrow> contributes c a \<longrightarrow> inner c"
  shows "\<not> (\<exists> c. \<not> inner c \<and> contributes c deed)"
  using assms by blast

lemma an_interior_explanation_in_nature_excludes_exterior_influence_in_morals_only_under_an_exclusive_analogy:
  fixes natureCause moralCause internal :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. moralCause c \<longrightarrow> natureCause c"
    "\<forall> c. natureCause c \<longrightarrow> internal c"
  shows "\<forall> c. moralCause c \<longrightarrow> internal c"
  using assms by blast

lemma an_external_inducement_can_act_through_an_internal_principle_without_replacing_that_principle:
  fixes external internal :: "'c"
    and act :: "'a"
    and moves :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and completes influences :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "moves external internal"
    "completes internal act"
    "\<forall> x y a. moves x y \<longrightarrow> completes y a \<longrightarrow> influences x a"
    "external \<noteq> internal"
  shows "(influences external act \<and> completes internal act) \<and> external \<noteq> internal"
  using assms by blast

lemma the_objection_about_increased_external_pressure_requires_causal_strength_and_personal_imputability_to_increase_together:
  fixes more less :: "'a"
    and externalCause :: "bool"
    and liability :: "'a \<Rightarrow> nat"
  assumes "liability more < liability less"
    "externalCause \<longrightarrow> liability less \<le> liability more"
  shows "\<not> externalCause"
  using assms by auto

lemma a_higher_frequency_of_actions_under_greater_pressure_can_accompany_lower_imputability_for_a_particular_agent:
  fixes greater lesser :: "'a"
    and acts blame :: "'a \<Rightarrow> nat"
  assumes "acts lesser < acts greater"
    "blame greater < blame lesser"
  shows "(acts lesser < acts greater \<and> blame greater < blame lesser) \<and> \<not> (\<forall> x y. acts x < acts y \<longrightarrow> blame x \<le> blame y)"
  using assms by (metis not_le)

lemma the_attribution_to_an_outside_party_in_numbers_supplies_an_external_inducement_to_israels_breach_at_peor:
  fixes outside israel :: "'p"
    and breach :: "'a"
    and influences performs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "influences outside breach \<and> performs israel breach"
    "outside \<noteq> israel"
  shows "\<exists> p. p \<noteq> israel \<and> influences p breach \<and> performs israel breach"
  using assms by blast

lemma refusal_under_persuasion_and_consent_under_persuasion_distinguish_inducing_a_choice_from_completing_it:
  fixes refused accepted :: "'a"
    and suggested consent fault :: "'a \<Rightarrow> bool"
  assumes "suggested refused \<and> suggested accepted"
    "\<not> consent refused"
    "\<forall> a. fault a \<longrightarrow> consent a"
    "consent accepted \<and> fault accepted"
  shows "(\<not> (\<forall> a. suggested a \<longrightarrow> fault a) \<and> \<not> fault refused) \<and> (suggested accepted \<and> consent accepted \<and> fault accepted)"
proof -
  have s: "suggested refused" using assms(1) by blast
  note n = external_suggestion_is_insufficient_without_consent[where suggested=suggested and consent=consent and sin=fault and a=refused, OF s assms(2,3)]
  from n assms(1-4) show ?thesis by blast
qed

lemma contrary_responses_to_a_suggestion_preserve_the_distinction_between_external_inducement_and_what_remains_in_our_power:
  fixes accepting declining :: "'a"
    and suggestion consents fault :: "'a \<Rightarrow> bool"
  assumes "suggestion accepting \<and> suggestion declining"
    "consents accepting \<and> fault accepting"
    "\<not> consents declining"
    "\<forall> a. fault a \<longrightarrow> consents a"
  shows "(\<exists> a. suggestion a \<and> fault a) \<and> (\<exists> a. suggestion a \<and> \<not> fault a)"
  using assms by blast

end
