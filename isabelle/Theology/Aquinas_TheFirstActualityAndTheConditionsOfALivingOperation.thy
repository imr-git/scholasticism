theory Aquinas_TheFirstActualityAndTheConditionsOfALivingOperation
  imports Aquinas_TheBodySuitedToTouchAndTheHandSuitedToManyUses
begin

lemma a_form_needing_suitable_matter_would_have_a_prior_accident_if_every_condition_of_suitability_preceded_all_its_effects:
  fixes disposes earlier accident :: "'kind \<Rightarrow> bool"
  assumes "\<exists> d. disposes d"
    "\<forall> d. disposes d \<longrightarrow> accident d"
    "\<forall> d. disposes d \<longrightarrow> earlier d"
  shows "\<exists> d. accident d \<and> earlier d"
  using assms by blast

lemma distinct_recipients_of_two_forms_require_prior_dimension_only_if_their_quantitative_distinction_precedes_every_formal_perfection:
  fixes first second :: "'person"
    and portion :: "'person \<Rightarrow> 'kind"
    and distinctDimensions earlierThanForm :: "bool"
  assumes "portion first \<noteq> portion second"
    "\<forall> x y. portion x \<noteq> portion y \<longrightarrow> distinctDimensions"
    "distinctDimensions \<longrightarrow> earlierThanForm"
  shows "distinctDimensions \<and> earlierThanForm"
  using assms by blast

lemma an_accidental_power_which_transmits_motion_would_mediate_substantial_union_only_if_these_two_unions_had_the_same_condition:
  fixes power :: "'kind"
    and accidental mediatesMotion mediatesBeing :: "'kind \<Rightarrow> bool"
  assumes "accidental power \<and> mediatesMotion power"
    "\<forall> m. mediatesMotion m \<longrightarrow> mediatesBeing m"
  shows "\<exists> m. accidental m \<and> mediatesBeing m"
  using assms by blast

lemma an_accident_whose_account_presupposes_its_substance_cannot_itself_be_prior_to_that_substance_in_the_same_order:
  fixes form accident :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "prior form accident"
    "\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
    "\<forall> x. \<not> prior x x"
  shows "\<not> prior accident form \<and> form \<noteq> accident"
  using assms by metis

lemma a_subject_cannot_already_be_hot_or_quantified_at_a_stage_that_still_awaits_its_first_substantial_actuality:
  fixes matter :: "'kind"
    and hot quantified accidental actual awaitsFirst :: "'kind \<Rightarrow> bool"
  assumes "awaitsFirst matter"
    "\<forall> x. hot x \<or> quantified x \<longrightarrow> accidental x"
    "\<forall> x. accidental x \<longrightarrow> actual x"
    "\<forall> x. awaitsFirst x \<longrightarrow> \<not> actual x"
  shows "\<not> accidental matter \<and> \<not> (hot matter \<or> quantified matter)"
  proof -
  note h = an_accident_cannot_mediate_the_first_substantial_actuality[where matter=matter and interposed=accidental and alreadyActual=actual and awaitsFirst=awaitsFirst, OF assms(1,3,4)]
  show ?thesis using h assms(2) by blast
qed

lemma a_disposition_can_be_anterior_to_a_later_effect_of_one_form_while_remaining_posterior_to_its_first_effect:
  fixes form :: "'person"
    and being disposition later :: "'kind"
    and source :: "'kind \<Rightarrow> 'person"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "source being = form \<and> source later = form"
    "prior being disposition \<and> prior disposition later"
    "\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
    "\<forall> x. \<not> prior x x"
  shows "(source being = source later \<and> prior disposition later) \<and> \<not> prior disposition being"
  using assms by metis

lemma dimensions_can_presuppose_corporeity_and_yet_be_available_in_the_explanation_of_a_later_distinction_of_parts:
  fixes corporeity dimension portions :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "rank corporeity < rank dimension"
    "rank dimension < rank portions"
  shows "(rank corporeity < rank portions \<and> rank dimension < rank portions) \<and> \<not> rank dimension < rank corporeity"
  using assms by auto

lemma the_accidental_motive_power_can_be_indispensable_for_motion_without_mediating_the_souls_giving_being:
  fixes power :: "'kind"
    and mediatesMotion mediatesBeing accidental :: "'kind \<Rightarrow> bool"
  assumes "mediatesMotion power \<and> accidental power"
    "\<forall> x. accidental x \<longrightarrow> \<not> mediatesBeing x"
  shows "(mediatesMotion power \<and> \<not> mediatesBeing power) \<and> \<not> (\<forall> x. mediatesMotion x \<longrightarrow> mediatesBeing x)"
  using assms by blast

end
