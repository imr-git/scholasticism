theory Aquinas_TheGraceThatDisposesAPersonForDivineIndwelling
  imports Aquinas_OriginTermsAndTheirEternalOrTemporalEnds
begin

lemma equating_the_gift_by_which_a_recipient_is_prepared_with_everything_given_would_exclude_the_person:
  fixes spirit :: "'kind"
    and given createdDisposition :: "'kind \<Rightarrow> bool"
  assumes "given spirit"
    "\<not> createdDisposition spirit"
  shows "(\<exists> x. given x \<and> \<not> createdDisposition x) \<and> \<not> (\<forall> x. given x \<longrightarrow> createdDisposition x)"
  using the_genitive_in_gift_of_the_spirit_can_name_the_person_given_and_excludes_a_created_effects_only_reading[where named=spirit and spirit=spirit and given=given and effect=createdDisposition] assms by blast

lemma an_efficient_cause_cannot_be_explained_by_its_effect_in_the_same_asymmetric_causal_order:
  fixes spirit grace :: "'kind"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "produces spirit grace"
    "\<forall> x y. produces x y \<longrightarrow> \<not> produces y x"
  shows "\<not> produces grace spirit \<and> spirit \<noteq> grace"
  using assms by metis

lemma unrestricted_inference_from_a_mental_cognition_to_mission_would_include_a_non_sanctifying_gift_of_knowledge:
  fixes knower :: "'person"
    and knows sentTo sanctified :: "'person \<Rightarrow> bool"
  assumes "knows knower \<and> \<not> sanctified knower"
    "\<forall> p. knows p \<longrightarrow> sentTo p"
  shows "(sentTo knower \<and> \<not> sanctified knower) \<and> \<not> (\<forall> p. sentTo p \<longrightarrow> sanctified p)"
  using assms by blast

lemma an_apostolic_sign_requires_an_inference_about_the_ground_of_giving_before_it_can_displace_sanctifying_grace:
  fixes miracle :: "'kind"
    and purpose ground sanctifying :: "'kind \<Rightarrow> bool"
  assumes "purpose miracle"
    "\<not> sanctifying miracle"
    "\<forall> g. purpose g \<longrightarrow> ground g"
  shows "(\<exists> x. ground x \<and> \<not> sanctifying x) \<and> \<not> (\<forall> x. ground x \<longrightarrow> sanctifying x)"
  using assms by blast

lemma the_sanctification_of_the_temporal_recipient_requires_the_disposition_proper_to_sanctifying_grace:
  fixes sentTo sanctified hasGrace :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. sentTo p \<longrightarrow> sanctified p"
    "\<forall> p. sanctified p \<longrightarrow> hasGrace p"
  shows "(\<forall> p. sentTo p \<longrightarrow> hasGrace p) \<and> (\<forall> p. \<not> hasGrace p \<longrightarrow> \<not> sentTo p)"
  using assms by blast

lemma the_universal_presence_of_the_cause_and_the_temples_possession_of_the_spirit_have_distinct_extents:
  fixes creature saint :: "'person"
    and present hasSpirit lovesGod fatherDwells sonDwells :: "'person \<Rightarrow> bool"
  assumes "present creature"
    "\<not> lovesGod creature"
    "\<forall> p. hasSpirit p \<longrightarrow> lovesGod p"
    "hasSpirit saint"
    "\<forall> p. hasSpirit p \<longrightarrow> fatherDwells p \<and> sonDwells p"
  shows "(\<exists> p. present p \<and> \<not> hasSpirit p) \<and> (\<exists> p. hasSpirit p \<and> fatherDwells p \<and> sonDwells p)"
  using the_shared_indwelling_of_the_three_remains_distinct_from_their_universal_presence[where creature=creature and saint=saint and present=present and hasSpirit=hasSpirit and lovesGod=lovesGod and fatherDwells=fatherDwells and sonDwells=sonDwells, OF assms] .

lemma free_enjoyment_mediates_between_the_person_being_possessed_and_the_necessity_of_grace:
  fixes receivesPerson canEnjoy hasGrace :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. receivesPerson p \<longleftrightarrow> canEnjoy p"
    "\<forall> p. canEnjoy p \<longrightarrow> hasGrace p"
    "\<forall> p. hasGrace p \<longrightarrow> canEnjoy p"
  shows "(\<forall> p. receivesPerson p \<longleftrightarrow> hasGrace p) \<and> (\<forall> p. hasGrace p \<longrightarrow> receivesPerson p \<and> canEnjoy p)"
  using assms by blast

lemma use_of_the_created_disposition_and_enjoyment_of_the_divine_person_have_different_objects:
  fixes soul :: "'person"
    and grace spirit :: "'kind"
    and created :: "'kind \<Rightarrow> bool"
    and uses enjoys isGiven :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "uses soul grace \<and> created grace"
    "enjoys soul spirit \<and> \<not> created spirit"
    "\<forall> p g. uses p g \<longrightarrow> isGiven p g"
    "\<forall> p g. enjoys p g \<longrightarrow> isGiven p g"
  shows "(isGiven soul grace \<and> isGiven soul spirit \<and> grace \<noteq> spirit) \<and> \<not> (\<forall> g. isGiven soul g \<longrightarrow> created g)"
  using assms by metis

lemma efficient_giving_and_disposition_to_possess_have_different_termini_and_need_no_circular_cause:
  fixes spirit grace possessionEvent :: "'kind"
    and produces disposesFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "produces spirit grace"
    "disposesFor grace possessionEvent"
    "\<forall> a b. produces a b \<longrightarrow> \<not> produces b a"
    "possessionEvent \<noteq> spirit"
  shows "(produces spirit grace \<and> disposesFor grace possessionEvent \<and> \<not> produces grace spirit) \<and> possessionEvent \<noteq> spirit"
  using assms by blast

lemma cognition_through_an_effect_can_be_present_without_the_loving_possession_required_for_indwelling:
  fixes learner :: "'person"
    and knows loves possesses :: "'person \<Rightarrow> bool"
  assumes "knows learner"
    "\<not> loves learner"
    "\<forall> p. possesses p \<longrightarrow> loves p"
  shows "(knows learner \<and> \<not> possesses learner) \<and> \<not> (\<forall> p. knows p \<longrightarrow> possesses p)"
  using assms by blast

lemma the_same_miraculous_sign_can_accompany_personal_giving_or_only_a_power_from_the_spirit:
  fixes apostle signAlone :: "'person"
    and hasSign grace personallyGiven giftedPower :: "'person \<Rightarrow> bool"
  assumes "(hasSign apostle \<and> grace apostle) \<and> (hasSign signAlone \<and> \<not> grace signAlone)"
    "\<forall> p. personallyGiven p \<longleftrightarrow> grace p"
    "\<forall> p. hasSign p \<longrightarrow> giftedPower p"
  shows "(personallyGiven apostle \<and> giftedPower apostle) \<and> (giftedPower signAlone \<and> \<not> personallyGiven signAlone) \<and> \<not> (\<forall> p. hasSign p \<longrightarrow> personallyGiven p)"
  using assms by blast

end
