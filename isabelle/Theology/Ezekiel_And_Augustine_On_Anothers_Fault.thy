theory Ezekiel_And_Augustine_On_Anothers_Fault
  imports The_Child_Of_Classicianus_And_The_Gift_To_Common_Nature Job_And_The_Man_Born_Blind
begin

lemma the_family_language_of_exodus_and_matthew_places_later_people_under_a_warning_but_does_not_by_itself_classify_the_consequence_as_spiritual:
  fixes child :: "'p"
    and warned visited spiritual :: "'p \<Rightarrow> bool"
  assumes "warned child"
    "\<forall> p. warned p \<longrightarrow> visited p"
    "\<forall> p. visited p \<longrightarrow> spiritual p"
  shows "visited child \<and> spiritual child"
  using assms by blast

lemma the_qualification_in_exodus_and_the_imitation_in_matthew_allow_a_warning_to_descendants_without_imputing_a_fathers_personal_deed_to_every_child:
  fixes child :: "'p"
    and descends hates visited personallyLiable sharesOffense bodilyLoss spiritualSentence imitates :: "'p \<Rightarrow> bool"
  assumes "descends child"
    "\<not> hates child"
    "\<forall> p. visited p \<longrightarrow> hates p"
    "\<forall> p. hates p \<longrightarrow> personallyLiable p"
    "\<not> sharesOffense child"
    "bodilyLoss child"
    "\<forall> p. spiritualSentence p \<longrightarrow> sharesOffense p"
    "\<forall> p. imitates p \<longrightarrow> sharesOffense p"
  shows "(bodilyLoss child \<and> \<not> spiritualSentence child \<and> \<not> imitates child) \<and> \<not> (\<forall> p. descends p \<longrightarrow> visited p)"
proof -
 note h = the_visitations_in_exodus_do_not_charge_an_unparticipating_child_with_a_parents_later_personal_offense[where child=child and descends=descends and hates=hates and visited=visited and personallyLiable=personallyLiable and sharesOffense=sharesOffense and bodilyLoss=bodilyLoss and spiritualSentence=spiritualSentence, OF assms(1-7)]
 from h assms(5,8) show ?thesis by blast
qed

lemma transferring_the_example_from_human_law_to_divine_justice_presupposes_agreement_about_the_kind_of_penalty:
  fixes child :: "'p"
    and temporal :: "'k"
    and humanRule divineRule :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "humanRule child temporal"
    "\<forall> p k. humanRule p k \<longrightarrow> divineRule p k"
  shows "divineRule child temporal"
  using assms by blast

lemma an_outward_consequence_intended_to_deter_later_wrongdoing_does_not_itself_establish_that_its_bearer_is_spiritually_culpable:
  fixes person observer :: "'p"
    and outward spirituallyGuilty :: "'p \<Rightarrow> bool"
    and intendedToDeter :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "outward person"
    "intendedToDeter person observer"
    "\<not> spirituallyGuilty person"
  shows "(outward person \<and> intendedToDeter person observer) \<and> \<not> (\<forall> p. outward p \<longrightarrow> spirituallyGuilty p)"
  using assms by blast

lemma holding_imitators_responsible_applies_the_same_principle_to_a_stranger_and_a_descendant_who_make_the_same_choice:
  fixes relative stranger :: "'p"
    and imitates liable :: "'p \<Rightarrow> bool"
  assumes "imitates relative \<and> imitates stranger"
    "\<forall> p. imitates p \<longrightarrow> liable p"
  shows "liable relative \<and> liable stranger"
  using assms by blast

lemma household_example_can_explain_a_different_exposure_to_a_warning_without_making_descent_sufficient_for_personal_guilt:
  fixes child outsider :: "'p"
    and household observes imitates culpable :: "'p \<Rightarrow> bool"
  assumes "household child \<and> \<not> household outsider"
    "\<forall> p. household p \<longrightarrow> observes p"
    "\<not> imitates child"
    "\<forall> p. culpable p \<longrightarrow> imitates p"
  shows "(observes child \<and> \<not> culpable child) \<and> \<not> (\<forall> p. household p \<longrightarrow> culpable p)"
  using assms by blast

lemma ezekiels_righteous_son_can_see_and_refuse_his_fathers_deeds_and_thereby_exemplify_the_prophets_rule_of_personal_accountability:
  fixes son father :: "'p"
    and sees refuses bearsParentalFault :: "'p \<Rightarrow> bool"
    and doesWrong :: "'p \<Rightarrow> bool"
  assumes "sees son \<and> refuses son"
    "doesWrong father"
    "\<forall> p. refuses p \<longrightarrow> \<not> doesWrong p"
    "\<forall> p. bearsParentalFault p \<longrightarrow> doesWrong p"
  shows "(sees son \<and> \<not> bearsParentalFault son) \<and> son \<noteq> father"
  using assms by metis

lemma bearing_anothers_satisfaction_or_temporal_burden_can_coexist_with_freedom_from_spiritual_penalty_for_that_persons_private_fault:
  fixes innocent :: "'p"
    and personallyGuilty spiritualPenalty bearsSatisfaction temporal :: "'p \<Rightarrow> bool"
  assumes "bearsSatisfaction innocent"
    "\<not> personallyGuilty innocent"
    "\<forall> p. spiritualPenalty p \<longrightarrow> personallyGuilty p"
    "temporal innocent"
  shows "(bearsSatisfaction innocent \<and> temporal innocent \<and> \<not> spiritualPenalty innocent) \<and> \<not> (\<forall> p. temporal p \<longrightarrow> spiritualPenalty p)"
proof -
 note h = spiritual_loss_as_punishment_requires_personal_fault[where personallyGuilty=personallyGuilty and spiritualPenalty=spiritualPenalty and bearsSatisfaction=bearsSatisfaction and a=innocent, OF assms(1-3)]
 from h assms(4) show ?thesis by blast
qed

end
