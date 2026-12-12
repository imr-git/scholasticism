theory Aquinas_JusticeInDistributionAndTheGroundOfWhatIsDue
  imports Aquinas_SignsAndSubordinateCausesInLombard
begin

lemma excluding_temperance_excludes_justice_only_under_a_shared_condition_for_all_moral_virtues:
  fixes temperance justice :: "'kind"
    and moral attributed :: "'kind \<Rightarrow> bool"
  assumes "moral temperance \<and> moral justice"
    "\<forall> x y. moral x \<longrightarrow> moral y \<longrightarrow> attributed x \<longrightarrow> attributed y"
    "\<not> attributed temperance"
  shows "\<not> attributed justice"
  using assms(2)[rule_format,of justice temperance] assms(1,3) by blast

lemma pauls_appeal_to_the_counsel_of_gods_will_excludes_justice_only_if_counsel_amounts_to_arbitrary_choice:
  fixes divineWork counseled arbitrary just :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. divineWork x \<longrightarrow> counseled x"
    "\<forall> x. counseled x \<longrightarrow> arbitrary x"
    "\<forall> x. arbitrary x \<longrightarrow> \<not> just x"
  shows "\<forall> x. divineWork x \<longrightarrow> \<not> just x"
  using assms by auto

lemma rendering_what_is_due_would_require_a_prior_creditor_if_every_due_had_arisen_by_exchange:
  fixes justWork rendersDue repaysCreditor :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. justWork x \<longrightarrow> rendersDue x"
    "\<forall> x. rendersDue x \<longrightarrow> repaysCreditor x"
    "\<forall> x. \<not> repaysCreditor x"
  shows "\<not> (\<exists> x. justWork x)"
  using assms by auto

lemma boethiuss_distinction_excludes_justice_from_the_simple_essence_only_if_action_and_essence_are_disjoint:
  fixes justice :: "'kind"
    and respectsAct essential divine :: "'kind \<Rightarrow> bool"
  assumes "respectsAct justice"
    "\<forall> x. respectsAct x \<longrightarrow> \<not> essential x"
    "\<forall> x. divine x \<longrightarrow> essential x"
  shows "\<not> divine justice"
  using assms by auto

lemma the_lord_is_the_subject_of_the_psalms_predication_of_righteousness:
  fixes lord :: "'kind"
    and righteous lovesRighteousDeeds :: "'kind \<Rightarrow> bool"
  assumes "righteous lord \<and> lovesRighteousDeeds lord"
  shows "\<exists> x. righteous x \<and> lovesRighteousDeeds x"
  using assms by auto

lemma an_ordered_distribution_to_natural_and_voluntary_subjects_can_be_just_without_repaying_an_earlier_gift:
  fixes natural voluntary :: "'kind"
    and creature proportionate repays priorGift :: "'kind \<Rightarrow> bool"
  assumes "creature natural \<and> creature voluntary"
    "\<forall> x. creature x \<longrightarrow> proportionate x"
    "\<forall> x. repays x \<longrightarrow> priorGift x"
    "\<forall> x. \<not> priorGift x"
  shows "(proportionate natural \<and> proportionate voluntary) \<and> \<not> (\<exists> x. repays x)"
  using distributive_justice_without_exchange[where creature=creature and proportionate=proportionate and repays=repays and previouslyGiven=priorGift, OF assms(2-4)] assms(1) by blast

lemma justice_about_giving_and_temperance_about_desire_have_different_conditions_of_attribution:
  fixes justice temperance :: "'kind"
    and requiresPassion concernsGiving proper :: "'kind \<Rightarrow> bool"
  assumes "requiresPassion temperance"
    "\<forall> x. requiresPassion x \<longrightarrow> \<not> proper x"
    "concernsGiving justice"
    "\<forall> x. concernsGiving x \<longrightarrow> proper x"
  shows "proper justice \<and> \<not> proper temperance \<and> justice \<noteq> temperance"
  using assms by auto

lemma wisdom_as_the_internal_rule_of_the_divine_will_suffices_for_rectitude_without_a_superior_legislator:
  fixes willed accordingToWisdom just :: "'kind \<Rightarrow> bool"
    and legislator god :: "'kind"
    and superior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. willed x \<longrightarrow> accordingToWisdom x"
    "\<forall> x. accordingToWisdom x \<longrightarrow> just x"
    "\<forall> x. \<not> superior x god"
  shows "(\<forall> x. willed x \<longrightarrow> just x) \<and> \<not> superior legislator god"
  using assms by auto

lemma a_creature_can_receive_what_its_nature_requires_without_becoming_a_prior_creditor_of_god:
  fixes hands human god :: "'kind"
    and orderedTo creditorOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and designedFor dueTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "designedFor hands human"
    "\<forall> x y. designedFor x y \<longrightarrow> dueTo x y"
    "\<forall> x y. creditorOf x y \<longrightarrow> orderedTo y x"
    "\<not> orderedTo god human"
  shows "dueTo hands human \<and> \<not> creditorOf human god"
  using assms by auto

lemma anselms_two_respects_for_justice_distinguish_deserved_punishment_from_fitting_pardon:
  fixes punishment pardon :: "'kind"
    and fitsDesert fitsGoodness just :: "'kind \<Rightarrow> bool"
  assumes "fitsDesert punishment"
    "fitsGoodness pardon \<and> \<not> fitsDesert pardon"
    "(\<forall> x. fitsDesert x \<longrightarrow> just x) \<and> (\<forall> x. fitsGoodness x \<longrightarrow> just x)"
  shows "(just punishment \<and> just pardon) \<and> \<not> (\<forall> x. just x \<longrightarrow> fitsDesert x)"
  using assms by auto

lemma the_source_of_a_just_act_can_be_essential_although_goodness_is_predicated_more_widely:
  fixes divineBeing source creature :: "'kind"
    and actsJustly good just :: "'kind \<Rightarrow> bool"
  assumes "source = divineBeing"
    "actsJustly source"
    "good creature \<and> \<not> just creature"
  shows "actsJustly divineBeing \<and> \<not> (\<forall> x. good x \<longrightarrow> just x)"
  using assms by auto

end
