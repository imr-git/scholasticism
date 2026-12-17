theory Aquinas_CompassionReliefAndTheForgivenessOfAnOffense
  imports Aquinas_TheTruthOfAWorkUnderItsRule
begin

lemma the_damascenes_classification_of_pity_under_sorrow_excludes_the_passion_from_an_impassible_agent:
  fixes god :: "'kind"
    and affectedPity grieves merciful :: "'kind \<Rightarrow> bool"
  assumes "\<forall> a. affectedPity a \<longrightarrow> grieves a"
    "\<not> grieves god"
    "\<forall> a. merciful a \<longrightarrow> affectedPity a"
  shows "\<not> affectedPity god \<and> \<not> merciful god"
  using assms by auto

lemma second_timothy_excludes_a_mercy_that_would_require_repudiating_what_god_has_said:
  fixes merciful relinquishesJustice deniesWord deniesSelf :: "'kind \<Rightarrow> bool"
  assumes "\<forall> a. merciful a \<longrightarrow> relinquishesJustice a"
    "\<forall> a. relinquishesJustice a \<longrightarrow> deniesWord a"
    "\<forall> a. deniesWord a \<longrightarrow> deniesSelf a"
    "\<forall> a. \<not> deniesSelf a"
  shows "\<not> (\<exists> a. merciful a)"
  using assms by auto

lemma the_psalms_praise_of_the_merciful_lord_refutes_an_unqualified_denial_of_the_predicate:
  fixes lord :: "'kind"
    and merciful wondrousWorks :: "'kind \<Rightarrow> bool"
  assumes "merciful lord \<and> wondrousWorks lord"
  shows "\<not> (\<forall> x. wondrousWorks x \<longrightarrow> \<not> merciful x)"
  using assms by auto

lemma the_removal_of_anothers_defect_by_the_gift_of_perfection_is_mercy_in_effect:
  fixes sufferer :: "'person"
    and lacking relieved :: "'person \<Rightarrow> bool"
    and lacks supplied :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and grievesOver :: "'person \<Rightarrow> bool"
  assumes "lacking sufferer"
    "\<forall> x. lacking x \<longrightarrow> (\<exists> p. lacks x p)"
    "\<forall> p. lacks sufferer p \<longrightarrow> supplied sufferer p"
    "\<forall> x p. lacks x p \<longrightarrow> supplied x p \<longrightarrow> relieved x"
    "\<not> grievesOver sufferer"
  shows "relieved sufferer \<and> \<not> grievesOver sufferer"
  using mercy_in_the_effect_of_removing_defect[where defect=lacking and lacks=lacks and supplied=supplied and relieved=relieved, OF assms(2,4)] assms(1,3,5) by blast

lemma the_same_grant_can_exhibit_goodness_justice_generosity_and_mercy_under_four_respects:
  fixes gift :: "'kind"
    and perfection proportionate disinterested repairsLack good just liberal merciful :: "'kind \<Rightarrow> bool"
  assumes "perfection gift \<and> proportionate gift \<and> disinterested gift \<and> repairsLack gift"
    "(\<forall> a. perfection a \<longrightarrow> good a) \<and> (\<forall> a. proportionate a \<longrightarrow> just a) \<and> (\<forall> a. disinterested a \<longrightarrow> liberal a) \<and> (\<forall> a. repairsLack a \<longrightarrow> merciful a)"
  shows "good gift \<and> just gift \<and> liberal gift \<and> merciful gift"
  using assms by auto

lemma excluding_sorrow_leaves_open_the_effect_that_sorrow_usually_prompts:
  fixes work :: "'kind"
    and relieves motivatedBySorrow effectiveMercy :: "'kind \<Rightarrow> bool"
  assumes "relieves work"
    "\<forall> a. relieves a \<longrightarrow> effectiveMercy a"
    "\<not> motivatedBySorrow work"
  shows "effectiveMercy work \<and> \<not> (\<forall> a. effectiveMercy a \<longrightarrow> motivatedBySorrow a)"
  using assms by auto

lemma paying_two_hundred_on_a_debt_of_one_hundred_disposes_of_the_debt_and_leaves_a_free_gift:
  fixes due paid :: "nat"
  assumes "due = 100"
    "paid = 200"
  shows "due \<le> paid \<and> paid - due = 100 \<and> due < paid"
  using assms by simp

lemma remitting_an_injury_to_oneself_can_count_as_a_gift_without_any_material_transfer:
  fixes pardon :: "'kind"
    and material benefits mercy alms personalClaim :: "'kind \<Rightarrow> bool"
  assumes "personalClaim pardon"
    "benefits pardon"
    "\<not> material pardon"
    "\<forall> a. benefits a \<longrightarrow> mercy a"
    "\<forall> a. mercy a \<longrightarrow> alms a"
  shows "(personalClaim pardon \<and> alms pardon) \<and> \<not> (\<forall> a. alms a \<longrightarrow> material a)"
  using forgiving_an_enemy_is_a_work_of_mercy_even_when_no_material_good_is_transferred[where forgiveness=pardon and materialTransfer=material and benefitsEnemy=benefits and merciful=mercy and countedAsAlms=alms, OF assms(2-5)] assms(1) by blast

end
