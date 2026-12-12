theory Ends_Of_Offering_And_Measures_Of_Religious_Praise_Disputed
  imports One_Ground_Of_Honor_And_The_Scope_Of_Sacrifice_Disputed
begin

lemma augustines_ascription_of_worship_to_the_theological_virtues_does_not_by_itself_exclude_a_commanded_act:
  fixes participatesInWorship theological :: "'v \<Rightarrow> bool"
    and religion :: "'v"
  assumes "participatesInWorship religion"
    "\<forall> v. participatesInWorship v \<longrightarrow> theological v"
  shows "theological religion"
  using assms by blast

lemma the_objection_from_a_sole_divine_end_requires_identifying_an_end_with_an_immediate_object:
  fixes directedToGod godAsObject theological :: "'v \<Rightarrow> bool"
    and religion :: "'v"
  assumes "directedToGod religion"
    "\<forall> v. directedToGod v \<longrightarrow> godAsObject v"
    "\<forall> v. godAsObject v \<longrightarrow> theological v"
  shows "theological religion"
  using assms by blast

lemma the_objection_by_elimination_uses_an_exhaustive_division_and_two_distinct_exclusions:
  fixes intellectual moral theological :: "'v \<Rightarrow> bool"
    and religion :: "'v"
  assumes "intellectual religion \<or> moral religion \<or> theological religion"
    "\<not> intellectual religion"
    "\<not> moral religion"
  shows "theological religion"
  using assms by blast

lemma a_part_of_justice_falls_under_the_moral_classification_in_the_argument_of_the_contrary:
  fixes annexedToJustice moralVirtue :: "'v \<Rightarrow> bool"
    and religion :: "'v"
  assumes "annexedToJustice religion"
    "\<forall> v. annexedToJustice v \<longrightarrow> moralVirtue v"
  shows "moralVirtue religion"
  using assms by blast

lemma a_virtue_concerned_with_the_end_can_direct_a_distinct_virtue_concerned_with_the_offering:
  fixes directs performs :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and worshipThrough :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and theological religion :: "'v"
    and offering :: "'a"
  assumes "directs theological offering"
    "performs religion offering"
    "\<forall> v a. directs v a \<longrightarrow> performs religion a \<longrightarrow> worshipThrough a v"
  shows "worshipThrough offering theological"
  using assms by blast

lemma religion_provides_a_counterexample_to_identifying_every_divine_end_with_a_direct_divine_object:
  fixes reachesGodAsEnd directlyHasGodAsObject :: "'v \<Rightarrow> bool"
    and religion :: "'v"
  assumes "reachesGodAsEnd religion"
    "\<not> directlyHasGodAsObject religion"
  shows "\<not> (\<forall> v. reachesGodAsEnd v \<longrightarrow> directlyHasGodAsObject v)"
  using assms by (rule the_immediate_object_of_worship_and_the_one_honored_are_distinct_roles)

lemma equal_quantities_of_observance_can_differ_in_fittingness_when_the_recipient_differs:
  "\<exists>(quantity :: bool \<Rightarrow> nat) (fittingRecipient :: bool \<Rightarrow> bool).
    quantity True = quantity False \<and> fittingRecipient True \<and> \<not> fittingRecipient False"
  by (rule exI[of _ "\<lambda>_. (1 :: nat)"], rule exI[of _ "\<lambda>directedToGod. directedToGod = True"], simp)

lemma the_objection_from_equal_return_assumes_that_any_failure_of_equality_counts_against_moral_perfection:
  fixes equalReturn reachesMoralMeasure :: "'a \<Rightarrow> bool"
    and worship :: "'a"
  assumes "\<not> equalReturn worship"
    "\<forall> a. reachesMoralMeasure a \<longrightarrow> equalReturn a"
  shows "\<not> reachesMoralMeasure worship"
  using assms by blast

lemma the_comparison_of_giving_bread_to_the_hungry_and_worship_assumes_benefit_to_the_recipient_is_the_sole_measure:
  fixes recipientNeed praise :: "'a \<Rightarrow> nat"
    and relief worship :: "'a"
  assumes "recipientNeed worship < recipientNeed relief"
    "\<forall> a b. recipientNeed a < recipientNeed b \<longrightarrow> praise a < praise b"
  shows "praise worship < praise relief"
  using assms by blast

lemma the_necessity_objection_passes_from_a_greater_debt_to_less_praise_in_two_steps:
  fixes debt necessity praise :: "'a \<Rightarrow> nat"
    and worship other :: "'a"
  assumes "debt other < debt worship"
    "\<forall> a b. debt a < debt b \<longrightarrow> necessity a < necessity b"
    "\<forall> a b. necessity a < necessity b \<longrightarrow> praise b < praise a"
  shows "praise worship < praise other"
  using assms by blast

lemma the_order_of_the_decalogue_transfers_to_virtues_only_under_the_contrarys_rule_about_precepts:
  fixes preceptRank virtueRank :: "'v \<Rightarrow> nat"
    and religion other :: "'v"
  assumes "preceptRank religion < preceptRank other"
    "\<forall> a b. preceptRank a < preceptRank b \<longrightarrow> virtueRank a < virtueRank b"
  shows "virtueRank religion < virtueRank other"
  using assms by blast

lemma a_limit_of_power_can_prevent_equal_repayment_while_the_will_fully_offers_what_it_can:
  fixes givesWithinPower equalsDebt fullWillingPraise :: "'a \<Rightarrow> bool"
    and offering :: "'a"
  assumes "givesWithinPower offering"
    "\<not> equalsDebt offering"
    "\<forall> a. givesWithinPower a \<longrightarrow> fullWillingPraise a"
  shows "fullWillingPraise offering \<and> \<not> equalsDebt offering"
  using assms by blast

lemma a_good_received_by_the_worshipper_is_compatible_with_the_absence_of_gain_to_god:
  fixes benefits :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and worship :: "'a"
    and worshipper god :: "'p"
  assumes "benefits worship worshipper"
    "\<not> benefits worship god"
  shows "(\<exists> p. benefits worship p) \<and> \<not> benefits worship god"
  using assms by blast

lemma the_absence_of_supererogation_is_compatible_with_the_merit_of_a_duty_willingly_performed:
  fixes owed voluntary supererogatory meritorious :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "owed act"
    "voluntary act"
    "\<forall> a. owed a \<longrightarrow> \<not> supererogatory a"
    "\<forall> a. owed a \<longrightarrow> voluntary a \<longrightarrow> meritorious a"
  shows "meritorious act \<and> \<not> supererogatory act"
  using assms by blast

end
