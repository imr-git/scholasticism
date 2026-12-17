theory Aquinas_FreedomOfChoiceAndTheScopeOfImpeccability
  imports Aquinas_WillingPermissionAndGoodsAttendantOnLoss
begin

lemma jeromes_contrast_with_created_agents_yields_a_denial_of_divine_freedom_only_if_freedom_universally_requires_fallibility:
  fixes god :: "'kind"
    and free canSin :: "'kind \<Rightarrow> bool"
  assumes "\<not> canSin god"
    "\<forall> x. free x \<longrightarrow> canSin x"
  shows "\<not> free god"
  using assms by auto

lemma the_seen_envy_of_the_disciples_furnishes_an_instance_of_creaturely_fallibility_without_deciding_every_sense_of_freedom:
  fixes disciple :: "'kind"
    and holy susceptible actuallyEnvies :: "'kind \<Rightarrow> bool"
  assumes "holy disciple \<and> actuallyEnvies disciple"
    "\<forall> x. actuallyEnvies x \<longrightarrow> susceptible x"
  shows "\<exists> x. holy x \<and> susceptible x"
  using assms by auto

lemma the_definition_by_choice_of_good_and_evil_would_exclude_a_will_that_never_wills_culpa:
  fixes god :: "'kind"
    and rationalChoice canChooseGood canChooseFault :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. rationalChoice x \<longrightarrow> canChooseGood x \<and> canChooseFault x"
    "\<not> canChooseFault god"
  shows "\<not> rationalChoice god"
  using assms by auto

lemma ambroses_reading_of_the_distribution_of_gifts_attributes_a_decision_to_the_spirit:
  fixes spirit :: "'person"
    and healing mightyWorks :: "'kind"
    and distributes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and exercisesJudgment :: "'person \<Rightarrow> bool"
  assumes "distributes spirit healing \<and> distributes spirit mightyWorks"
    "healing \<noteq> mightyWorks"
    "\<forall> p x y. distributes p x \<longrightarrow> distributes p y \<longrightarrow> x \<noteq> y \<longrightarrow> exercisesJudgment p"
  shows "exercisesJudgment spirit"
  using assms by auto

lemma the_divine_goodness_is_necessary_as_an_end_while_an_act_concerning_a_created_good_can_be_free:
  fixes god work :: "'kind"
    and willed necessary freeChoice :: "'kind \<Rightarrow> bool"
  assumes "necessary god"
    "\<forall> x. x \<noteq> god \<longrightarrow> willed x \<longrightarrow> \<not> necessary x"
    "\<forall> x. willed x \<longrightarrow> \<not> necessary x \<longrightarrow> freeChoice x"
    "willed work \<and> work \<noteq> god"
  shows "necessary god \<and> freeChoice work"
  using freedom_with_respect_to_created_goods[where god=god and willed=willed and necessary=necessary and freeChoice=freeChoice, OF assms(1-3)] assms(4) by blast

lemma lombards_restriction_of_jerome_to_the_creaturely_two_way_sense_is_compatible_with_divine_choice_among_goods:
  fixes god :: "'kind"
    and creaturelyChoice canSin freelyWillsGood :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. creaturelyChoice x \<longrightarrow> canSin x"
    "\<not> canSin god"
    "freelyWillsGood god"
  shows "\<not> creaturelyChoice god \<and> (\<exists> x. freelyWillsGood x \<and> \<not> canSin x)"
  using the_creaturely_two_way_sense_of_free_choice_cannot_be_attributed_to_an_impeccable_god[where god=god and freeInCreaturelySense=creaturelyChoice and canSin=canSin and freelyWillsGood=freelyWillsGood, OF assms] .

lemma the_alternatives_of_sitting_and_refraining_do_not_require_divergence_in_culpability:
  fixes sit refrain :: "'kind"
    and available culpable :: "'kind \<Rightarrow> bool"
  assumes "available sit \<and> available refrain"
    "sit \<noteq> refrain"
    "\<not> culpable sit \<and> \<not> culpable refrain"
  shows "\<not> (\<forall> x y. available x \<longrightarrow> available y \<longrightarrow> x \<noteq> y \<longrightarrow> culpable x \<or> culpable y)"
  using assms by auto

end
