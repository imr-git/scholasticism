theory Kinds_And_Objects_Of_Sexual_Wrong
  imports Desire_And_Moral_Order
begin

lemma a_difference_in_circumstance_need_not_be_a_difference_in_moral_species:
  fixes formalObject :: "'a \<Rightarrow> 'o"
    and kind :: "'a \<Rightarrow> 'k"
    and differentCircumstance :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "differentCircumstance first second"
    "formalObject first = formalObject second"
    "\<forall> a c. formalObject a = formalObject c \<longrightarrow> kind a = kind c"
  shows "differentCircumstance first second \<and> kind first = kind second"
  using assms by blast

lemma provision_in_one_case_does_not_establish_a_universal_institutional_guarantee:
  fixes outsideMarriage adequateProvision :: "'p \<Rightarrow> bool"
    and provided unprovided :: "'p"
  assumes "outsideMarriage provided \<and> adequateProvision provided"
    "outsideMarriage unprovided \<and> \<not> adequateProvision unprovided"
  shows "(\<exists> p. outsideMarriage p \<and> adequateProvision p) \<and> \<not> (\<forall> p. outsideMarriage p \<longrightarrow> adequateProvision p)"
  using assms by blast

lemma rankings_by_kind_depend_on_the_order_of_the_goods_harmed:
  fixes graverByObject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and propertyWrong sexualWrong homicide :: "'a"
  assumes "graverByObject sexualWrong propertyWrong"
    "graverByObject homicide sexualWrong"
    "\<forall> a b c. graverByObject a b \<longrightarrow> graverByObject b c \<longrightarrow> graverByObject a c"
  shows "graverByObject homicide propertyWrong"
  using assms by blast

lemma a_gesture_in_itself_can_have_an_innocent_social_purpose:
  fixes outwardGesture fittingSocialEnd lustfulIntention :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "outwardGesture greeting"
    "fittingSocialEnd greeting"
    "\<not> lustfulIntention greeting"
  shows "\<exists> a. outwardGesture a \<and> fittingSocialEnd a \<and> \<not> lustfulIntention a"
  using assms by blast

lemma absence_of_free_judgment_in_sleep_blocks_attribution_of_the_sleeping_event_itself:
  fixes sleepingEvent hasFreeJudgment culpableInItself :: "'a \<Rightarrow> bool"
    and event :: "'a"
  assumes "sleepingEvent event"
    "\<forall> a. sleepingEvent a \<longrightarrow> \<not> hasFreeJudgment a"
    "\<forall> a. culpableInItself a \<longrightarrow> hasFreeJudgment a"
  shows "\<not> culpableInItself event"
  using assms by blast

lemma a_historical_social_condition_enters_the_authors_definition_of_stuprum:
  fixes withinGuardianship includesSocialInjury authorsStuprum :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "withinGuardianship act"
    "includesSocialInjury act"
    "\<forall> a. withinGuardianship a \<longrightarrow> includesSocialInjury a \<longrightarrow> authorsStuprum a"
  shows "authorsStuprum act"
  using assms by blast

record historical_case_features =
  forcible_taking :: bool
  guarded_status_violation :: bool
lemma the_two_historical_categories_overlap_without_being_identical:
  "(\<exists>x :: historical_case_features. forcible_taking x \<and> guarded_status_violation x) \<and>
   (\<exists>x :: historical_case_features. forcible_taking x \<and> \<not> guarded_status_violation x) \<and>
   (\<exists>x :: historical_case_features. \<not> forcible_taking x \<and> guarded_status_violation x)"
proof (intro conjI)
  show "\<exists>x :: historical_case_features. forcible_taking x \<and> guarded_status_violation x"
    by (intro exI[where x="\<lparr>forcible_taking=True, guarded_status_violation=True\<rparr>"]) simp
  show "\<exists>x :: historical_case_features. forcible_taking x \<and> \<not> guarded_status_violation x"
    by (intro exI[where x="\<lparr>forcible_taking=True, guarded_status_violation=False\<rparr>"]) simp
  show "\<exists>x :: historical_case_features. \<not> forcible_taking x \<and> guarded_status_violation x"
    by (intro exI[where x="\<lparr>forcible_taking=False, guarded_status_violation=True\<rparr>"]) simp
qed

lemma adultery_includes_the_violation_of_an_existing_marital_bond:
  fixes adulterous intrudesOnMarriage additionalRelationalWrong :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "adulterous act"
    "\<forall> a. adulterous a \<longrightarrow> intrudesOnMarriage a"
    "\<forall> a. intrudesOnMarriage a \<longrightarrow> additionalRelationalWrong a"
  shows "additionalRelationalWrong act"
  using assms by blast

lemma kinship_can_supply_an_additional_ground_for_an_obligation_of_reverence:
  fixes closeKin owesFamilyReverence :: "'p \<Rightarrow> bool"
    and standingDebt :: "'p \<Rightarrow> bool"
    and relative :: "'p"
  assumes "closeKin relative"
    "\<forall> p. closeKin p \<longrightarrow> owesFamilyReverence p"
    "\<forall> p. owesFamilyReverence p \<longrightarrow> standingDebt p"
  shows "standingDebt relative"
  using assms by blast

lemma violation_of_a_religious_dedication_can_add_a_sacrilegious_aspect:
  fixes breachOfChastity violatesDedication sacrilegious :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "breachOfChastity act"
    "violatesDedication act"
    "\<forall> a. violatesDedication a \<longrightarrow> sacrilegious a"
  shows "\<exists> a. breachOfChastity a \<and> sacrilegious a"
  using assms by blast

lemma the_additional_natural_order_predicate_narrows_a_theological_classification:
  fixes contraryToRationalOrder violatesGenerativeOrder classifiedInSubclass :: "'a \<Rightarrow> bool"
    and ordinaryCase :: "'a"
  assumes "contraryToRationalOrder ordinaryCase"
    "\<not> violatesGenerativeOrder ordinaryCase"
    "\<forall> a. classifiedInSubclass a \<longrightarrow> violatesGenerativeOrder a"
  shows "\<exists> a. contraryToRationalOrder a \<and> \<not> classifiedInSubclass a"
  using assms by blast

lemma the_authors_ranking_depends_on_a_priority_assigned_to_principles:
  fixes violatesPrinciple underminesDependentOrder :: "'a \<Rightarrow> bool"
    and higherOnPrincipleCriterion :: "'a \<Rightarrow> bool"
    and caseInQuestion :: "'a"
  assumes "violatesPrinciple caseInQuestion"
    "\<forall> a. violatesPrinciple a \<longrightarrow> underminesDependentOrder a"
    "\<forall> a. underminesDependentOrder a \<longrightarrow> higherOnPrincipleCriterion a"
  shows "higherOnPrincipleCriterion caseInQuestion"
  using assms by blast

end
