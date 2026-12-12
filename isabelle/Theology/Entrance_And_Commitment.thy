theory Entrance_And_Commitment
  imports Religious_Communities_And_Ends
begin

lemma training_can_help_a_beginner_before_the_intended_perfection_is_attained:
  fixes beginning removesObstacleThroughTraining helpedByDiscipline :: "'p \<Rightarrow> bool"
    and novice :: "'p"
  assumes "beginning novice"
    "removesObstacleThroughTraining novice"
    "\<forall> p. removesObstacleThroughTraining p \<longrightarrow> helpedByDiscipline p"
  shows "\<exists> p. beginning p \<and> helpedByDiscipline p"
  using assms by blast

lemma vowing_entry_orders_the_promised_work_to_divine_service:
  fixes promisedToGod orderedToDivineService actOfReligion :: "'a \<Rightarrow> bool"
    and entry :: "'a"
  assumes "promisedToGod entry"
    "\<forall> a. promisedToGod a \<longrightarrow> orderedToDivineService a"
    "\<forall> a. orderedToDivineService a \<longrightarrow> actOfReligion a"
  shows "actOfReligion entry"
  using assms by (rule vowing_refers_a_promised_work_to_divine_service)

lemma a_qualified_promise_becomes_due_when_its_stated_condition_is_fulfilled:
  fixes effective :: "'c \<Rightarrow> 't \<Rightarrow> bool"
    and promised :: "'c \<Rightarrow> bool"
    and owedAt :: "'t \<Rightarrow> bool"
    and condition :: "'c"
    and timeOfEntry :: "'t"
  assumes "promised condition"
    "effective condition timeOfEntry"
    "\<forall> c t. promised c \<longrightarrow> effective c t \<longrightarrow> owedAt t"
  shows "owedAt timeOfEntry"
  using assms by blast

lemma a_promise_of_trial_entry_need_not_include_a_promise_to_remain:
  fixes intended boundByVow :: "'a \<Rightarrow> bool"
    and trial permanentStay :: "'a"
  assumes "intended trial"
    "\<not> intended permanentStay"
    "\<forall> a. boundByVow a \<longleftrightarrow> intended a"
  shows "boundByVow trial \<and> \<not> boundByVow permanentStay"
  using assms by blast

lemma receiving_upbringing_in_a_community_and_being_capable_of_solemn_profession_differ:
  fixes receivedForUpbringing eligibleToProfess solemnlyProfessed :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "receivedForUpbringing child"
    "\<not> eligibleToProfess child"
    "\<forall> p. solemnlyProfessed p \<longrightarrow> eligibleToProfess p"
  shows "\<exists> p. receivedForUpbringing p \<and> \<not> solemnlyProfessed p"
  using assms by blast

lemma a_dependent_childs_unprovided_need_can_preclude_immediate_entry:
  fixes hasUnprovidedDependents mayEnterNow :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "hasUnprovidedDependents candidate"
    "\<forall> p. mayEnterNow p \<longrightarrow> \<not> hasUnprovidedDependents p"
  shows "\<not> mayEnterNow candidate"
  using assms by blast

lemma the_possibility_of_leaving_a_revocable_cure_differs_from_a_perpetual_charge:
  fixes sacredOrder holdsCharge permanentlyBound :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "sacredOrder cleric"
    "holdsCharge cleric"
    "\<not> permanentlyBound cleric"
  shows "\<not> (\<forall> p. sacredOrder p \<longrightarrow> holdsCharge p \<longrightarrow> permanentlyBound p)"
  using assms by (rule sacred_order_and_a_revocable_charge_do_not_entail_a_perpetual_office)

lemma a_preference_for_novelty_is_insufficient_to_justify_transfer:
  fixes necessity substantialBenefit justifiedTransfer :: "'c \<Rightarrow> bool"
    and change :: "'c"
  assumes "\<not> necessity change"
    "\<not> substantialBenefit change"
    "\<forall> c. justifiedTransfer c \<longrightarrow> necessity c \<or> substantialBenefit c"
  shows "\<not> justifiedTransfer change"
  using assms by blast

lemma a_good_end_does_not_remove_the_wrong_of_coercion_or_deceit_in_recruitment:
  fixes encouragesEntry coerces honestInvitation :: "'a \<Rightarrow> bool"
    and pressure :: "'a"
  assumes "encouragesEntry pressure"
    "coerces pressure"
    "\<forall> a. honestInvitation a \<longrightarrow> \<not> coerces a"
  shows "\<not> (\<forall> a. encouragesEntry a \<longrightarrow> honestInvitation a)"
  using assms by blast

lemma certainty_about_an_end_can_leave_room_for_counsel_about_its_means:
  fixes settled openToCounsel :: "'d \<Rightarrow> bool"
    and endOfLife mannerOfEntry :: "'d"
  assumes "settled endOfLife"
    "openToCounsel mannerOfEntry"
    "\<forall> d. openToCounsel d \<longrightarrow> \<not> settled d"
  shows "settled endOfLife \<and> \<not> settled mannerOfEntry"
  using assms by blast

end
