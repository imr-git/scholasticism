theory Aquinas_TheFacultyOfChoosingItsActsAndItsAcquiredDispositions
  imports Aquinas_TheSheepsJudgmentDeliberationAndTheLimitsOfControl
begin

lemma what_ceases_at_the_end_of_an_act_of_judgment_cannot_be_the_enduring_power_for_such_judgments:
  fixes judging asleep :: "'moment"
    and power act :: "'moment \<Rightarrow> bool"
  assumes "\<forall> t. power t"
    "act judging"
    "\<not> act asleep"
  shows "(power asleep \<and> \<not> act asleep) \<and> judging \<noteq> asleep \<and> \<not> (\<forall> t. power t \<longleftrightarrow> act t)"
  using assms by blast

lemma attributing_facility_to_an_acquired_disposition_still_requires_another_premise_to_identify_facility_with_the_underlying_power:
  fixes practiced novice :: "'person"
    and capable atEase trained :: "'person \<Rightarrow> bool"
  assumes "capable practiced \<and> capable novice"
    "trained practiced \<and> \<not> trained novice"
    "\<forall> p. atEase p \<longleftrightarrow> trained p"
  shows "(atEase practiced \<and> \<not> atEase novice) \<and> \<not> (\<forall> p. capable p \<longrightarrow> atEase p)"
  using assms by blast

lemma bernards_argument_from_consent_to_liberty_excludes_coerced_consent_without_classifying_it_as_an_acquired_habit:
  fixes forced :: "'act"
    and consents voluntary extorted :: "'act \<Rightarrow> bool"
  assumes "extorted forced"
    "\<forall> x. consents x \<longrightarrow> voluntary x"
    "\<forall> x. extorted x \<longrightarrow> \<not> voluntary x"
  shows "\<not> consents forced \<and> (\<forall> x. consents x \<longrightarrow> \<not> extorted x) \<and> \<not> (\<forall> x. extorted x \<longrightarrow> consents x)"
  using assms by blast

lemma bondage_after_a_voluntary_wrong_rules_out_independent_repair_without_excluding_the_power_which_was_misused:
  fixes captive :: "'person"
    and delivered bound ableForGood hasWill :: "'person \<Rightarrow> bool"
  assumes "\<not> delivered captive"
    "\<forall> p. \<not> delivered p \<longrightarrow> bound p"
    "\<forall> p. bound p \<longrightarrow> \<not> ableForGood p"
    "hasWill captive"
  shows "(hasWill captive \<and> \<not> ableForGood captive) \<and> \<not> (\<forall> p. hasWill p \<longrightarrow> ableForGood p)"
  proof -
  note h = the_power_for_righteous_action_cannot_be_claimed_as_independent_of_the_redeemers_release[where captive=captive and delivered=delivered and bound=bound and ableForGood=ableForGood, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

lemma the_subject_that_receives_grace_and_chooses_well_with_its_aid_must_be_capable_before_the_good_exercise:
  fixes freedom :: "'principle"
    and grace :: "'gift"
    and habit :: "'gift \<Rightarrow> bool"
    and receives :: "'principle \<Rightarrow> 'gift \<Rightarrow> bool"
    and faculty :: "'principle \<Rightarrow> bool"
    and choosesWell :: "'principle \<Rightarrow> bool"
  assumes "habit grace"
    "receives freedom grace"
    "\<forall> x g. habit g \<longrightarrow> receives x g \<longrightarrow> faculty x"
    "\<forall> x. receives x grace \<longrightarrow> choosesWell x"
  shows "(faculty freedom \<and> choosesWell freedom) \<and> (\<exists> g. habit g \<and> receives freedom g)"
  using assms by blast

lemma knowledge_and_the_capacity_to_understand_are_both_principles_of_an_act_without_being_identical:
  fixes learning trained :: "'moment"
    and intellect science demonstrates :: "'moment \<Rightarrow> bool"
  assumes "\<forall> t. intellect t"
    "\<not> science learning"
    "demonstrates trained"
    "\<forall> t. demonstrates t \<longrightarrow> science t"
  shows "(intellect trained \<and> science trained) \<and> (intellect learning \<and> \<not> science learning) \<and> learning \<noteq> trained"
  using assms by blast

lemma neither_a_natural_settled_assent_nor_a_quality_gained_only_by_practice_can_be_necessary_for_every_free_choice:
  fixes deliberating untutored :: "'case"
    and free naturalHabit acquired :: "'case \<Rightarrow> bool"
    and alternative :: "'case \<Rightarrow> bool"
  assumes "free deliberating \<and> alternative deliberating"
    "\<forall> x. naturalHabit x \<longrightarrow> \<not> alternative x"
    "free untutored \<and> \<not> acquired untutored"
  shows "\<not> (\<forall> x. free x \<longrightarrow> naturalHabit x) \<and> \<not> (\<forall> x. free x \<longrightarrow> acquired x)"
  using assms by blast

lemma the_same_capacity_can_be_exercised_temperately_or_intemperately_while_the_habits_qualify_those_exercises_differently:
  fixes choice :: "'principle"
    and temperate intemperate :: "'act"
    and faculty habit fixesQuality openQuality :: "'principle \<Rightarrow> bool"
    and exercises :: "'principle \<Rightarrow> 'act \<Rightarrow> bool"
    and good :: "'act \<Rightarrow> bool"
  assumes "faculty choice \<or> habit choice"
    "\<forall> h. habit h \<longrightarrow> fixesQuality h"
    "exercises choice temperate \<and> exercises choice intemperate"
    "good temperate \<and> \<not> good intemperate"
    "\<forall> p x y. exercises p x \<longrightarrow> exercises p y \<longrightarrow> good x \<longrightarrow> \<not> good y \<longrightarrow> openQuality p"
    "\<forall> p. openQuality p \<longrightarrow> \<not> fixesQuality p"
  shows "faculty choice \<and> \<not> habit choice \<and> temperate \<noteq> intemperate"
  proof -
  have o: "openQuality choice" using assms by blast
  note f = free_choice_is_a_power_and_can_be_exercised_badly[where freedom=choice and faculty=faculty and habit=habit and fixesQuality=fixesQuality and openQuality=openQuality, OF assms(1,2) o assms(6)]
  show ?thesis using f o assms by blast
qed

lemma a_power_named_from_a_judgment_can_still_be_present_between_two_exercises:
  fixes waking resting :: "'moment"
    and possesses judges :: "'moment \<Rightarrow> bool"
  assumes "\<forall> t. possesses t"
    "judges waking"
    "\<not> judges resting"
  shows "(\<exists> t. possesses t \<and> judges t) \<and> (\<exists> t. possesses t \<and> \<not> judges t) \<and> \<not> (\<forall> t. possesses t \<longrightarrow> judges t)"
  using assms by blast

lemma a_power_and_an_acquired_habit_can_each_relate_the_subject_to_an_act_under_distinct_conditions:
  fixes learner :: "'person"
    and power habit canAct determinedAptitude :: "'person \<Rightarrow> bool"
  assumes "power learner"
    "\<not> determinedAptitude learner"
    "\<forall> p. power p \<longrightarrow> canAct p"
    "\<forall> p. habit p \<longrightarrow> determinedAptitude p"
  shows "(canAct learner \<and> \<not> habit learner) \<and> \<not> (\<forall> p. power p \<longrightarrow> habit p)"
  using assms by blast

lemma loss_of_freedom_from_fault_and_misery_is_compatible_with_retention_of_the_natural_power_without_coercion:
  fixes fallen healed :: "'state"
    and faculty :: "'state \<Rightarrow> 'faculty"
    and effective uncoerced freeOfMisery :: "'state \<Rightarrow> bool"
  assumes "faculty fallen = faculty healed"
    "\<not> effective fallen"
    "effective healed"
    "uncoerced fallen"
    "\<not> freeOfMisery fallen"
  shows "(uncoerced fallen \<and> \<not> effective fallen \<and> \<not> freeOfMisery fallen) \<and> fallen \<noteq> healed \<and> \<not> (\<forall> x y. faculty x = faculty y \<longrightarrow> (effective x \<longleftrightarrow> effective y))"
  proof -
  note h = restoration_can_change_the_wills_power_for_good_while_preserving_the_same_faculty[where bound=fallen and healed=healed and faculty=faculty and effectiveForGood=effective, OF assms(1-3)]
  show ?thesis using assms h by blast
qed

end
