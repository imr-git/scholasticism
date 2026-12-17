theory The_Measure_Of_Anger_The_Penalty_And_The_Virtuous_Act_Disputed
  imports Knowledge_Habit_And_The_Different_Measures_Of_A_Continuing_Passion_Disputed
begin

lemma a_shared_outcome_of_restrained_response_does_not_identify_the_habits_producing_it:
  fixes immediate :: "'v \<Rightarrow> 'o"
    and contributes :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and meek clem :: "'v"
    and restrained :: "'e"
  assumes "immediate meek \<noteq> immediate clem"
    "contributes meek restrained \<and> contributes clem restrained"
  shows "\<exists> e. contributes meek e \<and> contributes clem e \<and> meek \<noteq> clem"
  by (rule meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes[where proximateObject=immediate and contributesTo=contributes and meekness=meek and clemency=clem and outcome=restrained, OF assms])

lemma a_passion_that_impedes_a_virtues_act_can_differ_from_its_immediate_object:
  fixes impedes :: "'o \<Rightarrow> bool"
    and hatred penalty directObject :: "'o"
  assumes "impedes hatred"
    "directObject = penalty"
    "hatred \<noteq> penalty"
  shows "\<exists> x. impedes x \<and> x \<noteq> directObject"
  using assms by metis

lemma the_inference_from_a_common_opposite_requires_uniqueness_as_well_as_proper_opposition:
  fixes properlyOpposed :: "'v \<Rightarrow> 'f \<Rightarrow> bool"
    and meek clem :: "'v"
    and cruelty :: "'f"
  assumes "properlyOpposed meek cruelty"
    "properlyOpposed clem cruelty"
    "\<forall> v w f. properlyOpposed v f \<longrightarrow> properlyOpposed w f \<longrightarrow> v = w"
  shows "meek = clem"
  using assms by blast

lemma a_peer_can_practice_meekness_where_the_superior_relation_required_by_senecas_definition_is_absent:
  fixes meekToward clementToward superior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "\<not> superior one other"
    "meekToward one other"
    "\<forall> p q. clementToward p q \<longrightarrow> superior p q"
  shows "\<exists> p q. meekToward p q \<and> \<not> clementToward p q"
  using assms by blast

lemma distinct_immediate_objects_separate_moderation_of_a_desire_and_moderation_of_a_penalty:
  fixes immediate :: "'v \<Rightarrow> 'o"
    and meek clem :: "'v"
    and appetite penalty :: "'o"
  assumes "immediate meek = appetite"
    "immediate clem = penalty"
    "appetite \<noteq> penalty"
  shows "meek \<noteq> clem"
  using assms by metis

lemma loving_the_other_person_makes_another_end_necessary_to_willing_their_penalty:
  fixes willsPenalty forItself forAnotherEnd loves :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "loves choice"
    "willsPenalty choice"
    "\<forall> a. loves a \<longrightarrow> \<not> forItself a"
    "\<forall> a. willsPenalty a \<longrightarrow> forItself a \<or> forAnotherEnd a"
  shows "forAnotherEnd choice"
  using assms by blast

lemma a_ground_for_penalty_does_not_exclude_cruelty_when_the_measure_is_exceeded:
  fixes hasGround exceeds cruel :: "'a \<Rightarrow> bool"
    and ruling :: "'a"
  assumes "hasGround ruling"
    "exceeds ruling"
    "\<forall> a. hasGround a \<longrightarrow> exceeds a \<longrightarrow> cruel a"
  shows "\<not> (\<forall> a. hasGround a \<longrightarrow> \<not> cruel a)"
  using assms by blast

lemma calling_two_virtues_contrary_merely_because_one_lowers_a_penalty_overlooks_the_circumstances:
  fixes demandsFirmness demandsLenity :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. demandsFirmness c \<longrightarrow> \<not> demandsLenity c"
  shows "\<not> (\<exists> c. demandsFirmness c \<and> demandsLenity c)"
  using assms by blast

lemma a_decrease_from_excess_may_land_exactly_on_the_rational_mean: "(3::nat) < 5 \<and> \<not> (3::nat) < 3" by simp

lemma the_appearance_of_meekness_among_the_beatitudes_does_not_exclude_a_habit_called_meekness:
  fixes nameHabit :: "'h \<Rightarrow> 'n"
    and nameAct :: "'a \<Rightarrow> 'n"
    and produces :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and gentleHabit :: "'h"
    and gentleAct :: "'a"
    and meekness :: "'n"
  assumes "nameHabit gentleHabit = meekness"
    "nameAct gentleAct = meekness"
    "produces gentleHabit gentleAct"
  shows "\<exists> h a. produces h a \<and> nameHabit h = nameAct a"
  using assms by metis

lemma senecas_good_persons_are_examples_while_the_aristotelian_criterion_applies_to_the_habit_that_makes_them_and_their_works_good:
  fixes exercises :: "'p \<Rightarrow> 'h \<Rightarrow> bool"
    and goodPerson :: "'p \<Rightarrow> bool"
    and perfectsAgent perfectsAct virtue :: "'h \<Rightarrow> bool"
    and leniency :: "'h"
    and witness :: "'p"
  assumes "goodPerson witness \<and> exercises witness leniency"
    "perfectsAgent leniency \<and> perfectsAct leniency"
    "\<forall> h. perfectsAgent h \<longrightarrow> perfectsAct h \<longrightarrow> virtue h"
  shows "(\<exists> p. goodPerson p \<and> exercises p leniency) \<and> virtue leniency"
  using assms by blast

lemma right_reason_can_require_firmness_in_one_case_and_a_lesser_penalty_in_another:
  fixes fullDue applyFull mitigate :: "'c \<Rightarrow> bool"
    and ordinary exceptionCase :: "'c"
  assumes "fullDue ordinary"
    "\<not> fullDue exceptionCase"
    "\<forall> c. fullDue c \<longrightarrow> applyFull c"
    "\<forall> c. \<not> fullDue c \<longrightarrow> mitigate c"
  shows "applyFull ordinary \<and> mitigate exceptionCase \<and> ordinary \<noteq> exceptionCase"
  using assms by metis

lemma a_penalty_below_the_general_schedule_can_equal_the_measure_due_in_this_case:
  fixes actual general due :: "nat"
  assumes "actual < general"
    "actual = due"
  shows "actual < general \<and> \<not> actual < due \<and> \<not> due < actual"
proof
  show "actual < general" by (rule assms(1))
  show "\<not> actual < due \<and> \<not> due < actual" by (rule agreement_with_measure[THEN iffD1, OF assms(2)])
qed

lemma the_delight_of_an_act_of_meekness_fits_the_earlier_account_of_spiritual_fruit:
  fixes fromSpirit fitting delights finalAct fruit :: "'a \<Rightarrow> bool"
    and gentleAct :: "'a"
  assumes "fromSpirit gentleAct \<and> fitting gentleAct \<and> finalAct gentleAct"
    "\<forall> a. fitting a \<longrightarrow> delights a"
    "\<forall> a. fromSpirit a \<longrightarrow> finalAct a \<longrightarrow> delights a \<longrightarrow> fruit a"
  shows "fruit gentleAct"
  by (rule a_spiritual_fruit_is_an_operation_of_its_principle[where producedBySpirit=fromSpirit and fitting=fitting and delightful=delights and finalAct=finalAct and fruit=fruit and a=gentleAct, OF assms])

end
