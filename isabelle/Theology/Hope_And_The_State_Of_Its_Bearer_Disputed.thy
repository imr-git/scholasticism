theory Hope_And_The_State_Of_Its_Bearer_Disputed
  imports Priority_And_Measure_Of_Hope_Disputed Hope_In_Its_Subjects
begin

lemma assigning_every_arduous_object_to_the_irascible_appetite_would_confine_hope_to_that_power:
  fixes arduous properToIrascible objectOfHope :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. objectOfHope g \<longrightarrow> arduous g"
    "\<forall> g. arduous g \<longrightarrow> properToIrascible g"
  shows "\<forall> g. objectOfHope g \<longrightarrow> properToIrascible g"
  using assms by blast

lemma the_sufficiency_objection_would_exclude_a_second_virtue_only_if_charity_perfected_every_act_in_the_same_respect:
  fixes actOfWill perfectedByCharity requiresFurtherHabit :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. actOfWill a \<longrightarrow> perfectedByCharity a"
    "\<forall> a. perfectedByCharity a \<longrightarrow> \<not> requiresFurtherHabit a"
  shows "\<forall> a. actOfWill a \<longrightarrow> \<not> requiresFurtherHabit a"
  using assms by blast

lemma a_universal_incompatibility_of_simultaneous_acts_would_exclude_a_common_power_for_hope_and_love:
  fixes powerOf :: "'a \<Rightarrow> 'p"
    and simultaneous :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and hope charity :: "'a"
  assumes "simultaneous hope charity"
    "hope \<noteq> charity"
    "\<forall> x y. simultaneous x y \<longrightarrow> x \<noteq> y \<longrightarrow> powerOf x \<noteq> powerOf y"
  shows "powerOf hope \<noteq> powerOf charity"
  using assms by blast

lemma eliminating_the_two_cognitive_powers_from_augustines_threefold_division_leaves_the_will:
  fixes subjectOfHope memory intellect will :: "'p"
  assumes "subjectOfHope = memory \<or> subjectOfHope = intellect \<or> subjectOfHope = will"
    "subjectOfHope \<noteq> memory"
    "subjectOfHope \<noteq> intellect"
  shows "subjectOfHope = will"
  using assms by blast

lemma the_sensible_range_of_the_irascible_appetite_excludes_the_divine_good:
  fixes reaches :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and sensible :: "'g \<Rightarrow> bool"
    and senseAppetite :: "'p"
    and divineGood :: "'g"
  assumes "\<forall> g. reaches senseAppetite g \<longrightarrow> sensible g"
    "\<not> sensible divineGood"
  shows "\<not> reaches senseAppetite divineGood"
  using assms by (rule divine_good_exceeds_the_scope_of_sense_appetite)

lemma one_power_can_be_perfected_in_two_different_acts:
  fixes powerOf :: "'a \<Rightarrow> 'p"
    and loving hoping :: "'a"
    and will :: "'p"
  assumes "powerOf loving = will"
    "powerOf hoping = will"
    "loving \<noteq> hoping"
  shows "\<not> (\<forall> x y. powerOf x = powerOf y \<longrightarrow> x = y)"
  using assms by metis

lemma ordered_simultaneous_acts_provide_an_exception_to_the_unqualified_exclusion:
  fixes powerOf :: "'a \<Rightarrow> 'p"
    and orderedTogether :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "orderedTogether first second"
    "powerOf first = powerOf second"
    "first \<noteq> second"
  shows "\<not> (\<forall> x y. orderedTogether x y \<longrightarrow> powerOf x = powerOf y \<longrightarrow> x = y)"
  using assms by blast

lemma the_christological_reading_of_the_psalm_supplies_a_blessed_subject_of_some_expectation:
  fixes enjoysBeatitude hasSomeExpectation :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "enjoysBeatitude christ"
    "hasSomeExpectation christ"
  shows "\<not> (\<forall> p. enjoysBeatitude p \<longrightarrow> \<not> hasSomeExpectation p)"
  using assms by blast

lemma the_continuation_objection_depends_on_its_being_a_new_future_good:
  fixes account :: "'g hope_prospect"
  assumes "prospect_good account continuation" "prospect_future account continuation"
    "prospect_arduous account continuation" "prospect_possible account continuation"
  shows "hope_object account continuation"
  using assms unfolding hope_object_def by blast

lemma the_intercession_objection_infers_expectation_for_others_from_the_prayer_of_the_blessed:
  fixes blessed :: "'p \<Rightarrow> bool"
    and intercedesFor expectsGoodFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and saint beneficiary :: "'p"
  assumes "blessed saint"
    "intercedesFor saint beneficiary"
    "\<forall> p q. intercedesFor p q \<longrightarrow> expectsGoodFor p q"
  shows "\<exists> p. blessed p \<and> expectsGoodFor p beneficiary"
  using assms by blast

lemma the_pending_glory_of_the_body_provides_a_distinct_future_good_in_the_objection:
  fixes possesses awaits :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and saint :: "'p"
    and vision bodilyGlory :: "'g"
  assumes "possesses saint vision"
    "awaits saint bodilyGlory"
    "vision \<noteq> bodilyGlory"
  shows "\<exists> g h. possesses saint g \<and> awaits saint h \<and> g \<noteq> h"
  using assms by blast

lemma the_present_vision_in_romans_rules_out_hope_for_that_very_good:
  fixes account :: "'g hope_prospect"
  assumes "enjoyed vision" "\<And>g. enjoyed g \<Longrightarrow> \<not> prospect_future account g"
  shows "\<not> hope_object account vision"
  by (rule present_possession_excludes_hope_under_the_same_description[where possessed=enjoyed and p=account and g=vision, OF assms])

lemma the_two_respects_in_christ_allow_present_fruition_and_an_expected_bodily_good:
  fixes possessed expected :: "'g \<Rightarrow> bool"
    and vision impassibility :: "'g"
  assumes "possessed vision"
    "expected impassibility"
    "\<forall> g. expected g \<longrightarrow> \<not> possessed g"
  shows "vision \<noteq> impassibility"
  using assms by metis

lemma participation_in_eternity_removes_the_futurity_needed_for_hope_of_continuation:
  fixes account :: "'g hope_prospect"
  assumes "eternallyEnjoyed continuation"
    "\<And>g. eternallyEnjoyed g \<Longrightarrow> \<not> prospect_future account g"
  shows "\<not> hope_object account continuation"
  by (rule present_possession_excludes_hope_under_the_same_description[where possessed=eternallyEnjoyed and p=account and g=continuation, OF assms])

lemma charitable_expectation_for_others_can_persist_after_personal_fruition:
  fixes hasPersonalHope enjoysBeatitude :: "'p \<Rightarrow> bool"
    and lovinglyDesiresFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and saint friend :: "'p"
  assumes "enjoysBeatitude saint"
    "\<forall> p. enjoysBeatitude p \<longrightarrow> \<not> hasPersonalHope p"
    "lovinglyDesiresFor saint friend"
  shows "\<not> (\<forall> p q. lovinglyDesiresFor p q \<longrightarrow> hasPersonalHope p)"
  using assms by blast

lemma a_bodily_good_can_be_arduous_relative_to_nature_and_easily_attainable_given_the_souls_glory:
  fixes arduous hasSufficientCause :: "'s \<Rightarrow> 'g \<Rightarrow> bool"
    and nature glory :: "'s"
    and bodilyGood :: "'g"
  assumes "arduous nature bodilyGood"
    "hasSufficientCause glory bodilyGood"
    "\<forall> s g. hasSufficientCause s g \<longrightarrow> \<not> arduous s g"
  shows "\<exists> g. arduous nature g \<and> \<not> arduous glory g"
  using assms by blast

lemma the_two_biblical_attributions_would_exhibit_a_damned_subject_of_hope_under_the_same_sense:
  fixes damned hasHopeInJob :: "'p \<Rightarrow> bool"
    and devil :: "'p"
  assumes "damned devil"
    "hasHopeInJob devil"
  shows "\<exists> p. damned p \<and> hasHopeInJob p"
  using assms by blast

lemma the_analogy_from_the_demons_faith_to_hope_requires_a_common_condition_for_both_unformed_habits:
  fixes hasUnformedFaith hasUnformedHope :: "'p \<Rightarrow> bool"
    and demon :: "'p"
  assumes "hasUnformedFaith demon"
    "\<forall> p. hasUnformedFaith p \<longrightarrow> hasUnformedHope p"
  shows "hasUnformedHope demon"
  using assms by blast

lemma unchanged_merit_preserves_hope_only_if_hope_is_determined_by_merit_alone:
  fixes merit :: "'s \<Rightarrow> 'm"
    and hoping :: "'s \<Rightarrow> bool"
    and earlier later :: "'s"
  assumes "merit earlier = merit later"
    "hoping earlier"
    "\<forall> x y. merit x = merit y \<longrightarrow> hoping x \<longrightarrow> hoping y"
  shows "hoping later"
  using assms by blast

lemma the_contrast_of_romans_and_isaiah_excludes_hope_given_the_absence_of_the_joy_it_would_bring:
  fixes hasHope joyOfHope inDescribedState :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hasHope p \<longrightarrow> joyOfHope p"
    "\<forall> p. inDescribedState p \<longrightarrow> \<not> joyOfHope p"
  shows "\<forall> p. inDescribedState p \<longrightarrow> \<not> hasHope p"
  using assms by blast

lemma expectation_of_victory_over_another_has_a_different_object_from_hope_for_beatitude:
  fixes objectOf :: "'a \<Rightarrow> 'g"
    and anticipatedVictory theologicalHope :: "'a"
    and victory beatitude :: "'g"
  assumes "objectOf anticipatedVictory = victory"
    "objectOf theologicalHope = beatitude"
    "victory \<noteq> beatitude"
  shows "anticipatedVictory \<noteq> theologicalHope"
  using assms by metis

lemma a_good_one_cannot_obtain_fails_the_possibility_condition_even_if_it_is_believed:
  fixes account :: "'g hope_prospect"
  assumes assent: "believed beatitude"
    and impossible: "\<not> prospect_possible account beatitude"
  shows "believed beatitude \<and> \<not> hope_object account beatitude"
proof
  show "believed beatitude" by (rule assent)
  show "\<not> hope_object account beatitude"
    by (rule an_apprehended_impossibility_excludes_the_act_of_hope[OF impossible])
qed

lemma a_change_of_state_can_change_hope_without_changing_the_record_of_merit:
  fixes merit :: "'s \<Rightarrow> 'm"
    and hopes :: "'s \<Rightarrow> bool"
    and earthly later :: "'s"
  assumes "merit earthly = merit later"
    "hopes earthly \<and> \<not> hopes later"
  shows "\<not> (\<forall> x y. merit x = merit y \<longrightarrow> (hopes x \<longleftrightarrow> hopes y))"
  using assms by blast

lemma an_exclusively_intellectual_account_of_certainty_would_rule_it_out_for_an_act_of_will:
  fixes inWill inIntellect certain :: "'a \<Rightarrow> bool"
    and hope :: "'a"
  assumes "inWill hope"
    "\<forall> a. inWill a \<longrightarrow> \<not> inIntellect a"
    "\<forall> a. certain a \<longrightarrow> inIntellect a"
  shows "\<not> certain hope"
  using assms by blast

lemma uncertainty_about_present_grace_would_defeat_hope_if_certainty_had_to_depend_on_knowing_ones_merits:
  fixes certainHope knowsOwnGrace :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "\<not> knowsOwnGrace pilgrim"
    "\<forall> p. certainHope p \<longrightarrow> knowsOwnGrace p"
  shows "\<not> certainHope pilgrim"
  using assms by blast

lemma failure_of_someone_who_hoped_refutes_a_guarantee_of_eventual_attainment_for_every_such_person:
  fixes hoped attained :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "hoped pilgrim"
    "\<not> attained pilgrim"
  shows "\<not> (\<forall> p. hoped p \<longrightarrow> attained p)"
  using assms by blast

lemma pauls_confidence_in_the_guardian_of_his_deposit_gives_a_ground_for_certain_expectation:
  fixes trustsGuardian certainOfPower expectsWithConfidence :: "'p \<Rightarrow> bool"
    and apostle :: "'p"
  assumes "trustsGuardian apostle"
    "certainOfPower apostle"
    "\<forall> p. trustsGuardian p \<longrightarrow> certainOfPower p \<longrightarrow> expectsWithConfidence p"
  shows "expectsWithConfidence apostle"
  using assms by blast

lemma the_reply_places_certainty_in_the_appetite_by_the_direction_it_receives:
  fixes guidedBy :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and certainGuide :: "'g \<Rightarrow> bool"
    and certainTendency :: "'a \<Rightarrow> bool"
    and hope :: "'a"
    and faith :: "'g"
  assumes "guidedBy hope faith"
    "certainGuide faith"
    "\<forall> a g. guidedBy a g \<longrightarrow> certainGuide g \<longrightarrow> certainTendency a"
  shows "certainTendency hope"
  using assms by (rule hope_can_participate_in_the_certainty_of_its_guide)

lemma confidence_in_the_power_and_mercy_of_god_is_distinct_from_certainty_about_ones_present_state:
  fixes knowsOwnGrace believesDivineAid hasGroundForHope :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "\<not> knowsOwnGrace pilgrim"
    "believesDivineAid pilgrim"
    "\<forall> p. believesDivineAid p \<longrightarrow> hasGroundForHope p"
  shows "\<not> (\<forall> p. hasGroundForHope p \<longrightarrow> knowsOwnGrace p)"
  using assms by blast

lemma an_obstruction_by_the_recipient_is_compatible_with_the_sufficiency_of_the_aid:
  fixes withdrawsFromAid attains aidSufficient :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "withdrawsFromAid pilgrim"
    "\<forall> p. withdrawsFromAid p \<longrightarrow> \<not> attains p"
    "aidSufficient pilgrim"
  shows "\<not> (\<forall> p. aidSufficient p \<longrightarrow> attains p)"
  using assms by blast

end
