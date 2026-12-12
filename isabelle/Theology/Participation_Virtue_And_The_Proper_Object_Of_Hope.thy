theory Participation_Virtue_And_The_Proper_Object_Of_Hope
  imports Fullness_Of_Grace
begin

lemma the_objection_from_natural_divinity_transfers_the_denial_of_participation_from_the_word_to_his_soul:
  fixes divineByNature soulParticipates soulHasGrace :: "bool"
  assumes "divineByNature"
    "soulHasGrace \<longrightarrow> soulParticipates"
    "divineByNature \<longrightarrow> \<not> soulParticipates"
  shows "\<not> soulHasGrace"
  using assms by blast

lemma the_inheritance_as_son_and_power_as_word_exhaust_two_claimed_needs_for_grace_only_under_a_sufficiency_premise:
  fixes needsMore lacksPower lacksInheritance :: "bool"
  assumes "needsMore \<longrightarrow> lacksPower \<or> lacksInheritance"
    "\<not> lacksPower"
    "\<not> lacksInheritance"
  shows "\<not> needsMore"
  using assms by blast

lemma locating_all_habits_in_the_principal_agent_would_exclude_a_habit_in_every_instrument:
  fixes humanity :: "'k"
    and instrument principal bearsHabit :: "'k \<Rightarrow> bool"
  assumes "instrument humanity"
    "\<forall> x. instrument x \<longrightarrow> \<not> principal x"
    "\<forall> x. bearsHabit x \<longrightarrow> principal x"
  shows "\<not> bearsHabit humanity"
  using assms by blast

lemma isaiahs_resting_spirit_implies_habitual_grace_on_the_assumed_rule_for_presence_in_a_human_subject:
  fixes christ :: "'p"
    and human restsOn hasHabit :: "'p \<Rightarrow> bool"
  assumes "human christ"
    "restsOn christ"
    "\<forall> p. human p \<longrightarrow> restsOn p \<longrightarrow> hasHabit p"
  shows "\<exists> p. human p \<and> restsOn p \<and> hasHabit p"
  using assms by blast

lemma natural_divinity_of_the_person_and_participation_of_the_soul_can_be_jointly_true:
  fixes word soul :: "'x"
    and divineByNature attainsDivine participates :: "'x \<Rightarrow> bool"
  assumes "divineByNature word"
    "\<not> divineByNature soul"
    "attainsDivine soul"
    "\<forall> x. attainsDivine x \<longrightarrow> divineByNature x \<or> participates x"
  shows "divineByNature word \<and> participates soul \<and> word \<noteq> soul"
  using assms by blast

lemma a_rational_instrument_can_receive_motion_and_act_through_its_own_elevated_power:
  fixes humanity :: "'k"
    and moved rational actsOfItsOwn perfectAction needsHabit :: "'k \<Rightarrow> bool"
  assumes "moved humanity"
    "rational humanity"
    "\<forall> x. rational x \<longrightarrow> moved x \<longrightarrow> actsOfItsOwn x"
    "perfectAction humanity"
    "\<forall> x. actsOfItsOwn x \<longrightarrow> perfectAction x \<longrightarrow> needsHabit x"
  shows "moved humanity \<and> actsOfItsOwn humanity \<and> needsHabit humanity"
  using assms by blast

lemma graces_sufficiency_for_every_right_act_excludes_virtue_only_if_sufficiency_excludes_subordinate_causes:
  fixes right fromGrace viaVirtue :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. right a \<longrightarrow> fromGrace a"
    "\<forall> a. fromGrace a \<longrightarrow> \<not> viaVirtue a"
  shows "\<not> (\<exists> a. right a \<and> viaVirtue a)"
  using assms by blast

lemma an_exclusive_division_between_heroic_habit_and_virtue_would_remove_virtue_where_heroic_habit_is_present:
  fixes habit :: "'h"
    and heroic virtue :: "'h \<Rightarrow> bool"
  assumes "heroic habit"
    "\<forall> h. heroic h \<longrightarrow> \<not> virtue h"
  shows "\<not> (heroic habit \<and> virtue habit)"
  using assms by blast

lemma a_heroic_mode_of_virtue_can_exceed_the_usual_mode_while_preserving_the_generic_definition:
  fixes heroicHabit :: "'h"
    and directsToGood excellent ordinary virtue :: "'h \<Rightarrow> bool"
  assumes "excellent heroicHabit"
    "\<forall> h. excellent h \<longrightarrow> directsToGood h"
    "\<forall> h. directsToGood h \<longrightarrow> virtue h"
    "\<not> ordinary heroicHabit"
  shows "virtue heroicHabit \<and> \<not> (\<forall> h. virtue h \<longrightarrow> ordinary h)"
  using assms by blast

lemma an_incompatible_member_would_exclude_the_connected_virtues_on_the_objections_account_of_their_matter:
  fixes temperance :: "'v"
    and possesses :: "'v \<Rightarrow> bool"
    and disorder connectedSet :: "bool"
  assumes "connectedSet \<longrightarrow> (\<forall> v. possesses v)"
    "possesses temperance \<longrightarrow> disorder"
    "\<not> disorder"
  shows "\<not> connectedSet"
  using assms by blast

lemma absence_of_disordered_desire_excludes_continence_in_aristotles_narrow_sense_without_excluding_temperance:
  fixes christ :: "'p"
    and ordered disordered abstains temperate continent :: "'p \<Rightarrow> bool"
  assumes "ordered christ \<and> \<not> disordered christ"
    "abstains christ"
    "\<forall> p. ordered p \<longrightarrow> abstains p \<longrightarrow> temperate p"
    "\<forall> p. continent p \<longrightarrow> disordered p"
  shows "temperate christ \<and> \<not> continent christ"
  using assms by blast

lemma the_gloss_on_psalm_one_supplies_completeness_and_the_definition_brings_virtues_under_its_scope:
  fixes goodOfMind virtue possesses :: "'q \<Rightarrow> bool"
  assumes "\<forall> q. goodOfMind q \<longrightarrow> possesses q"
    "\<forall> q. virtue q \<longrightarrow> goodOfMind q"
  shows "\<forall> q. virtue q \<longrightarrow> possesses q"
  using assms by blast

lemma ranking_faith_above_temperance_implies_its_presence_only_under_an_upward_closure_rule:
  fixes temperance faith :: "'v"
    and higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and possesses :: "'v \<Rightarrow> bool"
  assumes "possesses temperance"
    "higher faith temperance"
    "\<forall> v w. higher v w \<longrightarrow> possesses w \<longrightarrow> possesses v"
  shows "possesses faith"
  using assms by blast

lemma the_example_of_doing_and_teaching_requires_equating_teaching_faith_with_having_the_same_habit:
  fixes faith :: "'v"
    and authors teaches exemplifies holds :: "'v \<Rightarrow> bool"
  assumes "authors faith"
    "\<forall> v. authors v \<longrightarrow> teaches v"
    "\<forall> v. teaches v \<longrightarrow> exemplifies v"
    "\<forall> v. exemplifies v \<longrightarrow> holds v"
  shows "holds faith"
  using assms by blast

lemma using_faith_univocally_in_the_gloss_on_romans_would_remove_the_objection_from_imperfection:
  fixes blessed :: "'p"
    and calledFaith strictFaith deficient :: "'p \<Rightarrow> bool"
  assumes "calledFaith blessed"
    "\<forall> p. calledFaith p \<longrightarrow> strictFaith p"
    "\<not> deficient blessed"
  shows "strictFaith blessed \<and> \<not> (\<forall> p. strictFaith p \<longrightarrow> deficient p)"
  using assms by blast

lemma peters_confession_excludes_faith_in_the_respect_in_which_hebrews_requires_an_unseen_object:
  fixes known manifest believed :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. known x"
    "\<forall> x. known x \<longrightarrow> manifest x"
    "\<forall> x. believed x \<longrightarrow> \<not> manifest x"
  shows "\<not> (\<exists> x. believed x)"
  using assms by blast

lemma a_nobler_object_and_an_imperfect_mode_of_attaining_it_are_independent_criteria_for_possessing_a_habit:
  fixes faith moral :: "'v"
    and nobler :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and possessed requiresNonvision :: "'v \<Rightarrow> bool"
    and vision :: "bool"
  assumes "nobler faith moral"
    "possessed moral"
    "requiresNonvision faith"
    "\<forall> v. requiresNonvision v \<longrightarrow> vision \<longrightarrow> \<not> possessed v"
    "vision"
  shows "nobler faith moral \<and> possessed moral \<and> \<not> possessed faith"
  using assms by blast

lemma the_psalm_attributed_to_christ_requires_a_specific_reading_of_hoping_in_god_to_establish_the_virtue:
  fixes saying :: "'a"
    and expectsFromGod properAct :: "'a \<Rightarrow> bool"
    and hasHope :: "bool"
  assumes "expectsFromGod saying"
    "\<forall> a. expectsFromGod a \<longrightarrow> properAct a"
    "(\<exists> a. properAct a) \<longrightarrow> hasHope"
  shows "hasHope"
  using assms by blast

lemma expecting_glory_of_the_body_establishes_theological_hope_only_if_every_good_related_to_beatitude_is_its_principal_object:
  fixes bodyGlory :: "'o"
    and expected related specifies :: "'o \<Rightarrow> bool"
  assumes "expected bodyGlory"
    "related bodyGlory"
    "\<forall> x. expected x \<longrightarrow> related x \<longrightarrow> specifies x"
  shows "\<exists> x. expected x \<and> specifies x"
  using assms by blast

lemma ephesians_four_supplies_a_future_good_of_christs_body_from_which_the_objection_infers_an_expectation:
  fixes buildingUp :: "'o"
    and future pertains expected :: "'o \<Rightarrow> bool"
  assumes "future buildingUp \<and> pertains buildingUp"
    "\<forall> x. future x \<longrightarrow> pertains x \<longrightarrow> expected x"
  shows "\<exists> x. future x \<and> expected x"
  using assms by blast

lemma the_principal_good_seen_and_enjoyed_cannot_at_the_same_time_be_the_good_sought_through_theological_hope:
  fixes christ :: "'p"
    and god :: "'o"
    and hopes possesses enjoys :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "enjoys christ god"
    "\<forall> p x. enjoys p x \<longrightarrow> possesses p x"
    "\<forall> p x. hopes p x \<longrightarrow> \<not> possesses p x"
  shows "\<not> hopes christ god"
  by (rule attainment_of_the_hoped_for_end_terminates_hope[OF assms(1-3)])

lemma conversion_can_extend_christs_perfection_to_a_member_without_supplying_a_good_that_christ_lacks:
  fixes christ member :: "'p"
    and good :: "'g"
    and has expectedAsOwn :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and shares :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "has christ good"
    "shares christ member good"
    "\<forall> p q g. shares p q g \<longrightarrow> has q g"
    "\<forall> p g. expectedAsOwn p g \<longrightarrow> \<not> has p g"
  shows "has member good \<and> \<not> expectedAsOwn christ good"
  using assms by blast

end
