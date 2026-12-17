theory Ends_And_Objects_Of_Hope_Disputed
  imports Precepts_And_Their_Reception_Disputed Hope_And_Its_Object
begin

lemma an_extreme_in_the_passion_of_hope_prevents_identifying_every_hopeful_movement_with_virtuous_use:
  fixes hopefulPassion badUse virtuousUse :: "'a \<Rightarrow> bool"
    and extreme :: "'a"
  assumes "hopefulPassion extreme"
    "badUse extreme"
    "\<forall> a. virtuousUse a \<longrightarrow> \<not> badUse a"
  shows "\<not> (\<forall> a. hopefulPassion a \<longrightarrow> virtuousUse a)"
  using assms by blast

lemma the_objection_from_merit_requires_reading_lombard_as_treating_the_habit_itself_as_earned:
  fixes earnedByMerit infusedVirtue :: "'h \<Rightarrow> bool"
    and hope :: "'h"
  assumes "earnedByMerit hope"
    "\<forall> h. infusedVirtue h \<longrightarrow> \<not> earnedByMerit h"
  shows "\<not> infusedVirtue hope"
  using assms by blast

lemma a_uniform_sense_of_perfection_would_make_nonpossession_of_the_end_a_disqualification:
  fixes possesses hopesFor :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and perfectedInHoping :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and endGood :: "'g"
  assumes "hopesFor person endGood"
    "\<forall> p g. hopesFor p g \<longrightarrow> \<not> possesses p g"
    "\<forall> p. perfectedInHoping p \<longrightarrow> possesses p endGood"
  shows "\<not> perfectedInHoping person"
  using assms by blast

lemma gregorys_reading_of_jobs_daughters_places_hope_among_virtues:
  fixes denotes :: "'s \<Rightarrow> 'v"
    and signOfVirtue :: "'s \<Rightarrow> bool"
    and virtue :: "'v \<Rightarrow> bool"
    and daughter :: "'s"
    and hope :: "'v"
  assumes "denotes daughter = hope"
    "signOfVirtue daughter"
    "\<forall> s. signOfVirtue s \<longrightarrow> virtue (denotes s)"
  shows "virtue hope"
  using assms by metis

lemma a_hope_that_reaches_its_due_rule_is_excluded_from_the_counterexamples_of_misuse:
  fixes reachesRule goodUse misuse :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. reachesRule a \<longrightarrow> goodUse a"
    "\<forall> a. misuse a \<longrightarrow> \<not> goodUse a"
  shows "\<forall> a. reachesRule a \<longrightarrow> \<not> misuse a"
  using assms by blast

lemma an_order_of_merit_for_the_expected_good_does_not_transfer_to_the_habit_of_expectation:
  fixes givenByGraceAlone relatedToMerit :: "'x \<Rightarrow> bool"
    and habit reward :: "'x"
  assumes "givenByGraceAlone habit"
    "\<forall> x. givenByGraceAlone x \<longrightarrow> \<not> relatedToMerit x"
    "relatedToMerit reward"
  shows "habit \<noteq> reward"
  using assms by metis

lemma hope_can_conform_to_its_rule_before_the_person_possesses_the_end:
  fixes reliesOnDivineHelp orderedInHope :: "'p \<Rightarrow> bool"
    and possesses :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and endGood :: "'g"
  assumes "reliesOnDivineHelp person"
    "\<forall> p. reliesOnDivineHelp p \<longrightarrow> orderedInHope p"
    "\<not> possesses person endGood"
  shows "\<exists> p. orderedInHope p \<and> \<not> possesses p endGood"
  using assms by blast

lemma the_objection_from_first_corinthians_depends_on_taking_every_apprehension_to_require_full_comprehension:
  fixes hoped understoodFully :: "'g \<Rightarrow> bool"
    and beatitude :: "'g"
  assumes "\<not> understoodFully beatitude"
    "\<forall> g. hoped g \<longrightarrow> understoodFully g"
  shows "\<not> hoped beatitude"
  using assms by blast

lemma the_lords_prayer_gives_an_example_of_a_requested_good_other_than_final_beatitude:
  fixes requested hoped :: "'g \<Rightarrow> bool"
    and bread beatitude :: "'g"
  assumes "requested bread"
    "\<forall> g. requested g \<longrightarrow> hoped g"
    "bread \<noteq> beatitude"
  shows "\<not> (\<forall> g. hoped g \<longrightarrow> g = beatitude)"
  using assms by blast

lemma arduousness_is_shared_by_goods_that_are_distinct_from_beatitude:
  fixes arduous :: "'g \<Rightarrow> bool"
    and temporalGood beatitude :: "'g"
  assumes "arduous temporalGood"
    "temporalGood \<noteq> beatitude"
  shows "\<not> (\<forall> g. arduous g \<longrightarrow> g = beatitude)"
  using assms by blast

lemma the_gloss_identifies_the_good_beyond_the_veil_in_hebrews_with_heavenly_beatitude:
  fixes withinVeil beatitude :: "'g"
    and directsHopeTo :: "'g \<Rightarrow> bool"
  assumes "directsHopeTo withinVeil"
    "withinVeil = beatitude"
  shows "directsHopeTo beatitude"
  using assms by metis

lemma a_person_can_apprehend_an_end_as_perfect_good_without_grasping_its_specific_character:
  fixes apprehendedAsPerfectGood comprehendedWithinLife intelligibleForHope :: "'g \<Rightarrow> bool"
    and beatitude :: "'g"
  assumes "apprehendedAsPerfectGood beatitude"
    "\<not> comprehendedWithinLife beatitude"
    "\<forall> g. apprehendedAsPerfectGood g \<longrightarrow> intelligibleForHope g"
  shows "intelligibleForHope beatitude \<and> \<not> comprehendedWithinLife beatitude"
  using assms by blast

lemma petitions_for_several_goods_can_refer_to_one_principal_end:
  fixes requested :: "'g \<Rightarrow> bool"
    and orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and first second beatitude :: "'g"
  assumes "requested first \<and> requested second"
    "\<forall> g. requested g \<longrightarrow> orderedTo g beatitude"
  shows "\<exists> e. orderedTo first e \<and> orderedTo second e"
  using assms by blast

lemma the_relative_arduousness_of_a_secondary_good_does_not_require_its_being_greatest_in_the_order_of_ends:
  fixes exceedsUnaidedCapacity isGreatest :: "'g \<Rightarrow> bool"
    and lessThan :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and means endGood :: "'g"
  assumes "exceedsUnaidedCapacity means"
    "lessThan means endGood"
    "\<forall> x y. lessThan x y \<longrightarrow> \<not> isGreatest x"
  shows "\<exists> g. exceedsUnaidedCapacity g \<and> \<not> isGreatest g"
  using assms by blast

lemma pauls_confidence_in_the_completion_of_another_persons_good_work_supports_other_directed_hope:
  fixes expectsCompletion hopesForBeatitudeOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and paul hearer :: "'p"
  assumes "expectsCompletion paul hearer"
    "\<forall> p q. expectsCompletion p q \<longrightarrow> hopesForBeatitudeOf p q"
    "paul \<noteq> hearer"
  shows "\<exists> p q. p \<noteq> q \<and> hopesForBeatitudeOf p q"
  using assms by blast

lemma intercession_in_james_supplies_an_instance_of_petition_for_anothers_salvation:
  fixes petitionsFor hopesFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and petitioner neighbor :: "'p"
  assumes "petitionsFor petitioner neighbor"
    "\<forall> p q. petitionsFor p q \<longrightarrow> hopesFor p q"
    "petitioner \<noteq> neighbor"
  shows "\<exists> p q. hopesFor p q \<and> p \<noteq> q"
  using assms by blast

lemma the_common_object_of_hope_and_despair_extends_a_possible_object_of_despair_to_an_object_of_hope:
  fixes possibleDespairFor possibleHopeFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and agent other :: "'p"
  assumes "possibleDespairFor agent other"
    "\<forall> p q. possibleDespairFor p q \<longrightarrow> possibleHopeFor p q"
  shows "possibleHopeFor agent other"
  using assms by blast

lemma augustines_condition_on_the_person_to_whom_a_hoped_for_good_belongs_has_a_testable_consequence:
  fixes pertains hopes :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and agent :: "'p"
    and good :: "'g"
  assumes "\<forall> p g. hopes p g \<longrightarrow> pertains p g"
    "\<not> pertains agent good"
  shows "\<not> hopes agent good"
  using assms by blast

lemma the_collective_reply_derives_hope_for_a_friend_from_union_in_love:
  fixes united :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and ownGood hopesFor :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person friend :: "'p"
    and friendsBeatitude :: "'g"
  assumes "united person friend"
    "ownGood friend friendsBeatitude"
    "\<forall> p q g. united p q \<longrightarrow> ownGood q g \<longrightarrow> ownGood p g"
    "\<forall> g. ownGood person g \<longrightarrow> hopesFor person g"
  shows "hopesFor person friendsBeatitude"
  using assms by (rule union_in_love_extends_hope_to_anothers_beatitude)

lemma gregorys_account_of_intercession_gives_human_prayer_a_subordinate_role:
  fixes praysFor assistsToward :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and saint :: "'p"
    and beatitude :: "'g"
  assumes "praysFor saint beatitude"
    "\<forall> p g. praysFor p g \<longrightarrow> assistsToward p g"
  shows "\<exists> p. assistsToward p beatitude"
  using assms by blast

lemma the_reproach_in_jeremiah_depends_on_some_form_of_interpersonal_reliability_being_good:
  fixes censuredForBetrayal owesFidelity :: "'p \<Rightarrow> bool"
    and neighbor :: "'p"
  assumes "censuredForBetrayal neighbor"
    "\<forall> p. censuredForBetrayal p \<longrightarrow> owesFidelity p"
  shows "\<not> (\<forall> p. \<not> owesFidelity p)"
  using assms by blast

lemma requesting_help_from_a_person_expresses_an_expectation_from_that_person:
  fixes licitPetition expectsFrom :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
    and petitioner helper :: "'p"
    and aid :: "'g"
  assumes "licitPetition petitioner helper aid"
    "\<forall> p q g. licitPetition p q g \<longrightarrow> expectsFrom p q g"
  shows "\<exists> g. licitPetition petitioner helper g \<and> expectsFrom petitioner helper g"
  using assms by blast

lemma jeremiahs_reproof_bears_on_the_kind_of_reliance_condemned_in_the_oracle:
  fixes condemnedInOracle licit :: "'r \<Rightarrow> bool"
    and reliance :: "'r"
  assumes "condemnedInOracle reliance"
    "\<forall> r. condemnedInOracle r \<longrightarrow> \<not> licit r"
  shows "\<exists> r. condemnedInOracle r \<and> \<not> licit r"
  using assms by blast

lemma the_collective_reply_allows_a_secondary_helper_for_a_means_ordered_to_beatitude:
  fixes assistsIn :: "'h \<Rightarrow> 'g \<Rightarrow> bool"
    and orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and helper :: "'h"
    and means endGood :: "'g"
  assumes "assistsIn helper means"
    "orderedTo means endGood"
  shows "\<exists> g. assistsIn helper g \<and> orderedTo g endGood"
  using assms by (rule a_secondary_helper_can_serve_the_same_ultimate_good)

end
