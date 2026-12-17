theory Concord_Tranquility_And_Common_Ends_Disputed
  imports Joy_Participation_And_Rest_Disputed Charity_And_Peace
begin

lemma identifying_peace_with_any_concord_drops_the_ordered_qualification_in_augustines_definition:
  fixes peace concord ordered :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. peace s \<longleftrightarrow> concord s \<and> ordered s"
    "\<forall> s. concord s \<longrightarrow> ordered s"
  shows "\<forall> s. peace s \<longleftrightarrow> concord s"
  using assms by blast

lemma two_reversible_definitions_by_union_of_wills_would_make_peace_and_concord_coextensive:
  fixes peace concord unifiedWills :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. peace s \<longleftrightarrow> unifiedWills s"
    "\<forall> s. concord s \<longleftrightarrow> unifiedWills s"
  shows "\<forall> s. peace s \<longleftrightarrow> concord s"
  using assms by blast

lemma a_common_opposite_identifies_peace_and_concord_only_if_it_is_the_same_exhaustive_opposite:
  fixes dissension peace concord :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. peace s \<longleftrightarrow> \<not> dissension s"
    "\<forall> s. concord s \<longleftrightarrow> \<not> dissension s"
  shows "\<forall> s. peace s \<longleftrightarrow> concord s"
  using assms by blast

lemma agreement_in_wrongdoing_supplies_the_counterexample_on_the_reading_from_isaiah:
  fixes concord wicked truePeace :: "'s \<Rightarrow> bool"
    and agreement :: "'s"
  assumes "concord agreement"
    "wicked agreement"
    "\<forall> s. wicked s \<longrightarrow> \<not> truePeace s"
  shows "\<not> (\<forall> s. concord s \<longrightarrow> truePeace s)"
  using assms by blast

lemma outward_agreement_extracted_by_fear_can_leave_the_participants_desires_in_conflict:
  fixes concord :: "bool"
    and desires :: "'g \<Rightarrow> bool"
    and compatible :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and safety preferredCourse :: "'g"
  assumes "concord"
    "desires safety"
    "desires preferredCourse"
    "\<not> compatible safety preferredCourse"
  shows "concord \<and> \<not> charity_peace concord desires compatible"
  using assms by (rule outward_concord_can_coexist_with_inward_conflict)

lemma complete_consent_requires_internal_compatibility_as_well_as_assent_with_another_person:
  fixes concord :: "bool"
    and wants :: "'g \<Rightarrow> bool"
    and compatible :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and one other :: "'g"
  assumes "charity_peace concord wants compatible"
    "wants one"
    "wants other"
  shows "concord \<and> compatible one other"
  using assms unfolding charity_peace_def by blast

lemma the_two_senses_of_dissension_have_different_implications_for_concord_and_peace:
  fixes inwardConflict outwardAgreement peaceful :: "'s \<Rightarrow> bool"
    and divided :: "'s"
  assumes "inwardConflict divided"
    "outwardAgreement divided"
    "\<forall> s. inwardConflict s \<longrightarrow> \<not> peaceful s"
  shows "outwardAgreement divided \<and> \<not> peaceful divided"
  using assms by blast

lemma the_objection_from_lack_of_cognition_requires_conscious_consent_in_every_desire_for_peace:
  fixes cognizes consents seeksPeace :: "'b \<Rightarrow> bool"
    and being :: "'b"
  assumes "\<not> cognizes being"
    "\<forall> b. consents b \<longrightarrow> cognizes b"
    "\<forall> b. seeksPeace b \<longrightarrow> consents b"
  shows "\<not> seeksPeace being"
  using assms by blast

lemma the_objection_from_conflict_assumes_the_opposed_ends_are_desired_in_the_same_respect:
  fixes seeksContention seeksPeace :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "seeksContention person"
    "\<forall> p. seeksContention p \<longrightarrow> \<not> seeksPeace p"
  shows "\<not> (\<forall> p. seeksPeace p)"
  using assms by blast

lemma a_bad_seeming_peace_counterexamples_unqualified_desirability_of_everything_named_peace:
  fixes calledPeace good desirable :: "'s \<Rightarrow> bool"
    and state :: "'s"
  assumes "calledPeace state"
    "\<not> good state"
    "\<forall> s. desirable s \<longrightarrow> good s"
  shows "\<not> (\<forall> s. calledPeace s \<longrightarrow> desirable s)"
  using assms by blast

lemma peace_possible_in_this_life_is_not_reached_only_at_the_final_end:
  fixes attainableNow ultimateOnly peace :: "'s \<Rightarrow> bool"
    and concord :: "'s"
  assumes "peace concord \<and> attainableNow concord"
    "\<forall> s. attainableNow s \<longrightarrow> \<not> ultimateOnly s"
  shows "\<exists> s. peace s \<and> \<not> ultimateOnly s"
  using assms by blast

lemma the_universal_peace_claim_attributed_to_augustine_and_dionysius_includes_any_particular_seeker:
  fixes hasAppetite seeksPeace :: "'p \<Rightarrow> bool"
    and being :: "'p"
  assumes "hasAppetite being"
    "\<forall> p. hasAppetite p \<longrightarrow> seeksPeace p"
  shows "\<exists> p. hasAppetite p \<and> seeksPeace p"
  using assms by blast

lemma dionysiuss_connaturality_allows_a_natural_inclination_without_an_exercise_of_consent:
  fixes naturalHarmony consents seeksInNaturalMode :: "'b \<Rightarrow> bool"
    and being :: "'b"
  assumes "naturalHarmony being"
    "\<not> consents being"
    "\<forall> b. naturalHarmony b \<longrightarrow> seeksInNaturalMode b"
  shows "\<exists> b. seeksInNaturalMode b \<and> \<not> consents b"
  using assms by blast

lemma opposition_to_a_present_settlement_can_be_explained_by_desire_for_a_different_agreement:
  fixes rejects wantsAsEnd :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and person :: "'p"
    and present hoped :: "'s"
  assumes "rejects person present"
    "wantsAsEnd person hoped"
    "\<forall> p s. rejects p s \<longrightarrow> \<not> wantsAsEnd p s"
  shows "present \<noteq> hoped \<and> wantsAsEnd person hoped"
  using assms by blast

lemma the_appearance_of_repose_can_leave_a_defect_in_the_good_sought:
  fixes appearsRestful hasDefect truePeace :: "'s \<Rightarrow> bool"
    and state :: "'s"
  assumes "appearsRestful state"
    "hasDefect state"
    "\<forall> s. truePeace s \<longrightarrow> \<not> hasDefect s"
  shows "\<exists> s. appearsRestful s \<and> \<not> truePeace s"
  using assms by blast

lemma the_principal_desire_can_rest_in_god_while_another_disturbance_excludes_perfect_peace:
  fixes mainDesireAtRest disturbed perfectPeace :: "'s \<Rightarrow> bool"
    and present :: "'s"
  assumes "mainDesireAtRest present"
    "disturbed present"
    "\<forall> s. perfectPeace s \<longrightarrow> \<not> disturbed s"
  shows "mainDesireAtRest present \<and> \<not> perfectPeace present"
  using assms by blast

lemma the_objection_from_peace_without_grace_requires_the_observed_peace_to_have_the_full_theological_sense:
  fixes observedPeace charity grace :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "observedPeace person"
    "\<not> grace person"
    "\<forall> p. charity p \<longrightarrow> grace p"
  shows "\<exists> p. observedPeace p \<and> \<not> charity p"
  using assms by blast

lemma examples_of_charitable_persons_disagreeing_challenge_a_universal_prohibition_of_every_difference_of_opinion:
  fixes charitable :: "'p \<Rightarrow> bool"
    and differsInOpinion :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "charitable one \<and> charitable other"
    "differsInOpinion one other"
  shows "\<not> (\<forall> a b. charitable a \<longrightarrow> charitable b \<longrightarrow> \<not> differsInOpinion a b)"
  using assms by blast

lemma isaiahs_attribution_to_justice_excludes_charity_only_when_every_causal_role_is_exclusive:
  fixes source :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and justice charity :: "'v"
    and peace :: "'a"
  assumes "source justice peace"
    "justice \<noteq> charity"
    "\<forall> v w a. source v a \<longrightarrow> source w a \<longrightarrow> v = w"
  shows "\<not> source charity peace"
  using assms by blast

lemma the_psalmist_associates_love_of_the_law_with_the_possession_of_peace:
  fixes lovesLaw enjoysPeace :: "'p \<Rightarrow> bool"
    and lover :: "'p"
  assumes "lovesLaw lover"
    "\<forall> p. lovesLaw p \<longrightarrow> enjoysPeace p"
  shows "\<exists> p. lovesLaw p \<and> enjoysPeace p"
  using assms by blast

lemma apparent_peace_is_compatible_with_a_misplaced_final_end_on_aquinass_account:
  fixes appearsAtPeace misplacedEnd attachedToTrueEnd trulyAtPeace :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "appearsAtPeace person"
    "misplacedEnd person"
    "\<forall> p. misplacedEnd p \<longrightarrow> \<not> attachedToTrueEnd p"
    "\<forall> p. trulyAtPeace p \<longrightarrow> attachedToTrueEnd p"
  shows "appearsAtPeace person \<and> \<not> trulyAtPeace person"
  using assms by blast

lemma agreement_on_a_shared_end_does_not_require_identifying_each_persons_judgment_about_a_means:
  fixes wills regardsAsServing :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and one other :: "'p"
    and endGood measure :: "'g"
  assumes "wills one endGood \<and> wills other endGood"
    "regardsAsServing one measure"
    "\<not> regardsAsServing other measure"
  shows "(\<exists> g. wills one g \<and> wills other g) \<and> \<not> (\<forall> m. regardsAsServing one m \<longleftrightarrow> regardsAsServing other m)"
  using assms by blast

lemma removal_of_an_obstacle_and_positive_union_can_contribute_to_one_peace:
  fixes removesObstacle unifies contributes :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and justice charity :: "'v"
    and peace :: "'a"
  assumes "removesObstacle justice peace"
    "unifies charity peace"
    "\<forall> v a. removesObstacle v a \<longrightarrow> contributes v a"
    "\<forall> v a. unifies v a \<longrightarrow> contributes v a"
  shows "contributes justice peace \<and> contributes charity peace"
  using assms by blast

lemma a_command_in_mark_requires_an_act_of_virtue_and_leaves_open_which_habit_it_proceeds_from:
  fixes commanded :: "'a \<Rightarrow> bool"
    and actOf :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and peace :: "'a"
  assumes "commanded peace"
    "\<forall> a. commanded a \<longrightarrow> (\<exists> h. actOf a h)"
  shows "\<exists> h. actOf peace h"
  using assms by (rule the_command_to_rejoice_yields_an_act_of_virtue_before_it_yields_any_distinct_habit)

lemma the_merit_of_peacemaking_in_matthew_provides_an_act_traceable_to_a_virtue:
  fixes merits :: "'a \<Rightarrow> bool"
    and comesFrom :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and peacemaking :: "'a"
  assumes "merits peacemaking"
    "\<forall> a. merits a \<longrightarrow> (\<exists> h. comesFrom a h)"
  shows "\<exists> h. comesFrom peacemaking h"
  using assms by blast

lemma the_dissensions_in_galatians_support_a_distinct_virtue_only_with_a_one_to_one_opposition_rule:
  fixes vice namesVirtue :: "'a \<Rightarrow> bool"
    and opposed :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and dissension peace :: "'a"
  assumes "vice dissension"
    "opposed dissension peace"
    "\<forall> v a. vice v \<longrightarrow> opposed v a \<longrightarrow> namesVirtue a"
  shows "namesVirtue peace"
  using assms by blast

lemma peace_considered_as_the_final_end_differs_from_virtue_considered_as_the_way_to_it:
  fixes endInThisRespect virtueAsWay :: "'a \<Rightarrow> bool"
    and peace :: "'a"
  assumes "endInThisRespect peace"
    "\<forall> a. virtueAsWay a \<longrightarrow> \<not> endInThisRespect a"
  shows "\<not> virtueAsWay peace"
  using assms by blast

lemma an_act_of_charity_can_be_both_commanded_and_counted_among_the_fruits:
  fixes actOfCharity sweetSpiritualGood withinPrecept fruit :: "'a \<Rightarrow> bool"
    and peace :: "'a"
  assumes "actOfCharity peace"
    "sweetSpiritualGood peace"
    "\<forall> a. actOfCharity a \<longrightarrow> withinPrecept a"
    "\<forall> a. sweetSpiritualGood a \<longrightarrow> fruit a"
  shows "withinPrecept peace \<and> fruit peace"
  using assms by blast

lemma the_reference_to_the_previous_reply_locates_the_merit_of_peacemaking_in_its_proceeding_from_charity:
  fixes actOf :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and meritorious :: "'a \<Rightarrow> bool"
    and peacemaking :: "'a"
    and charity :: "'h"
  assumes "actOf peacemaking charity"
    "\<forall> a. actOf a charity \<longrightarrow> meritorious a"
  shows "meritorious peacemaking \<and> (\<exists> h. actOf peacemaking h)"
  using assms by blast

lemma different_opposed_faults_can_correspond_to_distinct_acts_of_one_virtue:
  fixes produces :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and opposes :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and charity :: "'h"
    and love peace :: "'a"
    and hatred dissension :: "'v"
  assumes "produces charity love \<and> produces charity peace"
    "opposes hatred love \<and> opposes dissension peace"
    "hatred \<noteq> dissension"
  shows "\<exists> a b v w. produces charity a \<and> produces charity b \<and> opposes v a \<and> opposes w b \<and> v \<noteq> w"
  using assms by blast

end
