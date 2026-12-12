theory Faith_As_Habit_Disputed
  imports Confession_Disputed Faith_As_Virtue
begin

lemma faith_as_a_quality_cannot_be_substance_in_the_categorial_sense:
  fixes quality categorialSubstance :: "'o \<Rightarrow> bool"
    and faith :: "'o"
  assumes "quality faith"
    "\<forall> x. quality x \<longrightarrow> \<not> categorialSubstance x"
  shows "\<not> categorialSubstance faith"
  using assms by blast

lemma treating_every_object_named_in_a_definition_as_proper_would_assign_hope_and_faith_one_object:
  fixes properToHope properToFaith :: "'o \<Rightarrow> bool"
    and futureGood :: "'o"
  assumes "properToHope futureGood"
    "\<forall> x. properToHope x \<longrightarrow> \<not> properToFaith x"
  shows "\<not> properToFaith futureGood"
  using assms by blast

lemma a_rule_selecting_the_more_perfecting_virtue_would_favor_charity_in_the_definition:
  fixes perfectsMore preferableObject :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity hope :: "'v"
  assumes "perfectsMore charity hope"
    "\<forall> v w. perfectsMore v w \<longrightarrow> preferableObject v w"
  shows "preferableObject charity hope"
  using assms by blast

lemma exclusive_coordinate_genera_cannot_both_classify_the_same_thing:
  fixes substanceGenus argumentGenus :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. substanceGenus x \<longrightarrow> \<not> argumentGenus x"
  shows "\<not> (\<exists> x. substanceGenus x \<and> argumentGenus x)"
  using assms by blast

lemma if_every_argument_makes_its_object_manifest_there_cannot_be_an_argument_for_the_unseen:
  fixes hasArgument manifest :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. hasArgument c \<longrightarrow> manifest c"
  shows "\<not> (\<exists> c. hasArgument c \<and> \<not> manifest c)"
  using assms by blast

lemma apostolic_authority_supplies_the_ground_for_receiving_the_description_in_hebrews:
  fixes apostolicDescription authoritative acceptable :: "'d \<Rightarrow> bool"
    and formula :: "'d"
  assumes "apostolicDescription formula"
    "\<forall> d. apostolicDescription d \<longrightarrow> authoritative d"
    "\<forall> d. authoritative d \<longrightarrow> acceptable d"
  shows "acceptable formula"
  using assms by blast

lemma substance_in_the_sense_of_an_inchoate_principle_need_not_be_categorial_substance:
  fixes initialPrinciple containsVirtually calledSubstance categoricallySubstance :: "'o \<Rightarrow> bool"
    and beginning :: "'o"
  assumes "initialPrinciple beginning"
    "containsVirtually beginning"
    "\<forall> x. initialPrinciple x \<longrightarrow> containsVirtually x \<longrightarrow> calledSubstance x"
    "\<not> categoricallySubstance beginning"
  shows "\<exists> x. calledSubstance x \<and> \<not> categoricallySubstance x"
  using assms by blast

lemma an_end_of_the_commanding_will_can_enter_the_definition_of_an_intellectual_act:
  fixes commandedByWill :: "'a \<Rightarrow> bool"
    and willedEnd :: "'e \<Rightarrow> bool"
    and orderedTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and hopedFor :: "'e"
  assumes "commandedByWill act"
    "willedEnd hopedFor"
    "\<forall> a e. commandedByWill a \<longrightarrow> willedEnd e \<longrightarrow> orderedTo a e"
  shows "orderedTo act hopedFor"
  using assms by blast

lemma being_loved_does_not_alone_distinguish_an_absent_object:
  fixes loved present absent :: "'o \<Rightarrow> bool"
    and seenGood :: "'o"
  assumes "loved seenGood"
    "present seenGood"
    "\<forall> x. present x \<longrightarrow> \<not> absent x"
  shows "\<not> (\<forall> x. loved x \<longrightarrow> absent x)"
  using assms by blast

lemma two_aspects_of_one_act_need_not_be_two_coordinate_genera:
  fixes anticipates suppliesGroundFor :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and act :: "'a"
    and hopedFor unseen :: "'o"
  assumes "anticipates act hopedFor"
    "suppliesGroundFor act unseen"
  shows "\<exists> a. anticipates a hopedFor \<and> suppliesGroundFor a unseen"
  using assms by blast

lemma a_ground_from_divine_authority_can_support_assent_while_leaving_the_object_unseen:
  fixes divinelyAttested hasGround intrinsicallyManifest :: "'c \<Rightarrow> bool"
    and article :: "'c"
  assumes "divinelyAttested article"
    "\<forall> c. divinelyAttested c \<longrightarrow> hasGround c"
    "\<not> intrinsicallyManifest article"
  shows "\<not> (\<forall> c. hasGround c \<longrightarrow> intrinsicallyManifest c)"
  using assms by blast

lemma if_augustines_placement_in_the_will_designated_the_sole_subject_it_would_exclude_intellect:
  fixes subjectOfFaith :: "'p \<Rightarrow> bool"
    and will intellect :: "'p"
  assumes "subjectOfFaith will"
    "will \<noteq> intellect"
    "\<forall> p q. subjectOfFaith p \<longrightarrow> subjectOfFaith q \<longrightarrow> p = q"
  shows "\<not> subjectOfFaith intellect"
  using assms by blast

lemma making_the_power_responsible_for_praise_the_sole_subject_would_assign_faith_to_will:
  fixes powerOfObedience groundsPraise subjectOfFaith :: "'p \<Rightarrow> bool"
    and will :: "'p"
  assumes "powerOfObedience will"
    "\<forall> p. powerOfObedience p \<longrightarrow> groundsPraise p"
    "\<forall> p. groundsPraise p \<longrightarrow> subjectOfFaith p"
  shows "subjectOfFaith will"
  using assms by blast

lemma excluding_both_speculative_and_practical_intellect_would_exclude_intellect_altogether:
  fixes intellectual speculative practical :: "'a \<Rightarrow> bool"
    and faith :: "'a"
  assumes "\<forall> x. intellectual x \<longrightarrow> speculative x \<or> practical x"
    "\<not> speculative faith"
    "\<not> practical faith"
  shows "\<not> intellectual faith"
  using assms by blast

lemma succession_by_intellectual_vision_supports_an_intellectual_subject_for_faith:
  fixes succeeds :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and subjectOf :: "'a \<Rightarrow> 'p"
    and faith vision :: "'a"
    and intellect :: "'p"
  assumes "succeeds vision faith"
    "subjectOf vision = intellect"
    "\<forall> a b. succeeds a b \<longrightarrow> subjectOf a = subjectOf b"
  shows "subjectOf faith = intellect"
  using assms by metis

lemma the_wills_command_of_assent_preserves_the_act_of_the_intellect:
  fixes commanded elicited :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and act :: "'a"
    and will intellect :: "'p"
  assumes "commanded act will"
    "elicited act intellect"
    "will \<noteq> intellect"
  shows "\<exists> a. \<exists> p q. p \<noteq> q \<and> commanded a p \<and> elicited a q"
  using assms by blast

lemma well_disposed_obedience_requires_the_commanding_and_the_assenting_power:
  fixes willing intellectuallyDisposed fullyDisposed :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "willing act"
    "\<not> intellectuallyDisposed act"
    "\<forall> a. fullyDisposed a \<longrightarrow> intellectuallyDisposed a"
  shows "\<not> (\<forall> a. willing a \<longrightarrow> fullyDisposed a)"
  using assms by blast

lemma a_speculative_grasp_of_first_truth_can_direct_action_as_an_end:
  fixes speculativelyKnown endOfAction canGuide :: "'t \<Rightarrow> bool"
    and truth :: "'t"
  assumes "speculativelyKnown truth"
    "endOfAction truth"
    "\<forall> t. speculativelyKnown t \<longrightarrow> endOfAction t \<longrightarrow> canGuide t"
  shows "\<exists> t. speculativelyKnown t \<and> canGuide t"
  using assms by blast

lemma a_rule_accounting_only_for_intrinsic_specific_form_would_exclude_charity_as_form_of_faith:
  fixes distinctSpecies intrinsicallyForms :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and faith charity :: "'v"
  assumes "distinctSpecies charity faith"
    "\<forall> v w. distinctSpecies v w \<longrightarrow> \<not> intrinsicallyForms v w"
  shows "\<not> intrinsicallyForms charity faith"
  using assms by blast

lemma requiring_a_common_subject_would_block_an_intrinsic_form_in_two_powers:
  fixes subjectOf :: "'v \<Rightarrow> 'p"
    and intrinsicForm :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity faith :: "'v"
  assumes "subjectOf charity \<noteq> subjectOf faith"
    "\<forall> v w. intrinsicForm v w \<longrightarrow> subjectOf v = subjectOf w"
  shows "\<not> intrinsicForm charity faith"
  using assms by blast

lemma obediences_role_as_a_volitional_principle_does_not_by_itself_settle_which_principle_forms_the_act:
  fixes volitionalPrinciple formsFaith :: "'v \<Rightarrow> bool"
    and obedience :: "'v"
  assumes "volitionalPrinciple obedience"
    "\<forall> v. volitionalPrinciple v \<longrightarrow> formsFaith v"
  shows "formsFaith obedience"
  using assms by blast

lemma working_through_love_supplies_the_counterargument_for_charity_as_form:
  fixes worksThrough formOf :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and faith love :: "'v"
  assumes "worksThrough faith love"
    "\<forall> v w. worksThrough v w \<longrightarrow> formOf w v"
  shows "formOf love faith"
  using assms by blast

lemma one_act_can_receive_ordered_determinations_from_more_than_one_habit:
  fixes informs :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and faith charity :: "'h"
    and act :: "'a"
  assumes "informs faith act"
    "informs charity act"
    "faith \<noteq> charity"
  shows "\<exists> a. \<exists> h k. h \<noteq> k \<and> informs h a \<and> informs k a"
  using assms by blast

lemma informing_an_act_is_a_different_relation_from_inhering_in_the_same_power:
  fixes subjectOf :: "'h \<Rightarrow> 'p"
    and elicits ordersAct :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and faith charity :: "'h"
    and belief :: "'a"
  assumes "subjectOf charity \<noteq> subjectOf faith"
    "elicits faith belief"
    "ordersAct charity belief"
  shows "(\<exists> a. elicits faith a \<and> ordersAct charity a) \<and> subjectOf charity \<noteq> subjectOf faith"
  using assms by blast

lemma a_principle_that_orders_obedience_can_reach_the_act_that_obedience_commands:
  fixes informedBy :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and commands orders :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and obedience charity :: "'v"
    and act :: "'a"
  assumes "informedBy obedience charity"
    "commands obedience act"
    "\<forall> v w a. informedBy v w \<longrightarrow> commands v a \<longrightarrow> orders w a"
  shows "orders charity act"
  using assms by blast

lemma treating_every_imperfection_as_essential_would_exclude_numerical_persistence:
  fixes imperfect becomesPerfect persistsThroughChange :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "imperfect faith"
    "becomesPerfect faith"
    "\<forall> h. imperfect h \<longrightarrow> becomesPerfect h \<longrightarrow> \<not> persistsThroughChange h"
  shows "\<not> persistsThroughChange faith"
  using assms by blast

lemma taking_dead_faith_as_dead_in_the_same_sense_as_a_dead_animal_would_preclude_revival:
  fixes dead canRevive :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "dead faith"
    "\<forall> h. dead h \<longrightarrow> \<not> canRevive h"
  shows "\<not> canRevive faith"
  using assms by blast

lemma identifying_equal_effect_with_identical_production_would_require_a_second_habit_in_the_believer:
  fixes receivesGrace newHabit :: "'p \<Rightarrow> bool"
    and believer nonbeliever :: "'p"
  assumes "receivesGrace believer \<and> receivesGrace nonbeliever"
    "newHabit nonbeliever"
    "\<forall> p q. receivesGrace p \<longrightarrow> receivesGrace q \<longrightarrow> newHabit p \<longrightarrow> newHabit q"
  shows "newHabit believer"
  using assms by blast

lemma assigning_the_change_to_the_accident_itself_would_conflict_with_the_boethian_premise:
  fixes accident alteredInItself :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "accident faith"
    "\<forall> h. accident h \<longrightarrow> \<not> alteredInItself h"
  shows "\<not> alteredInItself faith"
  using assms by blast

lemma the_language_of_revival_in_the_gloss_presupposes_the_continuity_of_what_revives:
  fixes formerlyDead revives nowLiving :: "'h \<Rightarrow> bool"
    and faith :: "'h"
  assumes "formerlyDead faith"
    "revives faith"
    "\<forall> h. revives h \<longrightarrow> nowLiving h"
  shows "\<exists> h. formerlyDead h \<and> nowLiving h"
  using assms by blast

lemma growing_beyond_childhood_gives_a_counterexample_to_universal_displacement_by_perfection:
  fixes child adult :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and earlier later :: "'t"
  assumes "child person earlier"
    "adult person later"
    "\<forall> p t. adult p t \<longrightarrow> \<not> child p t"
  shows "\<exists> p. child p earlier \<and> \<not> child p later"
  using assms by blast

lemma the_life_of_faith_and_an_animals_substantial_life_differ_as_to_essentiality:
  fixes calledLife essentialToBearer :: "'f \<Rightarrow> bool"
    and animalSoul charity :: "'f"
  assumes "calledLife animalSoul \<and> calledLife charity"
    "essentialToBearer animalSoul"
    "\<not> essentialToBearer charity"
  shows "(\<exists> f. calledLife f \<and> essentialToBearer f) \<and> \<not> (\<forall> f. calledLife f \<longrightarrow> essentialToBearer f)"
  using assms by blast

lemma sustaining_an_existing_habit_and_creating_a_new_one_can_both_be_effects_of_grace:
  fixes graceWorks createsHabit confirmsHabit :: "'p \<Rightarrow> bool"
    and believer convert :: "'p"
  assumes "graceWorks believer \<and> confirmsHabit believer"
    "graceWorks convert \<and> createsHabit convert"
    "\<not> createsHabit believer"
  shows "(\<exists> p. graceWorks p \<and> createsHabit p) \<and> (\<exists> p. graceWorks p \<and> confirmsHabit p \<and> \<not> createsHabit p)"
  using assms by blast

lemma change_in_the_bearers_charity_need_not_change_which_habit_the_bearer_has:
  fixes possessedHabit :: "'t \<Rightarrow> 'h"
    and hasCharity :: "'t \<Rightarrow> bool"
    and before after :: "'t"
  assumes "possessedHabit before = possessedHabit after"
    "\<not> hasCharity before"
    "hasCharity after"
  shows "possessedHabit before = possessedHabit after \<and> \<not> (hasCharity before \<longleftrightarrow> hasCharity after)"
  using assms by blast

end
