theory One_End_Moral_Instruction_And_Determinations_Of_Worship
  imports Charity_And_Loving Moral_Old_Precepts The_Promise_To_Abraham_The_Scope_Of_The_Law_And_Its_Time
begin

lemma one_law_implies_one_prescription_only_if_all_precepts_of_a_single_law_must_be_identical:
  fixes first second :: "'p"
    and enactment :: "'l"
    and belongsTo :: "'p \<Rightarrow> 'l"
  assumes "belongsTo first = enactment \<and> belongsTo second = enactment"
    "\<forall> x y. belongsTo x = belongsTo y \<longrightarrow> x = y"
  shows "first = second"
  using assms by metis

lemma the_house_builders_art_supplies_one_end_for_different_tasks_without_collapsing_them_into_one_prescription:
  fixes first second :: "'a"
    and house :: "'e"
    and goal :: "'a \<Rightarrow> 'e"
  assumes "first \<noteq> second"
    "goal first = house \<and> goal second = house"
  shows "(goal first = goal second \<and> first \<noteq> second) \<and> \<not> (\<forall> a b. goal a = goal b \<longrightarrow> a = b)"
proof -
  have s: "goal first = goal second" using assms(2) by simp
  note exampleOfUnity = many_prescriptions_can_be_unified_by_one_end[where goalOf=goal and first=first and second=second, OF assms(1) s]
  from s assms(1) exampleOfUnity show ?thesis by blast
qed

lemma recapitulating_many_commands_in_neighbor_love_yields_only_one_command_if_recapitulation_is_identity:
  fixes first second love :: "'p"
    and summedIn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "summedIn first love \<and> summedIn second love"
    "\<forall> p q. summedIn p q \<longrightarrow> p = q"
  shows "first = second"
  using assms by metis

lemma loving_a_neighbor_for_gods_sake_can_fulfil_the_twofold_end_named_in_the_gospel_and_recapitulated_by_paul:
  fixes worshipper :: "'p"
    and lovesForGod lovesGod lovesNeighbor fulfilsEnd :: "'p \<Rightarrow> bool"
  assumes "lovesForGod worshipper"
    "\<forall> p. lovesForGod p \<longrightarrow> lovesGod p"
    "\<forall> p. lovesForGod p \<longrightarrow> lovesNeighbor p"
    "\<forall> p. lovesGod p \<longrightarrow> lovesNeighbor p \<longrightarrow> fulfilsEnd p"
  shows "(lovesGod worshipper \<and> lovesNeighbor worshipper) \<and> fulfilsEnd worshipper"
proof -
  note h = love_of_neighbor_for_gods_sake_executes_the_command_of_divine_love[where person=worshipper and lovesNeighborForGod=lovesForGod and lovesGod=lovesGod and lovesNeighbor=lovesNeighbor, OF assms(1-3)]
  from h assms(4) show ?thesis by blast
qed

lemma treating_the_golden_rule_as_an_exhaustive_identity_makes_each_directive_of_the_law_and_prophets_one_and_the_same:
  fixes rule :: "'p"
    and ofLaw expressedByRule :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. ofLaw p \<longrightarrow> expressedByRule p"
    "\<forall> p. expressedByRule p \<longrightarrow> p = rule"
  shows "\<forall> p q. ofLaw p \<longrightarrow> ofLaw q \<longrightarrow> p = q"
  using assms by metis

lemma the_golden_rule_can_make_the_measure_of_neighbor_love_explicit_in_a_concrete_act:
  fixes deed :: "'a"
    and reasonablyWillsForSelf owesNeighbor doesForNeighbor :: "'a \<Rightarrow> bool"
  assumes "reasonablyWillsForSelf deed"
    "\<forall> a. reasonablyWillsForSelf a \<longrightarrow> owesNeighbor a"
    "\<forall> a. owesNeighbor a \<longrightarrow> doesForNeighbor a"
  shows "owesNeighbor deed \<and> doesForNeighbor deed"
  using assms by blast

lemma reading_ephesians_as_referring_to_the_mosaic_enactment_gives_the_plurality_of_commands_a_specific_referent:
  fixes referent mosaic :: "'l"
    and contains :: "'l \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "referent = mosaic"
    "contains referent first \<and> contains referent second"
    "first \<noteq> second"
  shows "\<exists> p q. contains mosaic p \<and> contains mosaic q \<and> p \<noteq> q"
  using assms by metis

lemma distinguishing_natural_and_mosaic_law_excludes_all_shared_moral_precepts_only_on_a_disjointness_premise:
  fixes natural mosaic moral :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. moral p \<longrightarrow> natural p"
    "\<forall> p. natural p \<longrightarrow> \<not> mosaic p"
  shows "\<forall> p. moral p \<longrightarrow> \<not> mosaic p"
  using assms by blast

lemma adding_a_positive_observance_to_a_natural_precept_yields_distinct_bodies_of_law_with_an_actual_overlap:
  fixes duty rite :: "'p"
    and natural mosaic :: "'p \<Rightarrow> bool"
  assumes "natural duty"
    "\<forall> p. natural p \<longrightarrow> mosaic p"
    "mosaic rite \<and> \<not> natural rite"
  shows "(\<exists> p. natural p \<and> mosaic p) \<and> (\<exists> p. mosaic p \<and> \<not> natural p) \<and> \<not> (\<forall> p. mosaic p \<longleftrightarrow> natural p)"
  using assms by blast

lemma the_sufficiency_of_reason_for_moral_precepts_excludes_revealed_instruction_only_if_help_is_reserved_to_what_lies_beyond_reason:
  fixes moral reasonCanReach revealed :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. moral p \<longrightarrow> reasonCanReach p"
    "\<forall> p. revealed p \<longrightarrow> \<not> reasonCanReach p"
  shows "\<forall> p. moral p \<longrightarrow> \<not> revealed p"
  using assms by blast

lemma a_person_can_know_the_universal_principle_and_still_need_revealed_instruction_to_recognize_its_particular_application:
  fixes general caseJudgment conclusion :: "'p"
    and grasped recoverableByInstruction :: "'p \<Rightarrow> bool"
  assumes "grasped general"
    "\<not> grasped caseJudgment \<and> \<not> grasped conclusion"
    "recoverableByInstruction caseJudgment \<and> recoverableByInstruction conclusion"
  shows "grasped general \<and> (recoverableByInstruction caseJudgment \<and> \<not> grasped caseJudgment) \<and> (recoverableByInstruction conclusion \<and> \<not> grasped conclusion)"
  using assms by blast

lemma treating_the_psalms_life_giving_justifications_as_incompatible_with_every_sense_of_the_killing_letter_would_exclude_moral_commands:
  fixes moral partOfLetter givesLife kills :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. moral p \<longrightarrow> givesLife p"
    "\<forall> p. partOfLetter p \<longrightarrow> kills p"
    "\<forall> p. givesLife p \<longrightarrow> \<not> kills p"
  shows "\<forall> p. moral p \<longrightarrow> \<not> partOfLetter p"
  using assms by blast

lemma the_moral_command_against_coveting_can_increase_the_gravity_of_transgression_without_causing_the_sin_or_giving_the_grace_of_fulfilment:
  fixes sin command :: "'x"
    and takesOccasion :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and prohibits efficientlyCauses aggravatesBreach givesGrace :: "'x \<Rightarrow> bool"
  assumes "takesOccasion sin command"
    "prohibits command"
    "\<forall> x. prohibits x \<longrightarrow> aggravatesBreach x"
    "efficientlyCauses sin \<and> \<not> efficientlyCauses command"
    "\<not> givesGrace command"
  shows "(aggravatesBreach command \<and> \<not> efficientlyCauses command \<and> \<not> givesGrace command) \<and> sin \<noteq> command"
proof -
  note occasion = sin_taking_occasion_from_a_prohibition_can_explain_increased_guilt_without_assigning_the_efficient_cause_of_sin_to_the_command[where sin=sin and command=command and takesOccasion=takesOccasion and prohibits=prohibits and efficientlyCauses=efficientlyCauses and aggravatesBreach=aggravatesBreach, OF assms(1-4)]
  from occasion assms(5) show ?thesis by blast
qed

lemma the_gloss_on_the_discipline_of_hebrews_yields_a_moral_reading_of_the_instruction_given_with_the_law_in_sirach:
  fixes law :: "'l"
    and instruction discipline formsConduct :: "'l \<Rightarrow> bool"
  assumes "instruction law \<and> discipline law"
    "\<forall> x. discipline x \<longrightarrow> formsConduct x"
  shows "\<exists> x. instruction x \<and> formsConduct x"
  using assms by blast

lemma classifying_all_directed_actions_as_moral_in_the_broad_sense_rules_out_ceremonial_precepts_only_on_an_exclusivity_assumption:
  fixes concernsHuman broadlyMoral ceremonial :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. concernsHuman p \<longrightarrow> broadlyMoral p"
    "\<forall> p. broadlyMoral p \<longrightarrow> \<not> ceremonial p"
  shows "\<forall> p. concernsHuman p \<longrightarrow> \<not> ceremonial p"
  using assms by blast

lemma a_prescription_directing_outward_worship_can_belong_to_a_law_directing_human_actions:
  fixes rite :: "'a"
    and actOfWorship humanAct directed :: "'a \<Rightarrow> bool"
  assumes "actOfWorship rite"
    "\<forall> a. actOfWorship a \<longrightarrow> humanAct a"
    "directed rite"
  shows "(humanAct rite \<and> directed rite) \<and> \<not> (\<forall> a. actOfWorship a \<longrightarrow> \<not> directed a)"
  using assms by blast

lemma ciceros_placement_of_cult_under_the_virtue_of_religion_would_exclude_a_ceremonial_class_only_if_all_regulations_of_a_virtue_shared_one_description:
  fixes offering :: "'a"
    and worship virtuous moralOnly :: "'a \<Rightarrow> bool"
  assumes "worship offering"
    "\<forall> a. worship a \<longrightarrow> virtuous a"
    "\<forall> a. virtuous a \<longrightarrow> moralOnly a"
  shows "moralOnly offering"
  using assms by blast

lemma a_ceremonial_determination_can_particularize_worship_while_the_natural_duty_to_worship_remains_moral:
  fixes offering :: "'p"
    and determines derived deduced outward ceremonial :: "'p \<Rightarrow> bool"
  assumes "determines offering"
    "\<forall> p. determines p \<longrightarrow> derived p"
    "\<not> deduced offering"
    "\<forall> p. determines p \<longrightarrow> outward p"
    "\<forall> p. determines p \<longrightarrow> outward p \<longrightarrow> ceremonial p"
  shows "(derived offering \<and> \<not> deduced offering) \<and> ceremonial offering"
proof -
  note choice = a_positive_determination_can_derive_its_range_of_options_from_the_natural_rule_without_itself_being_a_deduction_from_that_rule[where statute=offering and determination=determines and derived=derived and deduced=deduced, OF assms(1-3)]
  note cult = ceremonial_precept_determines_worship[where p=offering and specifiesWorship=determines and outwardObservance=outward and ceremonial=ceremonial, OF assms(1,4,5)]
  from choice cult show ?thesis by blast
qed

lemma the_primacy_of_words_among_signs_excludes_enacted_figures_only_if_the_best_verbal_sign_makes_every_visible_aid_redundant:
  fixes visible word :: "'s"
    and moreGeneral :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and contributes :: "'s \<Rightarrow> bool"
  assumes "moreGeneral word visible"
    "\<forall> a b. moreGeneral a b \<longrightarrow> \<not> contributes b"
  shows "\<not> contributes visible"
  using assms by blast

lemma visible_enactment_can_add_a_mode_of_instruction_to_the_verbal_expression_of_the_same_sensible_likeness:
  fixes speech rite :: "'s"
    and image :: "'m"
    and signifies :: "'s \<Rightarrow> 'm \<Rightarrow> bool"
    and offeredToSight :: "'s \<Rightarrow> bool"
  assumes "signifies speech image \<and> signifies rite image"
    "\<not> offeredToSight speech \<and> offeredToSight rite"
  shows "(signifies speech image \<and> signifies rite image) \<and> speech \<noteq> rite \<and> \<not> (\<forall> s. signifies s image \<longrightarrow> \<not> offeredToSight s)"
  using assms by metis

lemma deuteronomys_additional_charge_to_teach_ceremonies_extends_beyond_the_moral_words_of_the_two_tablets:
  fixes command rite :: "'p"
    and onTablets moral taughtAdditionally :: "'p \<Rightarrow> bool"
  assumes "onTablets command"
    "\<forall> p. onTablets p \<longrightarrow> moral p"
    "taughtAdditionally rite"
    "\<forall> p. taughtAdditionally p \<longrightarrow> \<not> onTablets p"
  shows "(moral command \<and> taughtAdditionally rite) \<and> command \<noteq> rite"
  using assms by metis

end
