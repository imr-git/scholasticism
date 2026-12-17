theory The_Measure_Of_Grace_And_Its_Order_To_Personal_Union
  imports Gifts_Of_The_Head_And_The_Judgment_Of_Prophecy
begin

lemma the_absence_of_faith_would_refute_fullness_if_fullness_entailed_every_habit_in_its_wayfarer_mode:
  fixes faith hope :: "'v"
    and derived held :: "'v \<Rightarrow> bool"
    and full :: "bool"
  assumes "derived faith \<and> derived hope"
    "\<forall> v. full \<longrightarrow> derived v \<longrightarrow> held v"
    "\<not> held faith \<and> \<not> held hope"
  shows "\<not> full"
  using assms by blast

lemma making_prior_impiety_necessary_for_operating_grace_would_exclude_its_fullness_in_the_sinless_subject:
  fixes full operative onceImpious :: "bool"
  assumes "full \<longrightarrow> operative"
    "operative \<longrightarrow> onceImpious"
    "\<not> onceImpious"
  shows "\<not> full"
  using assms by blast

lemma the_objection_from_james_makes_descent_from_the_giver_a_restriction_on_the_recipients_measure:
  fixes perfectGift fromAbove partialReceipt fullReceipt :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. perfectGift g \<longrightarrow> fromAbove g"
    "\<forall> g. fromAbove g \<longrightarrow> partialReceipt g"
    "\<forall> g. partialReceipt g \<longrightarrow> \<not> fullReceipt g"
  shows "\<forall> g. perfectGift g \<longrightarrow> \<not> fullReceipt g"
  using assms by blast

lemma johns_witness_attributes_the_joint_predicates_of_grace_and_truth_to_the_incarnate_word:
  fixes witnessed christ :: "'p"
    and grace truth :: "'p \<Rightarrow> bool"
  assumes "grace witnessed \<and> truth witnessed"
    "witnessed = christ"
  shows "grace christ \<and> truth christ"
  using assms by blast

lemma mary_and_stephen_are_counterexamples_to_uniqueness_if_fullness_is_read_univocally:
  fixes christ mary stephen :: "'p"
    and full :: "'p \<Rightarrow> bool"
  assumes "full mary"
    "full stephen"
    "mary \<noteq> christ"
    "stephen \<noteq> christ"
  shows "(full mary \<and> full stephen \<and> stephen \<noteq> christ) \<and> \<not> (\<forall> p. full p \<longrightarrow> p = christ)"
  using assms by blast

lemma the_ephesian_prayer_conflicts_with_exclusivity_if_it_is_granted_in_the_very_same_sense_of_fullness:
  fixes christ recipient :: "'p"
    and fulfillmentAt :: "'p \<Rightarrow> bool"
    and full :: "'p \<Rightarrow> bool"
  assumes "recipient \<noteq> christ"
    "fulfillmentAt recipient"
    "\<forall> p. fulfillmentAt p \<longrightarrow> full p"
  shows "\<not> (\<forall> p. full p \<longrightarrow> p = christ)"
  using assms by blast

lemma the_comparison_with_glory_requires_transferring_shared_goods_back_to_each_wayfarers_fullness:
  fixes wayfarer blessedFull fullOnWay :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. wayfarer p \<longrightarrow> blessedFull p"
    "\<forall> p. wayfarer p \<longrightarrow> blessedFull p \<longrightarrow> fullOnWay p"
  shows "\<forall> p. wayfarer p \<longrightarrow> fullOnWay p"
  using assms by blast

lemma uniqueness_of_fullness_follows_from_unique_sonship_only_when_the_predicate_is_tied_to_that_sonship:
  fixes christ :: "'p"
    and onlyBegotten fullAsSon :: "'p \<Rightarrow> bool"
  assumes "fullAsSon christ"
    "\<forall> p. fullAsSon p \<longrightarrow> onlyBegotten p"
    "\<forall> p. onlyBegotten p \<longrightarrow> p = christ"
  shows "fullAsSon christ \<and> (\<forall> p. fullAsSon p \<longrightarrow> p = christ)"
  using assms by blast

lemma participating_in_the_common_good_of_glory_does_not_distribute_every_particular_prerogative_to_every_saint:
  fixes one another :: "'p"
    and common special :: "'g"
    and holds :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<forall> p. holds p common"
    "holds one special \<and> \<not> holds another special"
  shows "(holds one common \<and> holds another common) \<and> \<not> (\<forall> p q g. holds p g \<longrightarrow> holds q g)"
  using assms by blast

lemma johns_without_measure_entails_infinity_in_being_only_if_the_two_expressions_have_the_same_scope:
  fixes gift :: "'g"
    and withoutMeasure unboundedBeing finiteBeing :: "'g \<Rightarrow> bool"
  assumes "withoutMeasure gift"
    "\<forall> g. withoutMeasure g \<longrightarrow> unboundedBeing g"
    "\<forall> g. unboundedBeing g \<longrightarrow> \<not> finiteBeing g"
  shows "\<not> finiteBeing gift"
  using assms by blast

lemma worldwide_reach_entails_an_infinite_created_essence_only_if_both_transitions_from_effect_to_cause_are_granted:
  fixes universalReach limitlessPower infiniteEssence :: "bool"
  assumes "universalReach"
    "universalReach \<longrightarrow> limitlessPower"
    "limitlessPower \<longrightarrow> infiniteEssence"
  shows "infiniteEssence"
  using assms by blast

lemma gregorys_reading_of_job_excludes_an_equal_attainment_and_so_challenges_the_assumed_common_scale:
  fixes finiteInChrist commonScale attainable :: "bool"
  assumes "finiteInChrist \<longrightarrow> commonScale"
    "commonScale \<longrightarrow> attainable"
    "\<not> attainable"
  shows "\<not> finiteInChrist"
  using assms by blast

lemma wisdoms_number_weight_and_measure_establish_finitude_for_the_created_habit_in_the_soul:
  fixes habit :: "'g"
    and created measured finiteBeing :: "'g \<Rightarrow> bool"
  assumes "created habit"
    "\<forall> g. created g \<longrightarrow> measured g"
    "\<forall> g. measured g \<longrightarrow> finiteBeing g"
  shows "created habit \<and> finiteBeing habit"
  using assms by blast

lemma the_division_of_gifts_in_augustines_reading_of_measure_concerns_range_rather_than_a_numerical_size_of_the_habit:
  fixes christ other :: "'p"
    and wisdom knowledge :: "'g"
    and has :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<forall> g. has christ g"
    "has other wisdom \<and> \<not> has other knowledge"
  shows "(has christ wisdom \<and> has christ knowledge) \<and> (has other wisdom \<and> \<not> has other knowledge) \<and> other \<noteq> christ"
  using assms by blast

lemma the_unbounded_effect_can_have_the_person_as_principal_without_requiring_the_habit_itself_to_be_infinite_in_being:
  fixes word :: "'p"
    and grace :: "'g"
    and united :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and universalRange finiteBeing worldwideEffect :: "'g \<Rightarrow> bool"
  assumes "united grace word"
    "universalRange grace"
    "finiteBeing grace"
    "\<forall> g. united g word \<longrightarrow> universalRange g \<longrightarrow> worldwideEffect g"
  shows "worldwideEffect grace \<and> \<not> (\<forall> g. worldwideEffect g \<longrightarrow> \<not> finiteBeing g)"
  using assms by blast

lemma the_arithmetic_argument_for_growth_needs_the_next_quantity_to_be_an_admissible_degree_of_this_form:
  fixes current :: "'d"
    and larger :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and admissible :: "'d \<Rightarrow> bool"
  assumes "\<exists> d. larger d current"
    "\<forall> d. larger d current \<longrightarrow> admissible d"
  shows "\<exists> d. larger d current \<and> admissible d"
  using assms by blast

lemma unlimited_power_to_give_more_issues_in_an_increase_in_this_gift_only_with_identity_of_the_recipient_and_end:
  fixes current :: "'g"
    and greater canGive :: "'g \<Rightarrow> bool"
    and increases :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<exists> g. greater g \<and> canGive g"
    "\<forall> g. greater g \<longrightarrow> canGive g \<longrightarrow> increases g current"
  shows "\<exists> g. increases g current"
  using assms by blast

lemma the_report_of_growth_in_luke_requires_identifying_the_subject_of_growth_with_the_inward_habit:
  fixes early later :: "'t"
    and progress increaseOfHabit :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "progress early later"
    "\<forall> a b. progress a b \<longrightarrow> increaseOfHabit a b"
  shows "\<exists> a b. progress a b \<and> increaseOfHabit a b"
  using assms by blast

lemma fullness_relative_to_the_maximal_personal_end_excludes_a_greater_degree_only_under_the_correspondence_to_that_end:
  fixes unionEnd :: "'e"
    and current :: "'g"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and larger :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<forall> e. \<not> higher e unionEnd"
    "\<forall> g. larger g current \<longrightarrow> (\<exists> e. higher e unionEnd)"
  shows "\<not> (\<exists> g. larger g current)"
  using assms by blast

lemma divine_power_can_make_something_better_while_no_higher_end_remains_for_this_grace:
  fixes habit other :: "'x"
    and personalUnion :: "'e"
    and better :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and couldMake :: "'x \<Rightarrow> bool"
  assumes "couldMake other \<and> better other habit"
    "\<forall> e. \<not> higher e personalUnion"
  shows "(\<exists> x. couldMake x \<and> better x habit) \<and> \<not> (\<exists> e. higher e personalUnion)"
  using assms by blast

lemma identifying_the_two_gifts_numerically_would_preclude_explanatory_priority_between_them:
  fixes unionGrace habit :: "'g"
    and before :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "unionGrace = habit"
    "\<forall> g. \<not> before g g"
  shows "\<not> before unionGrace habit"
  using assms by blast

lemma the_disposition_objection_places_grace_before_union_if_it_is_an_antecedent_disposition_for_that_union:
  fixes habit union :: "'g"
    and prepares prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "prepares habit union"
    "\<forall> x y. prepares x y \<longrightarrow> prior x y"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "prior habit union \<and> \<not> prior union habit"
  using assms by blast

lemma priority_of_the_common_would_order_the_two_graces_only_under_a_single_rule_extending_across_their_kinds:
  fixes habit union :: "'g"
    and common proper :: "'g \<Rightarrow> bool"
    and prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "common habit"
    "proper union"
    "\<forall> x y. common x \<longrightarrow> proper y \<longrightarrow> prior x y"
  shows "prior habit union"
  using assms by blast

lemma the_sequence_in_isaiah_yields_explanatory_priority_only_with_an_interpretation_of_both_clauses_and_their_order:
  fixes first second :: "'c"
    and union habit :: "'g"
    and means :: "'c \<Rightarrow> 'g"
    and precedes :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "precedes first second"
    "means first = union"
    "means second = habit"
    "\<forall> x y. precedes x y \<longrightarrow> prior (means x) (means y)"
  shows "prior union habit"
  using assms by blast

lemma the_same_gratuitous_giver_can_effect_an_unmerited_christian_calling_and_an_unmerited_personal_union_without_identical_effects:
  fixes will :: "'g"
    and calling union :: "'e"
    and bestows :: "'g \<Rightarrow> 'e \<Rightarrow> bool"
    and merited :: "'e \<Rightarrow> bool"
  assumes "bestows will calling \<and> bestows will union"
    "\<forall> e. bestows will e \<longrightarrow> \<not> merited e"
    "calling \<noteq> union"
  shows "(\<not> merited calling \<and> \<not> merited union) \<and> \<not> (\<forall> e f. bestows will e \<longrightarrow> bestows will f \<longrightarrow> e = f)"
  using assms by blast

lemma the_habit_following_an_already_achieved_personal_union_cannot_be_its_prior_disposition_in_the_same_order:
  fixes personalEnd unionGrace habit :: "'g"
    and before :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<forall> x. \<not> before x x"
    "\<forall> x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    "unionGrace = personalEnd"
    "before personalEnd habit"
  shows "\<not> before unionGrace personalEnd \<and> \<not> before habit personalEnd"
  by (rule grace_as_term_and_as_consequence_cannot_mediate[where prior=before and union_grace=unionGrace and result=personalEnd and habit=habit]) (use assms in blast)+

lemma the_common_quality_can_depend_on_a_unique_principle_that_does_not_fall_with_it_under_one_genus:
  fixes habit union :: "'g"
    and common specific :: "'g \<Rightarrow> bool"
    and sourceOf prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "common habit"
    "specific union"
    "sourceOf union habit"
    "\<forall> x y. sourceOf x y \<longrightarrow> prior x y"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "prior union habit \<and> \<not> (\<forall> x y. common x \<longrightarrow> specific y \<longrightarrow> prior x y)"
  using assms by blast

end
