theory Aquinas_TheEndsOfGenerationAndTheTwoSensesOfSubjection
  imports Aquinas_ThePluralInvitationTheBreathAndTheFiveRepliesOnGenesis
begin

lemma what_is_unintended_by_a_particular_generator_can_still_be_required_for_the_continuance_of_the_species:
  fixes outcome :: "'outcome"
    and particularAim needed priorProvision :: "'outcome \<Rightarrow> bool"
  assumes "\<not> particularAim outcome"
    "needed outcome"
    "\<forall> x. needed x \<longrightarrow> priorProvision x"
  shows "(priorProvision outcome \<and> \<not> particularAim outcome) \<and> \<not> (\<forall> x. \<not> particularAim x \<longrightarrow> \<not> priorProvision x)"
  using assms by blast

lemma the_rank_of_an_agent_relative_to_its_material_does_not_establish_a_difference_in_the_worth_of_two_persons:
  fixes first second :: "'person"
    and operational personal :: "'person \<Rightarrow> nat"
  assumes "operational first < operational second"
    "personal first = personal second"
  shows "\<not> (\<forall> x y. operational x < operational y \<longrightarrow> personal x < personal y)"
  using assms by (metis less_irrefl)

lemma foreseeing_one_misuse_of_a_created_good_does_not_make_every_course_in_which_it_is_available_a_misuse:
  fixes misuse faithful :: "'course"
    and available takenBadly :: "'course \<Rightarrow> bool"
  assumes "available misuse \<and> takenBadly misuse"
    "available faithful \<and> \<not> takenBadly faithful"
  shows "misuse \<noteq> faithful \<and> \<not> (\<forall> c. available c \<longrightarrow> takenBadly c)"
  using assms by blast

lemma providing_a_suitable_helper_excludes_a_condition_in_which_the_first_human_remains_alone:
  fixes adam :: "'person"
    and corresponding :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and alone :: "'person \<Rightarrow> bool"
  assumes "\<exists> p. corresponding p adam"
    "\<forall> x. alone x \<longrightarrow> (\<forall> p. \<not> corresponding p x)"
  shows "\<not> alone adam \<and> (\<exists> p. corresponding p adam)"
  using assms by blast

lemma two_distinct_contributors_to_generation_can_share_that_task_while_each_still_has_an_operation_outside_it:
  fixes man woman :: "'person"
    and generation understanding :: "'task"
    and contributes :: "'person \<Rightarrow> 'task \<Rightarrow> bool"
    and shared :: "'task \<Rightarrow> bool"
  assumes "contributes man generation"
    "contributes woman generation"
    "man \<noteq> woman"
    "\<forall> t x y. contributes x t \<longrightarrow> contributes y t \<longrightarrow> x \<noteq> y \<longrightarrow> shared t"
    "contributes woman understanding"
    "understanding \<noteq> generation"
  shows "shared generation \<and> (\<exists> t. contributes woman t \<and> t \<noteq> generation) \<and> \<not> (\<forall> t. contributes woman t \<longrightarrow> t = generation)"
  using generation_as_a_shared_task_in_the_genesis_reading[where man=man and woman=woman and generation=generation and contributes=contributes and sharedTask=shared, OF assms(1-4)] assms(5,6) by blast

lemma union_of_reproductive_powers_in_the_act_need_not_be_permanent_union_in_one_individual:
  fixes plant coupled externalSource :: "'example"
    and mating apart :: "'time"
    and joined :: "'example \<Rightarrow> 'time \<Rightarrow> bool"
  assumes "\<forall> t. joined plant t"
    "joined coupled mating \<and> \<not> joined coupled apart"
    "\<forall> t. \<not> joined externalSource t"
  shows "(plant \<noteq> coupled \<and> coupled \<noteq> externalSource) \<and> mating \<noteq> apart \<and> \<not> (\<forall> x t. joined x t \<longrightarrow> (\<forall> s. joined x s))"
  using assms by metis

lemma outperforming_a_spouse_on_a_household_task_does_not_determine_the_comparison_with_every_other_possible_helper:
  fixes wife husband other :: "'person"
    and ability :: "'person \<Rightarrow> nat"
  assumes "ability husband < ability wife"
    "ability wife < ability other"
  shows "(ability husband < ability wife \<and> wife \<noteq> other) \<and> \<not> (\<forall> p. ability p \<le> ability wife)"
  using assms by (metis less_irrefl not_less)

lemma the_end_of_the_species_and_the_goal_attributed_to_an_individual_generator_can_differ_under_a_single_divine_order:
  fixes male female :: "'outcome"
    and individualAim speciesAim divinelyIntended :: "'outcome \<Rightarrow> bool"
  assumes "individualAim male \<and> \<not> individualAim female"
    "speciesAim male \<and> speciesAim female"
    "\<forall> x. speciesAim x \<longrightarrow> divinelyIntended x"
  shows "(divinelyIntended male \<and> divinelyIntended female) \<and> male \<noteq> female \<and> \<not> (\<forall> x. divinelyIntended x \<longrightarrow> individualAim x)"
  using assms by blast

lemma an_office_serving_the_subjects_good_does_not_meet_the_replies_criterion_for_servile_subjection:
  fixes civil :: "'office"
    and common guides servile privateOnly :: "'office \<Rightarrow> bool"
  assumes "guides civil"
    "common civil"
    "\<forall> x. common x \<longrightarrow> \<not> privateOnly x"
    "\<forall> x. servile x \<longrightarrow> privateOnly x"
  shows "(guides civil \<and> \<not> servile civil) \<and> \<not> (\<forall> x. guides x \<longrightarrow> servile x)"
  using government_for_a_common_good_need_not_be_servitude[where office=civil and aimsAtCommonGood=common and guidesMany=guides and servile=servile and seeksOnlyPrivateAdvantage=privateOnly, OF assms] by blast

lemma removing_every_good_that_can_be_misused_can_also_remove_a_condition_needed_for_the_common_good:
  fixes gift :: "'good"
    and occasion needed retained :: "'good \<Rightarrow> bool"
    and wholeIntact :: "bool"
  assumes "occasion gift"
    "needed gift"
    "wholeIntact \<longrightarrow> (\<forall> g. needed g \<longrightarrow> retained g)"
  shows "(\<forall> g. occasion g \<longrightarrow> \<not> retained g) \<longrightarrow> \<not> wholeIntact"
  using assms by blast

end
