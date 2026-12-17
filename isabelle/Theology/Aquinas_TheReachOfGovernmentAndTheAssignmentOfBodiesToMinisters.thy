theory Aquinas_TheReachOfGovernmentAndTheAssignmentOfBodiesToMinisters
  imports Aquinas_DelegatedGovernmentAndTheTwoEndsOfASingleDisclosure
begin

lemma a_body_with_a_fixed_mode_of_acting_may_still_require_an_external_cause_to_exercise_its_power:
  fixes rest motion :: "'stage"
    and fixed moved acts :: "'stage \<Rightarrow> bool"
  assumes "fixed rest \<and> fixed motion"
    "\<not> moved rest"
    "acts motion"
    "\<forall> t. acts t \<longrightarrow> moved t"
  shows "(fixed rest \<and> \<not> acts rest) \<and> (fixed motion \<and> acts motion) \<and> rest \<noteq> motion"
  using assms by metis

lemma an_intermediate_bodily_governor_excludes_a_spiritual_governor_only_if_higher_government_cannot_reach_through_it:
  fixes spirit heaven lower :: "'being"
    and directs :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "directs heaven lower"
    "directs spirit heaven"
    "spirit \<noteq> heaven"
    "\<forall> a b c. directs a b \<longrightarrow> directs b c \<longrightarrow> directs a c"
  shows "(directs spirit lower \<and> directs heaven lower) \<and> \<not> (\<forall> x y. directs x lower \<longrightarrow> directs y lower \<longrightarrow> x = y)"
  using assms by blast

lemma two_species_can_share_the_same_general_office_so_counting_the_species_need_not_count_the_orders:
  fixes plant animal :: "'species"
    and generalOffice :: "'species \<Rightarrow> 'office"
  assumes "plant \<noteq> animal"
    "generalOffice plant = generalOffice animal"
  shows "(\<exists> a b. a \<noteq> b \<and> generalOffice a = generalOffice b) \<and> \<not> (\<forall> a b. generalOffice a = generalOffice b \<longrightarrow> a = b)"
  using the_number_of_subordinate_ranks_does_not_determine_the_number_of_the_arrangements_that_contain_them[where first=plant and second=animal and society=generalOffice, OF assms] .

lemma augustines_subordination_of_irrational_to_rational_life_supplies_the_step_between_body_and_rational_government:
  fixes body alive rational :: "'being \<Rightarrow> bool"
    and directs :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "\<forall> x. body x \<longrightarrow> (\<exists> y. alive y \<and> directs y x)"
    "\<forall> y. alive y \<longrightarrow> \<not> rational y \<longrightarrow> (\<exists> z. rational z \<and> directs z y)"
    "\<forall> a b c. directs a b \<longrightarrow> directs b c \<longrightarrow> directs a c"
  shows "\<forall> x. body x \<longrightarrow> (\<exists> z. rational z \<and> directs z x)"
  using assms by metis

lemma the_builders_moving_visible_stones_through_an_invisible_soul_does_not_make_the_soul_an_angel:
  fixes soul :: "'agent"
    and building :: "'work"
    and invisible angel :: "'agent \<Rightarrow> bool"
    and enables :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
  assumes "invisible soul \<and> \<not> angel soul"
    "enables soul building"
  shows "(\<exists> a. invisible a \<and> enables a building) \<and> \<not> (\<forall> a. invisible a \<longrightarrow> enables a building \<longrightarrow> angel a)"
  using assms by blast

lemma the_particular_bodily_power_falls_under_a_wider_intellectual_power_on_the_stated_rule_of_government:
  fixes body spirit :: "'power"
    and tied active :: "'power \<Rightarrow> bool"
    and wider directs :: "'power \<Rightarrow> 'power \<Rightarrow> bool"
  assumes "tied body"
    "\<forall> x. tied x \<longrightarrow> wider spirit x"
    "\<forall> a b. wider a b \<longrightarrow> directs a b"
    "\<forall> x. \<not> wider x x"
    "active body"
  shows "(directs spirit body \<and> active body) \<and> spirit \<noteq> body"
  using particular_bodily_powers_fall_under_a_more_universal_order[where bodilyPower=body and spiritualPower=spirit and moreUniversal=wider and directs=directs and tiedToMatter=tied, OF assms(1-3)] assms by metis

lemma determination_of_the_bodys_manner_of_action_leaves_the_initiation_of_its_exercise_to_be_accounted_for:
  fixes exercise :: "'act"
    and fixed enacted moved :: "'act \<Rightarrow> bool"
    and hasSpiritualSource :: "'act \<Rightarrow> bool"
  assumes "fixed exercise \<and> enacted exercise"
    "\<forall> x. enacted x \<longrightarrow> moved x"
    "\<forall> x. moved x \<longrightarrow> hasSpiritualSource x"
  shows "(fixed exercise \<and> moved exercise \<and> hasSpiritualSource exercise) \<and> \<not> (\<forall> x. fixed x \<longrightarrow> \<not> moved x)"
  using assms by blast

lemma a_lower_event_outside_the_adequacy_of_celestial_motions_requires_an_additional_cause_on_the_proposed_exhaustion_of_causes:
  fixes extraordinary :: "'event"
    and occurs lower naturalMotion immediate :: "'event \<Rightarrow> bool"
  assumes "occurs extraordinary \<and> lower extraordinary"
    "\<not> naturalMotion extraordinary"
    "\<forall> e. occurs e \<longrightarrow> lower e \<longrightarrow> naturalMotion e \<or> immediate e"
  shows "(immediate extraordinary \<and> \<not> naturalMotion extraordinary) \<and> \<not> (\<forall> e. occurs e \<longrightarrow> lower e \<longrightarrow> naturalMotion e)"
  using assms by blast

lemma distinct_immaterial_exemplars_and_one_agent_intellect_assign_different_numbers_of_immediate_governors_to_the_same_two_kinds:
  fixes animal plant :: "'body"
    and animalModel plantModel intellect :: "'agent"
    and platonic avicennian aristotelian :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "platonic animalModel animal \<and> platonic plantModel plant"
    "animalModel \<noteq> plantModel"
    "\<forall> a x. avicennian a x \<longleftrightarrow> a = intellect"
    "\<forall> a. \<not> aristotelian a plant"
  shows "(avicennian intellect animal \<and> avicennian intellect plant) \<and> (\<exists> a b. platonic a animal \<and> platonic b plant \<and> a \<noteq> b) \<and> \<not> aristotelian intellect plant"
  using assms by blast

lemma each_visible_subject_having_a_governor_does_not_assign_a_distinct_governor_to_every_species:
  fixes animal plant :: "'body"
    and officer :: "'spirit"
    and charge :: "'spirit \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "animal \<noteq> plant"
    "charge officer animal \<and> charge officer plant"
    "\<forall> x. \<exists> a. charge a x"
  shows "(\<forall> x. \<exists> a. charge a x) \<and> \<not> (\<forall> a x y. charge a x \<longrightarrow> charge a y \<longrightarrow> x = y)"
  using assms by blast

lemma a_distribution_by_general_charge_does_not_assign_each_angel_a_natural_incapacity_for_the_other_bodily_kind:
  fixes gardener :: "'agent"
    and plant animal :: "'body"
    and capable assigned :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "\<forall> x. capable gardener x"
    "assigned gardener plant \<and> \<not> assigned gardener animal"
  shows "(capable gardener animal \<and> \<not> assigned gardener animal) \<and> plant \<noteq> animal \<and> \<not> (\<forall> a x. capable a x \<longrightarrow> assigned a x)"
  using assms by metis

end
