theory The_Habit_Of_Principles_And_The_Many_Precepts_Of_One_Practical_Reason
  imports Moral_Natural_Law Aquinas_IntellectualFaculty Created_Necessity_Natural_Agency_And_Willing_Obedience
begin

lemma eliminating_power_and_passion_leaves_habit_only_within_aristotles_threefold_classification:
  fixes law :: "'x"
    and power habit passion :: "'x \<Rightarrow> bool"
  assumes "power law \<or> habit law \<or> passion law"
    "\<not> power law \<and> \<not> passion law"
  shows "habit law"
  using assms by blast

lemma an_object_known_in_the_soul_tests_the_extension_of_aristotles_list_of_principles_to_everything_in_the_soul:
  fixes content :: "'x"
    and inSoul power habit passion actPrinciple :: "'x \<Rightarrow> bool"
  assumes "inSoul content"
    "\<not> actPrinciple content"
    "\<forall> x. power x \<or> habit x \<or> passion x \<longrightarrow> actPrinciple x"
  shows "(inSoul content \<and> \<not> (power content \<or> habit content \<or> passion content)) \<and> \<not> (\<forall> x. inSoul x \<longrightarrow> actPrinciple x)"
  using assms by blast

lemma identifying_the_law_of_the_mind_with_the_habit_that_bears_it_would_transfer_habit_to_the_precept:
  fixes synderesis naturalLaw :: "'x"
    and habit :: "'x \<Rightarrow> bool"
  assumes "habit synderesis"
    "synderesis = naturalLaw"
  shows "habit naturalLaw"
  using assms by metis

lemma synderesis_can_be_a_habit_of_first_practical_principles_while_its_precept_is_distinct_from_the_habit_that_holds_it:
  fixes synderesis precept :: "'e"
    and graspedBy :: "'e \<Rightarrow> 'e"
    and naturalHabit power :: "'e \<Rightarrow> bool"
    and retainedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "graspedBy precept = synderesis"
    "naturalHabit (graspedBy precept)"
    "\<forall> h. naturalHabit h \<longrightarrow> \<not> power h"
    "retainedBy precept synderesis"
    "\<forall> x. \<not> retainedBy x x"
  shows "(naturalHabit synderesis \<and> \<not> power synderesis) \<and> retainedBy precept synderesis \<and> precept \<noteq> synderesis"
proof -
  note habit = synderesis_is_the_habit_of_practical_first_principles[where synderesis=synderesis and firstPractical=precept and graspedBy=graspedBy and naturalHabit=naturalHabit and power=power, OF assms(1-3)]
  note contents = a_precept_held_habitually_differs_from_the_habit[where precept=precept and habit=synderesis and retainedBy=retainedBy, OF assms(4,5)]
  from habit contents assms(4) show ?thesis by blast
qed

lemma continued_possession_during_an_interval_without_attention_excludes_identification_with_a_continuous_act_of_thought:
  fixes interval :: "'t"
    and present considered :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. present t"
    "\<not> considered interval"
  shows "\<not> (\<forall> t. present t \<longrightarrow> considered t)"
  using assms by blast

lemma the_observation_about_inattention_establishes_habitual_retention_without_identifying_the_retained_content_with_its_disposition:
  fixes law habit :: "'x"
    and retainedBy :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and considered :: "'x \<Rightarrow> bool"
  assumes "retainedBy law habit"
    "\<not> considered law"
    "\<forall> x. \<not> retainedBy x x"
  shows "(retainedBy law habit \<and> \<not> considered law) \<and> law \<noteq> habit"
proof -
  note contents = a_precept_held_habitually_differs_from_the_habit[where precept=law and habit=habit and retainedBy=retainedBy, OF assms(1,3)]
  from contents assms(1,2) show ?thesis by blast
qed

lemma the_counterauthority_excludes_a_habit_if_its_presence_always_implies_an_immediately_exercisable_capacity:
  fixes child :: "'p"
    and hasLaw presentlyAble :: "'p \<Rightarrow> bool"
  assumes "hasLaw child \<and> \<not> presentlyAble child"
  shows "\<not> (\<forall> p. hasLaw p \<longrightarrow> presentlyAble p)"
  using assms by blast

lemma a_sleepers_knowledge_and_a_childs_possession_of_a_principle_distinguish_having_a_habit_from_current_exercise:
  fixes sleeper child :: "'p"
    and hasHabit impeded exercises :: "'p \<Rightarrow> bool"
  assumes "hasHabit sleeper \<and> impeded sleeper"
    "hasHabit child \<and> impeded child"
    "\<forall> p. exercises p \<longrightarrow> \<not> impeded p"
  shows "(hasHabit sleeper \<and> \<not> exercises sleeper) \<and> (hasHabit child \<and> \<not> exercises child) \<and> \<not> (\<forall> p. hasHabit p \<longrightarrow> exercises p)"
  using assms by blast

lemma distinct_precepts_would_imply_distinct_laws_if_the_map_from_precepts_to_their_law_were_injective:
  fixes first second :: "'p"
    and lawOf :: "'p \<Rightarrow> 'l"
  assumes "first \<noteq> second"
    "\<forall> p q. lawOf p = lawOf q \<longrightarrow> p = q"
  shows "lawOf first \<noteq> lawOf second"
  using assms by blast

lemma two_practical_precepts_can_be_distinct_while_sharing_one_law_through_their_reference_to_the_first_precept:
  fixes first second root :: "'p"
    and lawOf :: "'p \<Rightarrow> 'l"
    and foundedOn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "foundedOn first root \<and> foundedOn second root"
    "\<forall> p r. foundedOn p r \<longrightarrow> lawOf p = lawOf r"
  shows "(first \<noteq> second \<and> lawOf first = lawOf second) \<and> \<not> (\<forall> p q. lawOf p = lawOf q \<longrightarrow> p = q)"
  using assms by metis

lemma counting_every_inclination_of_a_part_as_an_immediate_natural_precept_would_admit_an_unregulated_appetite:
  fixes desire :: "'i"
    and belongsToPart regulated suppliesPrecept :: "'i \<Rightarrow> bool"
  assumes "belongsToPart desire \<and> \<not> regulated desire"
    "\<forall> i. belongsToPart i \<longrightarrow> suppliesPrecept i"
  shows "\<exists> i. suppliesPrecept i \<and> \<not> regulated i"
  using assms by blast

lemma the_appetites_enter_the_account_of_natural_precepts_through_rational_regulation_which_filters_their_diverse_objects:
  fixes ordered unruled :: "'i"
    and appetite regulated admitted sharesRoot :: "'i \<Rightarrow> bool"
  assumes "appetite ordered \<and> regulated ordered \<and> appetite unruled \<and> \<not> regulated unruled"
    "\<forall> i. admitted i \<longleftrightarrow> appetite i \<and> regulated i"
    "\<forall> i. admitted i \<longrightarrow> sharesRoot i"
  shows "(admitted ordered \<and> sharesRoot ordered) \<and> \<not> admitted unruled \<and> \<not> (\<forall> i. appetite i \<longrightarrow> admitted i)"
  using assms by blast

lemma a_single_rational_power_yields_one_precept_only_if_a_power_cannot_direct_more_than_one_content:
  fixes first second :: "'p"
    and reason :: "'r"
    and directedBy :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "directedBy first reason \<and> directedBy second reason"
    "\<forall> p q r. directedBy p r \<longrightarrow> directedBy q r \<longrightarrow> p = q"
  shows "first = second"
  using assms by blast

lemma one_reason_can_direct_more_than_one_human_matter_by_extending_to_each_matter_that_can_be_rationally_regulated:
  fixes first second :: "'p"
    and reason :: "'r"
    and regulable :: "'p \<Rightarrow> bool"
    and directedBy :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "regulable first \<and> regulable second"
    "\<forall> p. regulable p \<longrightarrow> directedBy p reason"
  shows "(directedBy first reason \<and> directedBy second reason) \<and> \<not> (\<forall> p q. directedBy p reason \<longrightarrow> directedBy q reason \<longrightarrow> p = q)"
  using assms by blast

lemma the_plurality_of_speculative_first_principles_supports_practical_plurality_through_the_stated_analogy:
  fixes first second :: "'s"
    and practicalCounterpart :: "'s \<Rightarrow> 'p"
    and anAxiom :: "'s \<Rightarrow> bool"
    and precept :: "'p \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "anAxiom first \<and> anAxiom second"
    "\<forall> s. anAxiom s \<longrightarrow> precept (practicalCounterpart s)"
    "practicalCounterpart first = practicalCounterpart second \<longrightarrow> first = second"
  shows "\<exists> p q. precept p \<and> precept q \<and> p \<noteq> q"
  using assms by blast

lemma a_temperate_act_ordered_to_a_private_good_would_escape_law_if_a_private_good_excluded_every_common_good:
  fixes deed :: "'a"
    and virtuous privatelyGood commonEnd legal :: "'a \<Rightarrow> bool"
  assumes "virtuous deed \<and> privatelyGood deed"
    "\<forall> a. privatelyGood a \<longrightarrow> \<not> commonEnd a"
    "\<forall> a. legal a \<longrightarrow> commonEnd a"
  shows "\<not> (\<forall> a. virtuous a \<longrightarrow> legal a)"
  using assms by blast

lemma the_natural_appetites_governed_by_temperance_can_concern_both_an_individual_good_and_a_good_common_to_nature:
  fixes deed :: "'a"
    and privateBenefit preservesLife commonNaturalGood :: "'a \<Rightarrow> bool"
  assumes "privateBenefit deed \<and> preservesLife deed"
    "\<forall> a. preservesLife a \<longrightarrow> commonNaturalGood a"
  shows "(privateBenefit deed \<and> commonNaturalGood deed) \<and> \<not> (\<forall> a. privateBenefit a \<longrightarrow> \<not> commonNaturalGood a)"
  using assms by blast

lemma identifying_every_violation_of_natural_reason_with_the_special_class_called_against_nature_would_collapse_a_distinction_in_usage:
  fixes fault :: "'a"
    and opposesVirtue technicalVice :: "'a \<Rightarrow> bool"
  assumes "opposesVirtue fault \<and> \<not> technicalVice fault"
  shows "\<not> (\<forall> a. opposesVirtue a \<longrightarrow> technicalVice a)"
  using assms by blast

lemma contrariety_to_reason_has_a_wider_scope_than_a_designation_grounded_in_nature_shared_with_other_animals:
  fixes fault :: "'a"
    and contraryToReason broadlyUnnatural opposedToSharedNature speciallyNamed :: "'a \<Rightarrow> bool"
  assumes "contraryToReason fault \<and> \<not> opposedToSharedNature fault"
    "\<forall> a. contraryToReason a \<longrightarrow> broadlyUnnatural a"
    "\<forall> a. speciallyNamed a \<longrightarrow> opposedToSharedNature a"
  shows "(broadlyUnnatural fault \<and> \<not> speciallyNamed fault) \<and> \<not> (\<forall> a. broadlyUnnatural a \<longrightarrow> speciallyNamed a)"
  using assms by blast

lemma opposite_verdicts_for_two_persons_challenge_a_natural_precept_only_if_every_act_in_its_specific_form_has_uniform_fitness:
  fixes first second :: "'p"
    and practice :: "'a"
    and goodFor :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "goodFor practice first \<and> \<not> goodFor practice second"
  shows "\<not> (\<forall> a p q. goodFor a p \<longrightarrow> goodFor a q)"
  using assms by blast

lemma one_general_standard_of_proportion_can_classify_a_specific_practice_differently_for_two_subjects:
  fixes first second :: "'p"
    and practice :: "'a"
    and proportionate goodFor :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "proportionate practice first \<and> \<not> proportionate practice second"
    "\<forall> p. goodFor practice p \<longleftrightarrow> proportionate practice p"
  shows "(goodFor practice first \<and> \<not> goodFor practice second) \<and> first \<noteq> second"
  using assms by metis

lemma the_damascenes_natural_virtues_support_the_natural_direction_of_acts_specifically_as_expressions_of_virtue:
  fixes virtue :: "'v"
    and deed :: "'a"
    and natural :: "'v \<Rightarrow> bool"
    and exercises :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and naturallyDirected :: "'a \<Rightarrow> bool"
  assumes "natural virtue"
    "exercises deed virtue"
    "\<forall> a v. exercises a v \<longrightarrow> natural v \<longrightarrow> naturallyDirected a"
  shows "naturallyDirected deed"
  using assms by blast

end
