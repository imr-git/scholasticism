theory Aquinas_OneRulerAndSeveralModesOfReceivingAnOrder
  imports Aquinas_TheCommonSourceOfLightAndTheChoiceOfAListener
begin

lemma the_best_order_under_one_ruler_does_not_require_every_city_to_observe_the_same_law:
  fixes first second :: "'city"
    and prince :: "'person"
    and ruler :: "'city \<Rightarrow> 'person"
    and statute :: "'city \<Rightarrow> 'law"
  assumes "ruler first = prince \<and> ruler second = prince"
    "statute first \<noteq> statute second"
  shows "ruler first = ruler second \<and> first \<noteq> second \<and> \<not> (\<forall> a b. ruler a = ruler b \<longrightarrow> statute a = statute b)"
  using assms by metis

lemma sharing_the_object_of_knowledge_and_the_rule_of_action_does_not_settle_how_different_knowers_receive_that_rule:
  fixes higher lower :: "'intellect"
    and object rule :: "'intellect \<Rightarrow> 'end"
    and manner :: "'intellect \<Rightarrow> 'mode"
  assumes "object higher = object lower \<and> rule higher = rule lower"
    "manner higher \<noteq> manner lower"
  shows "(object higher = object lower \<and> rule higher = rule lower) \<and> \<not> (\<forall> a b. object a = object b \<longrightarrow> rule a = rule b \<longrightarrow> manner a = manner b)"
  using assms by blast

lemma one_human_way_of_understanding_does_not_fix_the_number_of_modes_proper_to_angelic_intellects:
  fixes first second :: "'subject"
    and human angel :: "'subject \<Rightarrow> bool"
    and method :: "'subject \<Rightarrow> 'mode"
  assumes "\<forall> a b. human a \<longrightarrow> human b \<longrightarrow> method a = method b"
    "angel first \<and> angel second"
    "method first \<noteq> method second"
  shows "(\<forall> a b. human a \<longrightarrow> human b \<longrightarrow> method a = method b) \<and> \<not> (\<forall> a b. angel a \<longrightarrow> angel b \<longrightarrow> method a = method b)"
  using assms by blast

lemma three_distinct_angelic_arrangements_can_each_be_inhabited_while_every_angel_remains_under_one_divine_ruler:
  fixes upper middle lower :: "'angel"
    and rank :: "'angel \<Rightarrow> 'grade"
  assumes "rank upper \<noteq> rank middle \<and> rank upper \<noteq> rank lower \<and> rank middle \<noteq> rank lower"
  shows "(upper \<noteq> middle \<and> upper \<noteq> lower \<and> middle \<noteq> lower) \<and> \<not> (\<exists> g. \<forall> a. rank a = g)"
  using assms by metis

lemma human_symbolic_reception_and_angelic_intellectual_reception_can_belong_to_one_government_without_being_the_same_mode:
  fixes humans angels :: "'people"
    and god :: "'principle"
    and ruler mode :: "'people \<Rightarrow> 'principle"
  assumes "ruler humans = god"
    "ruler angels = god"
    "mode humans \<noteq> mode angels"
  shows "(ruler humans = ruler angels \<and> humans \<noteq> angels) \<and> \<not> (\<forall> a b. ruler a = ruler b \<longrightarrow> mode a = mode b)"
  using one_prince_can_govern_by_more_than_one_mode[where humans=humans and angels=angels and prince=ruler and mode=mode and god=god, OF assms] assms(3) by blast

lemma augustines_two_cities_group_angels_and_humans_by_their_end_so_that_difference_of_nature_does_not_double_the_number_of_cities:
  fixes faithfulHuman faithfulAngel fallen :: "'being"
    and nature :: "'being \<Rightarrow> 'kind"
    and city :: "'being \<Rightarrow> 'city"
    and adheres :: "'being \<Rightarrow> bool"
  assumes "nature faithfulHuman \<noteq> nature faithfulAngel \<and> nature fallen = nature faithfulAngel"
    "adheres faithfulHuman \<and> adheres faithfulAngel \<and> \<not> adheres fallen"
    "\<forall> a b. city a = city b \<longleftrightarrow> (adheres a \<longleftrightarrow> adheres b)"
  shows "(city faithfulHuman = city faithfulAngel \<and> nature faithfulHuman \<noteq> nature faithfulAngel) \<and> (nature fallen = nature faithfulAngel \<and> city fallen \<noteq> city faithfulAngel)"
  using assms by blast

lemma three_orders_of_explanation_can_concern_a_single_effect_through_the_first_cause_a_common_created_cause_and_the_particular_agent:
  fixes first common proper :: "'cause"
    and event :: "'effect"
    and accountsFor :: "'cause \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "accountsFor first event \<and> accountsFor common event \<and> accountsFor proper event"
    "first \<noteq> common \<and> first \<noteq> proper \<and> common \<noteq> proper"
  shows "(\<exists> e. accountsFor first e \<and> accountsFor common e \<and> accountsFor proper e) \<and> \<not> (\<forall> a b e. accountsFor a e \<longrightarrow> accountsFor b e \<longrightarrow> a = b)"
  using assms by blast

lemma an_order_of_personal_origin_is_compatible_with_equality_of_nature_and_the_absence_of_hierarchical_illumination_among_the_divine_persons:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and fromPerson birthOrder :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and priority :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and needsLight :: "'person \<Rightarrow> bool"
  assumes "fromPerson son father"
    "\<forall> a b. fromPerson a b \<longrightarrow> birthOrder b a"
    "nature son = nature father"
    "\<forall> k. \<not> priority k k"
    "\<not> needsLight son"
  shows "(birthOrder father son \<and> \<not> priority (nature father) (nature son)) \<and> \<not> (\<forall> a b. birthOrder a b \<longrightarrow> needsLight b)"
  using ordering_the_personal_terms_of_natural_origin_does_not_order_the_identical_nature_of_those_terms[where father=father and son=son and nature=nature and fromPerson=fromPerson and personOrder=birthOrder and natureOrder=priority, OF assms(1-4)] assms(5) by blast

lemma one_commander_can_account_for_the_best_unity_of_an_army_without_erasing_the_distinct_assignments_of_its_officers:
  fixes first second :: "'officer"
    and commander :: "'officer \<Rightarrow> 'officer"
    and task :: "'officer \<Rightarrow> 'task"
  assumes "commander first = commander second"
    "task first \<noteq> task second"
  shows "(commander first = commander second \<and> first \<noteq> second) \<and> \<not> (\<forall> x y. commander x = commander y \<longrightarrow> task x = task y)"
  using assms by metis

lemma the_common_vision_of_god_and_unequal_knowledge_of_his_works_support_different_classes_of_knowers:
  fixes higher lower :: "'angel"
    and god work :: "'object"
    and sees :: "'angel \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "\<forall> a. sees a god"
    "sees higher work \<and> \<not> sees lower work"
  shows "(sees higher god \<and> sees lower god) \<and> work \<noteq> god \<and> higher \<noteq> lower"
  using assms by metis

lemma a_common_species_can_explain_uniform_connatural_reception_among_humans_without_requiring_it_of_angels:
  fixes first second :: "'knower"
    and species :: "'knower \<Rightarrow> 'kind"
    and reception :: "'knower \<Rightarrow> 'mode"
  assumes "\<forall> a b. species a = species b \<longrightarrow> reception a = reception b"
    "reception first \<noteq> reception second"
  shows "species first \<noteq> species second \<and> \<not> (\<forall> a b. reception a = reception b)"
  using assms by blast

end
