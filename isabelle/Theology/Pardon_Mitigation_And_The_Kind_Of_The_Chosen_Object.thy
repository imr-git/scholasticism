theory Pardon_Mitigation_And_The_Kind_Of_The_Chosen_Object
  imports Ends_Means_And_The_Two_Senses_Of_Repair
begin

lemma two_different_rankings_of_the_same_temporal_good_defeat_a_rule_fixing_the_persons_intention_from_the_material_thing_alone:
  fixes first second :: "'a"
    and thing :: "'g"
    and object :: "'a \<Rightarrow> 'g"
    and preferred :: "'a \<Rightarrow> bool"
  assumes "object first = thing \<and> object second = thing"
    "preferred first \<and> \<not> preferred second"
  shows "object first = object second \<and> \<not> (\<forall> a b. object a = object b \<longrightarrow> preferred a \<longrightarrow> preferred b)"
  using assms by metis

lemma deliberate_choice_of_an_object_whose_formal_description_opposes_charity_expresses_a_preference_over_charity:
  fixes option :: "'a"
    and chosen conflicts preferred graveKind :: "'a \<Rightarrow> bool"
  assumes "chosen option"
    "conflicts option"
    "\<forall> a. chosen a \<longrightarrow> conflicts a \<longrightarrow> preferred a"
    "\<forall> a. conflicts a \<longrightarrow> graveKind a"
  shows "preferred option \<and> graveKind option"
  using assms by blast

lemma an_explanation_by_malice_or_weakness_can_distinguish_causes_of_cases_with_the_same_object:
  fixes weakness malice :: "'a"
    and object :: "'a \<Rightarrow> 'o"
    and excusing :: "'a \<Rightarrow> bool"
  assumes "object weakness = object malice"
    "excusing weakness \<and> \<not> excusing malice"
  shows "(object weakness = object malice \<and> weakness \<noteq> malice) \<and> \<not> (\<forall> a b. object a = object b \<longrightarrow> excusing a \<longrightarrow> excusing b)"
  using assms by metis

lemma mitigation_from_ignorance_can_apply_to_a_particular_fault_without_removing_the_opposition_specifying_its_object:
  fixes fault :: "'a"
    and impaired mitigated opposed graveKind :: "'a \<Rightarrow> bool"
  assumes "impaired fault"
    "\<forall> a. impaired a \<longrightarrow> mitigated a"
    "opposed fault"
    "\<forall> a. opposed a \<longrightarrow> graveKind a"
  shows "(mitigated fault \<and> graveKind fault) \<and> \<not> (\<forall> a. mitigated a \<longrightarrow> \<not> graveKind a)"
  using assms by blast

lemma if_every_kind_has_a_sudden_instance_no_kind_is_exhausted_by_fully_deliberate_instances:
  fixes belongs :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
    and sudden deliberate :: "'a \<Rightarrow> bool"
  assumes "\<forall> k. \<exists> a. belongs a k \<and> sudden a"
    "\<forall> a. sudden a \<longrightarrow> \<not> deliberate a"
  shows "\<forall> k. \<not> (\<forall> a. belongs a k \<longrightarrow> deliberate a)"
  using assms by blast

lemma suddenness_limits_the_perfection_of_an_instance_without_excluding_a_deliberate_instance_of_its_kind:
  fixes first chosen :: "'a"
    and kind :: "'a \<Rightarrow> 'k"
    and deliberate full :: "'a \<Rightarrow> bool"
  assumes "kind first = kind chosen"
    "\<not> deliberate first"
    "\<forall> a. full a \<longrightarrow> deliberate a"
    "full chosen"
  shows "(kind first = kind chosen \<and> \<not> full first \<and> full chosen) \<and> first \<noteq> chosen"
  using assms by metis

lemma the_two_lists_in_caesariuss_sermon_supply_witnesses_on_both_sides_of_the_classification:
  fixes testimony excess :: "'a"
    and capital slight :: "'a \<Rightarrow> bool"
  assumes "capital testimony"
    "slight excess"
    "\<forall> a. slight a \<longrightarrow> \<not> capital a"
  shows "((\<exists> a. capital a) \<and> (\<exists> a. slight a)) \<and> testimony \<noteq> excess"
  using assms by metis

lemma a_light_object_can_be_chosen_for_a_grave_end_while_subsequent_pardon_classifies_the_outcome_of_an_earlier_grave_choice:
  fixes speech forgiven :: "'a"
    and lightByObject gravePurpose aversion receivedPardon graveByObject :: "'a \<Rightarrow> bool"
  assumes "lightByObject speech"
    "gravePurpose speech"
    "\<forall> a. gravePurpose a \<longrightarrow> aversion a"
    "receivedPardon forgiven"
    "graveByObject forgiven"
  shows "(\<exists> a. lightByObject a \<and> aversion a) \<and> (receivedPardon forgiven \<and> graveByObject forgiven) \<and> \<not> (\<forall> a. receivedPardon a \<longrightarrow> \<not> graveByObject a)"
proof -
 note e = an_end_can_give_a_light_act_a_grave_orientation[where lightByObject=lightByObject and forGraveEnd=gravePurpose and aversion=aversion and speech=speech, OF assms(1-3)]
 from e assms(4,5) show ?thesis by blast
qed

end
