theory Aquinas_WhyTheProcessionsDoNotMultiplySonsOrSpirits
  imports Aquinas_TheAgentThePowerAndTheNatureCommunicated
begin

lemma the_objectors_active_construal_of_the_sons_power_would_require_a_second_possible_son:
  fixes son :: "'person"
    and canBeget :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and possibleSon :: "'person \<Rightarrow> bool"
  assumes "\<exists> p. canBeget son p"
    "\<forall> x y. canBeget x y \<longrightarrow> possibleSon y"
    "\<forall> x. \<not> canBeget x x"
  shows "\<exists> p. possibleSon p \<and> p \<noteq> son"
  using assms by metis

lemma a_literal_possibility_reading_of_augustines_distinction_between_could_and_ought_conflicts_with_the_fixed_origins_of_all_three_persons:
  fixes father son spirit :: "'person"
    and mightBeget :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and couldBeSon isSon mutable :: "'person \<Rightarrow> bool"
    and fitting :: "bool"
  assumes "\<forall> p. mightBeget son p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
    "\<forall> p. \<not> mightBeget p father"
    "\<forall> p. \<not> mightBeget p p"
    "\<forall> p q. mightBeget p q \<longrightarrow> couldBeSon q"
    "\<not> isSon spirit"
    "\<forall> q. \<not> isSon q \<longrightarrow> couldBeSon q \<longrightarrow> mutable q"
    "\<not> mutable spirit"
  shows "\<not> (\<exists> p. mightBeget son p) \<and> \<not> ((\<exists> p. mightBeget son p) \<and> \<not> fitting)"
  using the_spirits_immutable_personal_origin_completes_the_objection_to_a_possible_offspring_of_the_son[where father=father and son=son and spirit=spirit and mightBeget=mightBeget and couldBeSon=couldBeSon and isSon=isSon and mutable=mutable and fitting=fitting] assms by blast

lemma transferring_every_human_fertility_pattern_to_the_greater_power_would_give_the_father_several_distinct_possible_offspring:
  fixes human father first second :: "'person"
    and canBeget :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and greater :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "canBeget human first \<and> canBeget human second \<and> first \<noteq> second"
    "greater father human"
    "\<forall> a b. greater a b \<longrightarrow> (\<exists> x y. canBeget b x \<and> canBeget b y \<and> x \<noteq> y) \<longrightarrow> (\<exists> x y. canBeget a x \<and> canBeget a y \<and> x \<noteq> y)"
  shows "\<exists> x y. canBeget father x \<and> canBeget father y \<and> x \<noteq> y"
  using assms by blast

lemma a_second_possible_son_would_be_an_actual_fourth_person_if_divine_possibility_in_this_case_coincides_with_actuality:
  fixes father son spirit :: "'person"
    and possibleSon actualSon :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. possibleSon p \<longrightarrow> actualSon p"
    "\<forall> p. actualSon p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
    "\<not> actualSon father \<and> \<not> actualSon spirit"
  shows "\<forall> p. possibleSon p \<longrightarrow> p = son"
  using assms by metis

lemma the_immateriality_of_a_subsisting_filiation_prevents_two_instances_of_its_one_species:
  fixes son :: "'person"
    and filiation :: "'person \<Rightarrow> 'kind"
    and isSon :: "'person \<Rightarrow> bool"
    and materialDifference :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "isSon son"
    "\<forall> p q. isSon p \<longrightarrow> isSon q \<longrightarrow> filiation p \<noteq> filiation q \<longrightarrow> materialDifference (filiation p) (filiation q)"
    "\<forall> p q. \<not> materialDifference (filiation p) (filiation q)"
    "\<forall> p q. isSon p \<longrightarrow> isSon q \<longrightarrow> filiation p = filiation q \<longrightarrow> p = q"
  shows "(\<forall> p. isSon p \<longrightarrow> p = son) \<and> \<not> (\<exists> p q. isSon p \<and> isSon q \<and> p \<noteq> q)"
  using assms by metis

lemma one_simple_act_of_knowing_and_one_of_loving_yield_one_person_as_word_and_one_as_love:
  fixes actOfKnowing actOfLoving :: "'kind"
    and asWord asLove :: "'person \<Rightarrow> bool"
    and wordTerm loveTerm :: "'kind \<Rightarrow> 'person"
  assumes "\<forall> p. asWord p \<longrightarrow> p = wordTerm actOfKnowing"
    "\<forall> p. asLove p \<longrightarrow> p = loveTerm actOfLoving"
  shows "(\<forall> p q. asWord p \<longrightarrow> asWord q \<longrightarrow> p = q) \<and> (\<forall> p q. asLove p \<longrightarrow> asLove q \<longrightarrow> p = q)"
  using assms by metis

lemma the_many_distinct_objects_expressed_do_not_supply_distinct_acts_from_which_additional_words_could_proceed:
  fixes father first second :: "'person"
    and divineAct :: "'kind"
    and actFor :: "'person \<Rightarrow> 'kind"
    and wordFor :: "'kind \<Rightarrow> 'kind"
  assumes "\<forall> p. actFor p = divineAct"
    "first \<noteq> second"
  shows "wordFor (actFor first) = wordFor (actFor second) \<and> \<not> (\<forall> p q. wordFor (actFor p) = wordFor (actFor q) \<longrightarrow> p = q)"
  using one_intellectual_act_can_represent_the_father_and_two_distinct_creatures_in_the_same_concept[where father=father and first=first and second=second and divineAct=divineAct and actFor=actFor and conceptOf=wordFor] assms by blast

lemma a_natural_origin_determinate_to_one_term_excludes_two_terms_under_that_same_mode_of_proceeding:
  fixes birth procession :: "'kind"
    and natural :: "'kind \<Rightarrow> bool"
    and proceedsBy :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and determinedTerm :: "'kind \<Rightarrow> 'person"
  assumes "natural birth \<and> natural procession"
    "\<forall> p a. natural a \<longrightarrow> proceedsBy p a \<longrightarrow> p = determinedTerm a"
  shows "(\<forall> p q. proceedsBy p birth \<longrightarrow> proceedsBy q birth \<longrightarrow> p = q) \<and> (\<forall> p q. proceedsBy p procession \<longrightarrow> proceedsBy q procession \<longrightarrow> p = q)"
  using assms by metis

lemma the_whole_filiation_of_the_perfect_son_leaves_no_unpossessed_constitutive_note_for_another_son:
  fixes perfectSon :: "'person"
    and son :: "'person \<Rightarrow> bool"
    and filialNote :: "'kind \<Rightarrow> bool"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> n. filialNote n \<longrightarrow> bears perfectSon n"
    "\<forall> p. son p \<longrightarrow> p \<noteq> perfectSon \<longrightarrow> (\<exists> n. filialNote n \<and> bears p n \<and> \<not> bears perfectSon n)"
  shows "\<not> (\<exists> p. son p \<and> p \<noteq> perfectSon)"
  using assms by blast

lemma the_active_passive_and_impersonal_readings_of_the_gerund_predicate_different_things_of_the_son:
  fixes father son :: "'person"
    and naturalPower :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and commonPower :: "'kind \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p. \<not> begets son p"
    "naturalPower father = naturalPower son"
    "commonPower (naturalPower father)"
  shows "(\<not> (\<exists> p. begets son p) \<and> (\<exists> p. begets p son)) \<and> commonPower (naturalPower son)"
  using assms by metis

lemma making_an_offspring_a_test_of_omnipotence_would_make_every_final_descendant_fail_the_same_test:
  fixes son :: "'person"
    and omnipotent terminal :: "'person \<Rightarrow> bool"
    and begets later :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "omnipotent son"
    "terminal son"
    "\<forall> p q. begets p q \<longrightarrow> later q p"
    "\<forall> p. terminal p \<longrightarrow> (\<forall> q. \<not> later q p)"
  shows "omnipotent son \<and> \<not> (\<forall> p. omnipotent p \<longrightarrow> (\<exists> q. begets p q))"
  using the_test_of_omnipotence_would_exclude_every_terminal_descendant[where omnipotent=omnipotent and terminal=terminal and begets=begets and later=later] assms by blast

lemma a_single_offspring_can_exhaust_the_immaterial_mode_of_generation_while_the_fathers_power_remains_undiminished:
  fixes father son :: "'person"
    and possibleSon :: "'person \<Rightarrow> bool"
    and fullPower weak :: "'person \<Rightarrow> bool"
  assumes "fullPower father"
    "\<forall> p. fullPower p \<longrightarrow> \<not> weak p"
    "\<forall> q. possibleSon q \<longrightarrow> q = son"
  shows "(\<not> weak father \<and> \<not> (\<exists> p q. possibleSon p \<and> possibleSon q \<and> p \<noteq> q)) \<and> \<not> ((\<forall> q. possibleSon q \<longrightarrow> q = son) \<longrightarrow> weak father)"
  using assms by metis

end
