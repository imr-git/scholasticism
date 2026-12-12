theory Aquinas_SeeingABodyAtADistanceAndRecognizingSocrates
  imports Aquinas_TheObjectOfScienceTheTasteOfHoneyAndTheWordFormedWithin
begin

lemma the_nonreciprocal_implication_from_human_to_animal_orders_predicates_without_settling_the_order_of_discovery:
  fixes horse :: "'being"
    and human animal :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. human x \<longrightarrow> animal x"
    "animal horse \<and> \<not> human horse"
  shows "(\<forall> x. human x \<longrightarrow> animal x) \<and> \<not> (\<forall> x. animal x \<longrightarrow> human x) \<and> (\<exists> x. animal x \<and> \<not> human x)"
  using assms by blast

lemma calling_animal_simpler_as_a_definition_does_not_conflict_with_its_including_more_kinds:
  fixes person horse :: "'being"
    and animal rational :: "'being \<Rightarrow> bool"
  assumes "animal person \<and> rational person"
    "animal horse \<and> \<not> rational horse"
  shows "(\<exists> x. animal x \<and> rational x) \<and> (\<exists> x. animal x \<and> \<not> (animal x \<and> rational x)) \<and> \<not> (\<forall> x. animal x \<longrightarrow> rational x)"
  using assms by blast

lemma recognizing_a_person_before_knowing_the_definition_does_not_show_that_one_first_learned_every_defining_term_at_that_later_time:
  fixes early late :: "'stage"
    and knowsAnimal recognizesHuman knowsRole :: "'stage \<Rightarrow> bool"
  assumes "knowsAnimal early \<and> recognizesHuman early \<and> \<not> knowsRole early"
    "knowsRole late"
  shows "(knowsAnimal early \<and> \<not> knowsRole early) \<and> early \<noteq> late \<and> \<not> (\<forall> s. recognizesHuman s \<longrightarrow> knowsRole s)"
  using assms by blast

lemma reasoning_from_a_known_effect_to_a_cause_does_not_reverse_every_relation_between_principle_and_knowledge:
  fixes ascent prediction :: "'example"
    and causeLearned effectLearned :: "'example \<Rightarrow> nat"
  assumes "effectLearned ascent < causeLearned ascent"
    "causeLearned prediction < effectLearned prediction"
  shows "\<not> (\<forall> x. effectLearned x \<le> causeLearned x) \<and> ascent \<noteq> prediction"
  using assms by (metis leD less_asym)

lemma the_childs_first_general_name_for_men_does_not_single_out_its_own_father:
  fixes father stranger :: "'person"
    and calledFather isOwnFather :: "'person \<Rightarrow> bool"
  assumes "calledFather father \<and> calledFather stranger"
    "isOwnFather father \<and> \<not> isOwnFather stranger"
  shows "(\<exists> x. calledFather x \<and> \<not> isOwnFather x) \<and> father \<noteq> stranger \<and> \<not> (\<forall> x. calledFather x \<longrightarrow> isOwnFather x)"
  using assms by blast

lemma perceiving_this_individual_before_forming_a_universal_judgment_is_compatible_with_grasping_the_broader_genus_before_its_differences:
  fixes particular generic specific :: "'stage"
    and atTime :: "'stage \<Rightarrow> nat"
  assumes "atTime particular < atTime generic"
    "atTime generic < atTime specific"
  shows "atTime particular < atTime specific \<and> \<not> (atTime specific \<le> atTime generic) \<and> particular \<noteq> specific"
  using assms by (metis less_trans leD less_irrefl)

lemma a_distant_view_can_identify_body_then_animal_then_human_without_yet_identifying_socrates:
  fixes body animal human socrates :: "'recognition"
    and broader earlier :: "'recognition \<Rightarrow> 'recognition \<Rightarrow> bool"
  assumes "broader body animal"
    "broader animal human"
    "broader human socrates"
    "\<forall> x y. broader x y \<longrightarrow> earlier x y"
    "\<forall> x y z. earlier x y \<longrightarrow> earlier y z \<longrightarrow> earlier x z"
  shows "(earlier body human \<and> earlier human socrates) \<and> earlier body socrates"
  proof -
  note h = indistinct_grasp_of_a_kind_precedes_distinct_understanding[where living=body and animal=animal and human=human and isBroader=broader and earlier=earlier, OF assms(1,2,4,5)]
  show ?thesis using h assms by blast
qed

lemma knowing_the_genus_before_discriminating_its_species_is_an_actual_grasp_which_remains_in_potentiality_to_a_difference:
  fixes human lion stone :: "'individual"
    and animal rational :: "'individual \<Rightarrow> bool"
  assumes "animal human \<and> animal lion"
    "\<not> animal stone"
    "rational human \<and> \<not> rational lion"
  shows "(\<exists> x y. animal x \<and> animal y \<and> rational x \<and> \<not> rational y) \<and> \<not> (\<forall> x. animal x) \<and> \<not> (\<forall> x. animal x \<longrightarrow> rational x)"
  using assms by blast

lemma the_order_toward_the_generated_species_and_the_earlier_appearance_of_generic_features_can_run_in_opposite_directions:
  fixes general complete :: "'stage"
    and formation :: "'stage \<Rightarrow> nat"
    and perfection :: "'stage \<Rightarrow> nat"
  assumes "formation general < formation complete"
    "perfection general < perfection complete"
  shows "general \<noteq> complete \<and> \<not> (\<forall> x y. formation x < formation y \<longrightarrow> perfection y \<le> perfection x)"
  using assms by (metis leD less_irrefl)

lemma animal_is_a_whole_in_its_range_of_subjects_and_a_part_in_the_account_of_rational_animal:
  fixes man horse :: "'being"
    and animal rational human :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. human x \<longleftrightarrow> animal x \<and> rational x"
    "human man \<and> animal horse \<and> \<not> rational horse"
  shows "(\<forall> x. human x \<longrightarrow> animal x) \<and> (\<exists> x. animal x \<and> \<not> human x) \<and> (animal man \<and> rational man)"
  using assms by blast

lemma knowing_stones_on_their_own_and_knowing_them_as_parts_of_this_house_have_different_prerequisites:
  fixes quarry houseBuilt :: "'stage"
    and knowsStone knowsHouse knowsStoneAsPart :: "'stage \<Rightarrow> bool"
  assumes "knowsStone quarry \<and> \<not> knowsHouse quarry"
    "knowsStoneAsPart houseBuilt"
    "\<forall> s. knowsStoneAsPart s \<longrightarrow> knowsStone s \<and> knowsHouse s"
  shows "(knowsStone quarry \<and> \<not> knowsStoneAsPart quarry) \<and> knowsHouse houseBuilt \<and> \<not> (\<forall> s. knowsStone s \<longrightarrow> knowsStoneAsPart s)"
  using assms by blast

lemma a_universal_mode_of_knowing_is_distinguished_from_the_formal_constitution_of_the_singular_it_helps_us_classify:
  fixes prior after :: "'moment"
    and existsHuman classifiedHuman formalConstitution :: "'moment \<Rightarrow> bool"
  assumes "existsHuman prior \<and> \<not> classifiedHuman prior"
    "classifiedHuman after"
    "\<forall> t. existsHuman t \<longrightarrow> formalConstitution t"
  shows "(existsHuman prior \<and> formalConstitution prior \<and> \<not> classifiedHuman prior) \<and> prior \<noteq> after \<and> \<not> (\<forall> t. existsHuman t \<longrightarrow> classifiedHuman t)"
  using assms by blast

end
