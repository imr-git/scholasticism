theory Aquinas_ThreeAccountsOfPersonalIndwelling
  imports Aquinas_TheDignityOfTheGiverAndTheRecipient
begin

datatype sense_of_in42 = PartInWhole42 | WholeInParts42 | SpeciesInGenus42 | GenusInDefinition42 | FormInMatter42 | EventInMover42 | ThingInEnd42 | BodyInPlace42

lemma excluding_each_of_the_eight_physical_senses_entails_absence_only_under_the_exhaustion_premise:
  fixes father son :: "'person"
    and holdsIn :: "sense_of_in42 \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and indwells :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x y. indwells x y \<longrightarrow> (\<exists> m. holdsIn m x y)"
    "\<not> holdsIn PartInWhole42 father son \<and> \<not> holdsIn WholeInParts42 father son \<and> \<not> holdsIn SpeciesInGenus42 father son \<and> \<not> holdsIn GenusInDefinition42 father son \<and> \<not> holdsIn FormInMatter42 father son \<and> \<not> holdsIn EventInMover42 father son \<and> \<not> holdsIn ThingInEnd42 father son \<and> \<not> holdsIn BodyInPlace42 father son"
  shows "\<not> indwells father son"
  proof
    assume h: "indwells father son"
    obtain m where hit: "holdsIn m father son" using assms(1) h by blast
    then show False using assms(2) by (cases m) auto
  qed

lemma an_egress_from_of_old_would_exclude_abiding_in_the_source_if_egress_meant_departure:
  fixes son father :: "'person"
    and comesFrom departsFrom remainsIn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "comesFrom son father"
    "\<forall> x y. comesFrom x y \<longrightarrow> departsFrom x y"
    "\<forall> x y. departsFrom x y \<longrightarrow> \<not> remainsIn x y"
  shows "departsFrom son father \<and> \<not> remainsIn son father"
  using assms by blast

lemma treating_relative_opposition_as_excluding_all_forms_of_presence_would_exclude_mutual_presence:
  fixes father son :: "'person"
    and opposed contrary dwellsIn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "opposed father son \<and> opposed son father"
    "\<forall> x y. opposed x y \<longrightarrow> contrary x y"
    "\<forall> x y. contrary x y \<longrightarrow> \<not> dwellsIn x y"
  shows "\<not> dwellsIn father son \<and> \<not> dwellsIn son father"
  using assms by blast

lemma the_two_clauses_of_john_exclude_either_unilateral_reading_of_divine_indwelling:
  fixes father son :: "'person"
    and dwellsIn fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "dwellsIn son father \<and> dwellsIn father son"
    "fromPerson son father"
    "\<not> fromPerson father son"
  shows "(dwellsIn son father \<and> fromPerson son father) \<and> \<not> (\<forall> x y. dwellsIn x y \<longrightarrow> fromPerson x y)"
  using assms by blast

lemma the_unchanged_communication_of_one_subsisting_nature_entails_both_directions_of_essential_presence:
  fixes father son :: "'person"
    and essence :: "'person \<Rightarrow> 'kind"
    and presentIn :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and dwellsIn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "essence son = essence father"
    "presentIn (essence father) father"
    "presentIn (essence son) son"
    "\<forall> p q. presentIn (essence p) q \<longrightarrow> dwellsIn p q"
    "father \<noteq> son"
  shows "(dwellsIn son father \<and> dwellsIn father son) \<and> \<not> (\<forall> p q. essence p = essence q \<longrightarrow> p = q)"
  proof -
    have inward: "dwellsIn son father" using assms(1,2) assms(4)[rule_format, of son father] by simp
    have outward: "dwellsIn father son" using assms(1,3) assms(4)[rule_format, of father son] by simp
    have distinct: "\<not> (\<forall>p q. essence p = essence q \<longrightarrow> p = q)" using divine_nature_does_not_count_persons_as_individual_natures[where father=father and son=son and nature=essence] assms(1,5) by auto
    show ?thesis using inward outward distinct by blast
  qed

lemma opposed_relations_of_birth_entail_mutual_reference_without_reversing_the_direction_of_birth:
  fixes father son :: "'person"
    and bornOf refersTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "bornOf son father"
    "\<not> bornOf father son"
    "\<forall> child source. bornOf child source \<longrightarrow> refersTo source child"
    "\<forall> child source. bornOf child source \<longrightarrow> refersTo child source"
  shows "(refersTo father son \<and> refersTo son father) \<and> \<not> (\<forall> p q. refersTo p q \<longrightarrow> bornOf p q)"
  using assms by blast

lemma an_interior_word_abides_in_its_speaker_and_contains_what_the_speaker_expresses_of_himself:
  fixes source product :: "'person"
    and proceeds expresses contains dwellsIn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "proceeds product source"
    "\<forall> p a. proceeds p a \<longrightarrow> dwellsIn p a"
    "expresses product source"
    "\<forall> p a. expresses p a \<longrightarrow> contains p a"
    "\<forall> p a. contains p a \<longrightarrow> dwellsIn a p"
  shows "(dwellsIn product source \<and> dwellsIn source product) \<and> contains product source"
  using assms by blast

lemma the_nearest_created_analogy_preserves_reference_to_an_origin_but_fails_the_test_of_one_numerical_essence:
  fixes mover effect father son :: "'person"
    and origin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and essence :: "'person \<Rightarrow> 'kind"
  assumes "origin effect mover \<and> origin son father"
    "essence effect \<noteq> essence mover"
    "essence son = essence father"
  shows "(\<exists> x y. origin x y \<and> essence x = essence y) \<and> (\<exists> x y. origin x y \<and> essence x \<noteq> essence y) \<and> \<not> (\<forall> x y. origin x y \<longrightarrow> essence x \<noteq> essence y)"
  using assms by blast

lemma the_words_interior_egress_distinguishes_the_related_persons_without_separating_their_natures:
  fixes father son :: "'person"
    and nature expressed :: "'person \<Rightarrow> 'kind"
    and origin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "origin son father"
    "\<forall> p. \<not> origin p p"
    "expressed son = nature father"
    "nature son = expressed son"
  shows "(son \<noteq> father \<and> nature son = nature father) \<and> \<not> (\<forall> p q. origin p q \<longrightarrow> nature p \<noteq> nature q)"
  using the_words_perfect_intelligible_origin_excludes_difference_of_nature_without_erasing_the_relation_of_origin[where father=father and word=son and nature=nature and expressed=expressed and origin=origin, OF assms(1,3,4)] assms(1,2) by metis

lemma personal_opposition_can_entail_reference_to_the_other_term_while_leaving_one_essence:
  fixes father son :: "'person"
    and bornOf refersTo opposed :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and essence :: "'person \<Rightarrow> 'kind"
  assumes "bornOf son father"
    "\<not> bornOf father son"
    "\<forall> c f. bornOf c f \<longrightarrow> refersTo f c"
    "\<forall> c f. bornOf c f \<longrightarrow> refersTo c f"
    "opposed father son"
    "essence father = essence son"
  shows "(refersTo father son \<and> refersTo son father) \<and> \<not> (\<forall> p q. opposed p q \<longrightarrow> \<not> refersTo p q) \<and> \<not> (\<forall> p q. opposed p q \<longrightarrow> essence p \<noteq> essence q)"
  using opposed_relations_of_birth_entail_mutual_reference_without_reversing_the_direction_of_birth[where father=father and son=son and bornOf=bornOf and refersTo=refersTo, OF assms(1,2,3,4)] assms(5,6) by blast

end
