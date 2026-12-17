theory Aquinas_CountingSubsistentRelationsWithoutDividingTheDivinity
  imports Lombard_Personal_Names Aquinas_SubsistentRelationAndTheQuestionWhatThree
begin

lemma plurality_of_persons_would_multiply_essences_if_each_persons_substance_were_a_private_nature:
  fixes father son :: "'person"
    and essence :: "'person \<Rightarrow> 'kind"
    and personal :: "'person \<Rightarrow> bool"
  assumes "personal father \<and> personal son \<and> father \<noteq> son"
    "\<forall> p q. personal p \<longrightarrow> personal q \<longrightarrow> essence p = essence q \<longrightarrow> p = q"
  shows "(\<exists> p q. personal p \<and> personal q \<and> essence p \<noteq> essence q) \<and> essence father \<noteq> essence son"
  using assms by blast

lemma the_failure_of_absolute_properties_to_distinguish_persons_extends_to_relations_only_under_the_objectors_comparison:
  fixes absolutePair relativePair :: "'kind"
    and several distinguishes :: "'kind \<Rightarrow> bool"
  assumes "several absolutePair \<and> several relativePair"
    "\<not> distinguishes absolutePair"
    "distinguishes relativePair \<longrightarrow> distinguishes absolutePair"
  shows "\<not> distinguishes relativePair \<and> \<not> (\<forall> p. several p \<longrightarrow> distinguishes p)"
  using assms by auto

lemma a_ban_on_number_in_every_respect_would_exclude_a_distinct_pair_of_persons:
  fixes personal :: "'kind \<Rightarrow> bool"
    and numberPresent :: "bool"
  assumes "\<forall> p q. personal p \<longrightarrow> personal q \<longrightarrow> p \<noteq> q \<longrightarrow> numberPresent"
    "\<not> numberPresent"
  shows "\<not> (\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q)"
  using assms by auto

lemma if_every_personal_count_required_a_proper_part_of_the_divinity_simplicity_would_exclude_plurality:
  fixes godhead :: "'kind"
    and personal :: "'kind \<Rightarrow> bool"
    and properPart :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. \<not> properPart x godhead"
    "\<forall> a b. personal a \<longrightarrow> personal b \<longrightarrow> a \<noteq> b \<longrightarrow> (\<exists> x. properPart x godhead)"
  shows "\<not> (\<exists> a b. personal a \<and> personal b \<and> a \<noteq> b)"
  using assms by blast

lemma the_distinct_persons_of_the_quicumque_exclude_any_supposed_single_person_exhausting_the_creed:
  fixes father son spirit :: "'kind"
    and personal :: "'kind \<Rightarrow> bool"
  assumes "personal father \<and> personal son \<and> personal spirit"
    "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q) \<and> \<not> (\<exists> p. \<forall> q. personal q \<longrightarrow> q = p)"
  using assms by metis

lemma the_opposition_of_two_subsistent_relations_supplies_distinct_personal_subjects_with_the_same_essence:
  fixes father son :: "'person"
    and essence :: "'person \<Rightarrow> 'kind"
    and opposed :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and subsistentRelation personal :: "'person \<Rightarrow> bool"
  assumes "opposed father son"
    "\<forall> p. \<not> opposed p p"
    "essence father = essence son"
    "subsistentRelation father \<and> subsistentRelation son"
    "\<forall> p. subsistentRelation p \<longrightarrow> personal p"
  shows "(\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q) \<and> (\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q \<and> essence p = essence q)"
  proof -
  have h: "father \<noteq> son \<and> essence father = essence son" by (rule opposed_relations_distinguish_without_dividing_essence[where a=father and b=son and essence=essence and opposed=opposed, OF assms(1-3)])
  note pair = plurality_of_subsisting_relations[where father=father and son=son and opposes=opposed and subsistentRelation=subsistentRelation and personal=personal, OF assms(1,2) conjunct1[OF assms(4)] conjunct2[OF assms(4)] assms(5)]
  show ?thesis using h pair assms(4,5) by blast
qed

lemma the_greek_hypostases_and_latin_persons_can_count_the_same_subjects_without_multiplying_the_essence:
  fixes father son spirit :: "'person"
    and latin greek :: "'person \<Rightarrow> 'kind"
    and refers :: "'kind \<Rightarrow> 'person"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p. refers (latin p) = p"
    "\<forall> p. refers (greek p) = p"
    "father \<noteq> son"
    "nature father = nature son"
    "nature spirit = nature son"
  shows "(refers (latin father) = refers (greek father) \<and> refers (latin son) = refers (greek son) \<and> refers (latin spirit) = refers (greek spirit)) \<and> nature father = nature spirit \<and> \<not> (\<forall> a b. nature a = nature b \<longrightarrow> a = b)"
  by (rule latin_person_and_greek_hypostasis_can_name_the_same_three_referents_under_one_essence[where father=father and son=son and spirit=spirit and latin=latin and greek=greek and refers=refers and nature=nature, OF assms])

lemma neither_distinctness_without_subsistence_nor_subsistence_without_distinctness_yields_two_persons:
  fixes wisdom sweet opposedPair :: "'kind"
    and subsists distinguished :: "'kind \<Rightarrow> bool"
  assumes "subsists wisdom \<and> \<not> distinguished wisdom"
    "distinguished sweet \<and> \<not> subsists sweet"
    "distinguished opposedPair \<and> subsists opposedPair"
  shows "(\<not> (\<forall> p. subsists p \<longrightarrow> distinguished p) \<and> \<not> (\<forall> p. distinguished p \<longrightarrow> subsists p)) \<and> (\<exists> p. distinguished p \<and> subsists p)"
  using assms by auto

lemma a_distinct_correlative_does_not_impose_an_intrinsic_composition_on_the_subject_predicated:
  fixes father son :: "'kind"
    and refersTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and compounded :: "'kind \<Rightarrow> bool"
  assumes "refersTo father son"
    "father \<noteq> son"
    "\<not> compounded father"
  shows "(\<exists> p q. refersTo p q \<and> p \<noteq> q) \<and> \<not> (\<forall> p q. refersTo p q \<longrightarrow> p \<noteq> q \<longrightarrow> compounded p)"
  using assms by auto

lemma counting_three_bearers_does_not_establish_greater_divine_magnitude_for_the_three_together:
  fixes three one :: "'kind"
    and count :: "'kind \<Rightarrow> nat"
    and greater truer :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and truthOf :: "'kind \<Rightarrow> 'kind"
  assumes "count one < count three"
    "\<forall> x y. greater x y \<longrightarrow> truer x y"
    "\<forall> x y. truer x y \<longrightarrow> truthOf x \<noteq> truthOf y"
    "truthOf three = truthOf one"
  shows "\<not> greater three one \<and> \<not> (\<forall> p q. count q < count p \<longrightarrow> greater p q)"
  using divine_greatness_does_not_add_across_persons[where together=three and singly=one and greater=greater and truer=truer and truthOf=truthOf, OF assms(2-4)] assms(1) by blast

end
