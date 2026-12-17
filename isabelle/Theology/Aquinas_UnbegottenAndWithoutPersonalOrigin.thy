theory Aquinas_UnbegottenAndWithoutPersonalOrigin
  imports Aquinas_NaturalSonshipAndDegreesOfParticipation
begin

lemma a_negation_would_be_excluded_as_a_proper_notion_if_every_identifying_notion_had_to_posit_a_positive_feature:
  fixes innascibility :: "'kind"
    and proper positive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. proper x \<longrightarrow> positive x"
    "\<not> positive innascibility"
  shows "\<not> proper innascibility \<and> \<not> (proper innascibility \<and> \<not> positive innascibility)"
  using assms by blast

lemma the_spirits_nonbirth_tests_the_pure_negation_reading_while_a_defect_rule_tests_the_privative_reading:
  fixes father spirit :: "'kind"
    and born privative defective :: "'kind \<Rightarrow> bool"
  assumes "\<not> born spirit \<and> spirit \<noteq> father"
    "\<forall> p. privative p \<longrightarrow> defective p"
    "\<not> defective father"
  shows "\<not> (\<forall> p. \<not> born p \<longrightarrow> p = father) \<and> \<not> privative father"
  using assms by blast

lemma opposite_birth_predicates_would_divide_the_essence_if_their_contrast_were_substantial:
  fixes father son :: "'person"
    and born :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "\<not> born father"
    "born son"
    "nature father = nature son"
  shows "(\<not> born father \<and> born son) \<and> \<not> (\<forall> p q. \<not> born p \<longrightarrow> born q \<longrightarrow> nature p \<noteq> nature q)"
  using opposite_relational_birth_predicates_do_not_force_distinct_substances[where father=father and son=son and born=born and nature=nature, OF assms] assms by blast

lemma two_distinct_persons_with_no_personal_source_would_refute_the_exclusivity_of_the_fathers_property:
  fixes father second :: "'kind"
    and underived :: "'kind \<Rightarrow> bool"
  assumes "underived father \<and> underived second \<and> second \<noteq> father"
  shows "(\<exists> p q. underived p \<and> underived q \<and> p \<noteq> q) \<and> \<not> (\<forall> p. underived p \<longrightarrow> p = father)"
  using assms by blast

lemma parallel_naming_from_each_proceeding_person_would_add_a_second_negative_name_to_the_father:
  fixes generation procession :: "'kind"
    and sourceOf :: "'kind \<Rightarrow> bool"
    and nameFor :: "'kind \<Rightarrow> 'kind"
    and licensed :: "'kind \<Rightarrow> bool"
  assumes "sourceOf generation \<and> sourceOf procession"
    "generation \<noteq> procession"
    "\<forall> k. sourceOf k \<longrightarrow> licensed (nameFor k)"
    "\<forall> k j. nameFor k = nameFor j \<longrightarrow> k = j"
  shows "licensed (nameFor generation) \<and> licensed (nameFor procession) \<and> nameFor generation \<noteq> nameFor procession"
  using assms by blast

lemma hilarys_one_from_one_distinguishes_the_unbegotten_source_and_the_begotten_without_a_second_divinity:
  fixes father son :: "'person"
    and born :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromPerson son father \<and> born son"
    "\<not> born father"
    "nature father = nature son"
  shows "(\<exists> p q. fromPerson p q \<and> p \<noteq> q \<and> nature p = nature q) \<and> \<not> (\<forall> p q. fromPerson p q \<longrightarrow> nature p \<noteq> nature q)"
  using assms by metis

lemma the_underived_principle_and_the_principle_from_a_principle_share_sourcehood_but_differ_in_origin:
  fixes father son spirit :: "'kind"
    and fromAnother :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and underived :: "'kind \<Rightarrow> bool"
  assumes "fromAnother son father"
    "fromAnother spirit son"
    "\<forall> p. \<not> fromAnother father p"
    "\<forall> p. underived p \<longleftrightarrow> \<not> (\<exists> q. fromAnother p q)"
  shows "(underived father \<and> \<not> underived son) \<and> (\<exists> p. fromAnother p father) \<and> (\<exists> p. fromAnother p son)"
  using the_father_as_principle_without_a_principle[where father=father and son=son and fromAnother=fromAnother and unbegotten=underived, OF assms(1,3,4)] assms(1,2,4) by blast

lemma the_negation_of_being_a_son_tracks_the_relative_affirmation_rather_than_adding_spiration_or_paternity:
  fixes born filial unbegotten :: "'kind \<Rightarrow> bool"
    and fromBegetter :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. born p \<longleftrightarrow> filial p"
    "\<forall> p. born p \<longleftrightarrow> (\<exists> q. fromBegetter p q)"
    "\<forall> p. unbegotten p \<longleftrightarrow> \<not> born p"
  shows "\<forall> p. (unbegotten p \<longleftrightarrow> \<not> filial p) \<and> (unbegotten p \<longleftrightarrow> \<not> (\<exists> q. fromBegetter p q))"
  by (rule negating_the_relative_terms_begotten_and_son_preserves_their_equivalence_and_the_reference_to_a_begetter[where born=born and son=filial and unbegotten=unbegotten and fromBegetter=fromBegetter, OF assms])

lemma the_spirits_procession_refutes_the_equivalence_of_not_being_born_and_having_no_personal_origin:
  fixes father son spirit :: "'kind"
    and born :: "'kind \<Rightarrow> bool"
    and fromPerson :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. born p \<longrightarrow> p = son"
    "spirit \<noteq> son"
    "fromPerson spirit father"
    "\<forall> p. \<not> fromPerson father p"
  shows "(\<exists> p. \<not> born p \<and> (\<exists> q. fromPerson p q)) \<and> \<not> (\<forall> p. \<not> born p \<longrightarrow> \<not> (\<exists> q. fromPerson p q))"
  using nonbirth_is_weaker_than_absence_of_origin[where father=father and son=son and spirit=spirit and born=born and fromPerson=fromPerson, OF assms] by blast

lemma absence_of_a_perfection_present_in_the_kind_does_not_imply_a_defect_without_an_individual_aptitude:
  fixes father son :: "'kind"
    and born aptForBirth :: "'kind \<Rightarrow> bool"
  assumes "born son \<and> \<not> born father"
    "\<not> aptForBirth father"
  shows "(\<exists> p. born p) \<and> \<not> (\<forall> p. \<not> born p \<longrightarrow> (\<exists> q. born q) \<longrightarrow> aptForBirth p) \<and> \<not> (aptForBirth father \<and> \<not> born father)"
  using assms by blast

lemma two_restrictions_of_the_negative_term_can_each_select_the_father_from_the_three_persons:
  fixes father son spirit :: "'kind"
    and person born source fromAnother :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. person p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
    "person father \<and> \<not> born father \<and> source father \<and> \<not> fromAnother father"
    "born son \<and> fromAnother son"
    "\<not> source spirit \<and> fromAnother spirit"
  shows "\<forall> p. person p \<longrightarrow> ((\<not> born p \<and> source p) \<longleftrightarrow> p = father) \<and> (\<not> fromAnother p \<longleftrightarrow> p = father)"
  using assms by metis

lemma the_anonymous_creedal_division_places_the_spirit_among_the_neither_born_nor_made_while_retaining_procession:
  fixes father spirit :: "'kind"
    and born made underived :: "'kind \<Rightarrow> bool"
    and proceeds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "proceeds spirit father"
    "\<forall> x. underived x \<longrightarrow> (\<forall> y. \<not> proceeds x y)"
    "\<not> born spirit \<and> \<not> made spirit"
    "underived father \<and> \<not> born father \<and> \<not> made father"
  shows "(\<not> born father \<and> \<not> made father \<and> \<not> born spirit \<and> \<not> made spirit) \<and> \<not> (\<forall> p. underived p \<or> born p \<or> made p)"
  proof -
  have n: "\<not> underived spirit" using assms(1,2) by blast
  note t = the_narrow_underived_reading_would_leave_the_spirit_out_of_jeromes_division[where spirit=spirit and underived=underived and born=born and made=made, OF n conjunct1[OF assms(3)] conjunct2[OF assms(3)]]
  show ?thesis using t assms(3,4) by blast
qed

lemma uncreatedness_can_be_common_while_the_negative_of_generation_distinguishes_the_persons:
  fixes father son :: "'person"
    and created born :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "\<not> created father \<and> \<not> created son"
    "\<not> born father \<and> born son"
    "nature father = nature son"
  shows "(\<not> created father \<and> \<not> created son \<and> father \<noteq> son) \<and> \<not> (\<forall> p q. \<not> born p \<longrightarrow> born q \<longrightarrow> nature p \<noteq> nature q)"
  using opposite_relational_birth_predicates_do_not_force_distinct_substances[where father=father and son=son and born=born and nature=nature, OF conjunct1[OF assms(2)] conjunct2[OF assms(2)] assms(3)] assms by blast

lemma two_underived_persons_of_one_nature_cannot_be_distinguished_by_opposition_of_origin:
  fixes a b :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and origin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. \<not> origin a p"
    "\<forall> p. \<not> origin b p"
    "\<forall> p q. p \<noteq> q \<longrightarrow> nature p = nature q \<longrightarrow> origin p q \<or> origin q p"
  shows "(a \<noteq> b \<longrightarrow> nature a \<noteq> nature b) \<and> (nature a = nature b \<longrightarrow> a = b)"
  using assms by blast

lemma the_generator_cannot_be_the_terminal_subject_of_the_loves_procession_in_the_established_order:
  fixes father son :: "'kind"
    and generates loveFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "generates father son"
    "\<forall> x y. loveFrom x y \<longrightarrow> (\<forall> p. \<not> generates x p)"
  shows "\<not> (\<exists> p. loveFrom father p) \<and> \<not> (\<forall> x y. generates x y \<longrightarrow> (\<exists> p. loveFrom x p))"
  using assms by blast

end
