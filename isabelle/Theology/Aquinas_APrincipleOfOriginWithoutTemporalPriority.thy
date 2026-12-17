theory Aquinas_APrincipleOfOriginWithoutTemporalPriority
  imports Aquinas_RevealedArticlesAndRecognizedConsequences
begin

lemma identifying_every_principle_with_a_cause_would_import_the_latin_restriction_on_cause_into_personal_origin:
  fixes father son :: "'kind"
    and principle cause :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p q. principle p q \<longrightarrow> cause p q"
    "\<not> cause father son"
  shows "\<not> principle father son \<and> \<not> (principle father son \<and> \<not> cause father son)"
  using assms by blast

lemma a_principled_terminus_implies_a_created_son_only_if_every_derived_terminus_is_created:
  fixes father son :: "'kind"
    and principle fromSource :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and created :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p q. principle p q \<longrightarrow> fromSource q p"
    "\<forall> p q. fromSource q p \<longrightarrow> created q"
    "\<not> created son"
  shows "(principle father son \<longrightarrow> created son) \<and> \<not> principle father son"
  using assms by blast

lemma a_priority_requirement_would_exclude_a_principle_among_coeternal_subjects:
  fixes father son :: "'kind"
    and principle earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p q. principle p q \<longrightarrow> earlier p q"
    "\<not> earlier father son"
  shows "\<not> principle father son \<and> \<not> (\<exists> p. p = father \<and> principle p son)"
  using assms by blast

lemma the_spirits_origin_from_father_and_son_refers_to_the_father_from_whom_the_son_is_born:
  fixes father son spirit :: "'kind"
    and originates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "originates son father"
    "originates spirit father \<and> originates spirit son"
    "son \<noteq> spirit"
  shows "(\<exists> p q. originates p father \<and> originates q father \<and> p \<noteq> q) \<and> (\<exists> p. originates spirit p \<and> originates p father)"
  using assms by blast

lemma the_filial_origin_supplies_both_a_relative_principle_and_an_instance_of_paternity:
  fixes father son :: "'kind"
    and originates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and isPrinciple :: "'kind \<Rightarrow> bool"
    and begets fatherOf principleOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p q. begets p q \<longrightarrow> originates q p"
    "\<forall> x. isPrinciple x \<longleftrightarrow> (\<exists> y. originates y x)"
    "\<forall> p q. begets p q \<longrightarrow> fatherOf p q"
    "\<forall> p q. begets p q \<longrightarrow> principleOf p q"
  shows "isPrinciple father \<and> (\<exists> x y. begets x y \<and> fatherOf x y \<and> principleOf x y)"
  proof -
  have f: "originates son father" using assms(1,2) by blast
  note h = the_father_is_a_principle_of_personal_origin[where father=father and son=son and proceedsFrom=originates and principle=isPrinciple, OF f assms(3)]
  note g = paternity_and_principle_have_the_same_ground_in_the_generation_of_the_son[where father=father and son=son and begets=begets and isFatherOf=fatherOf and principleOf=principleOf, OF assms(1,4,5)]
  show ?thesis by (rule conjI[OF h g])
qed

lemma an_initial_boundary_can_be_a_principle_of_a_line_without_causing_the_line:
  fixes endpoint segment :: "'kind"
    and beginsTraversal produces principle cause :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "beginsTraversal endpoint segment \<and> \<not> produces endpoint segment"
    "\<forall> p q. beginsTraversal p q \<longrightarrow> principle p q"
    "\<forall> p q. cause p q \<longrightarrow> produces p q"
  shows "(principle endpoint segment \<and> \<not> cause endpoint segment) \<and> \<not> (\<forall> p q. principle p q \<longleftrightarrow> cause p q)"
  using assms by blast

lemma different_ranges_of_two_terms_can_explain_the_latin_preference_without_revoking_the_greek_attribution:
  fixes father son :: "'person"
    and perfection :: "'person \<Rightarrow> 'kind"
    and fromSource greekCause latinCause :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromSource son father"
    "perfection father = perfection son"
    "\<forall> p q. fromSource q p \<longrightarrow> greekCause p q"
    "\<forall> p q. latinCause p q \<longrightarrow> perfection p \<noteq> perfection q"
  shows "(greekCause father son \<and> \<not> latinCause father son) \<and> \<not> (\<forall> p q. greekCause p q \<longrightarrow> latinCause p q)"
  using assms by blast

lemma the_givers_authority_does_not_entail_a_lesser_grade_of_divinity_in_the_recipient:
  fixes father son :: "'person"
    and receives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and power :: "'person \<Rightarrow> 'kind"
  assumes "receives son father"
    "\<not> receives father son"
    "power son = power father"
  shows "(receives son father \<and> \<not> receives father son \<and> power son = power father) \<and> \<not> (\<forall> p q. receives p q \<longrightarrow> power p \<noteq> power q)"
  using asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin[where father=father and son=son and receivesFrom=receives and degree=power, OF assms] assms by blast

lemma using_a_name_derived_from_priority_to_signify_origin_does_not_impose_temporal_precedence_on_an_eternal_son:
  fixes father son :: "'person"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and existsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fromSource son father"
    "\<forall> t. existsAt father t \<longleftrightarrow> existsAt son t"
  shows "(fromSource son father \<and> \<not> (\<exists> t. existsAt father t \<and> \<not> existsAt son t)) \<and> \<not> (\<forall> p q. fromSource p q \<longrightarrow> (\<exists> t. existsAt q t \<and> \<not> existsAt p t))"
  using assms by blast

end
