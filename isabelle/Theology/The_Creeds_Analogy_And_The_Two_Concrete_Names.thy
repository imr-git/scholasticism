theory The_Creeds_Analogy_And_The_Two_Concrete_Names
  imports Concrete_Predication Lombard_Appropriation_Arguments Lombard_Hypostasis_And_Nature_Arguments
begin

lemma the_one_in_divine_form_is_the_one_who_takes_the_servants_form:
  fixes formOfGod formOfServant divine human :: "'p \<Rightarrow> bool"
  assumes "word = servant" "formOfGod word \<and> formOfServant servant" "\<And>p. formOfGod p \<Longrightarrow> divine p"
    "\<And>p. formOfServant p \<Longrightarrow> human p"
  shows "(\<exists>p. divine p \<and> human p) \<and> \<not> (\<forall>p. divine p \<longrightarrow> \<not> human p)"
  using assms by blast

lemma the_musician_and_the_incarnate_subject_differ_in_the_ground_of_predication:
  fixes has intrinsically :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "has musician white \<and> has musician musical \<and> \<not> intrinsically musician musical"
    "intrinsically son divine \<and> intrinsically son human" "\<And>p f. intrinsically p f \<Longrightarrow> has p f"
  shows "(has son divine \<and> has son human) \<and> (\<exists>p f g. has p f \<and> has p g \<and> \<not> intrinsically p g) \<and>
    \<not> (\<forall>p. has p human \<longrightarrow> \<not> intrinsically p human)"
  using assms by blast

lemma sharing_one_nature_and_sharing_one_person_block_different_identity_rules:
  fixes has :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "has father divine" "has son divine" "has son human" "father \<noteq> son" "divine \<noteq> human"
  shows "\<not> (\<forall>n p q. has p n \<longrightarrow> has q n \<longrightarrow> p = q) \<and> \<not> (\<forall>p n m. has p n \<longrightarrow> has p m \<longrightarrow> n = m)"
proof -
  have cases': "(\<exists>n p q. has p n \<and> has q n \<and> p \<noteq> q) \<and> (\<exists>p n m. has p n \<and> has p m \<and> n \<noteq> m)"
    by (rule a_common_nature_does_not_identify_the_persons[where has=has and father=father and son=son
      and divine=divine and human=human, OF assms])
  then show ?thesis by blast
qed

lemma the_creeds_one_human_being_can_be_both_animated_and_bodily_without_identifying_its_parts:
  fixes whole :: "'part \<Rightarrow> 'p" and nature :: "'part \<Rightarrow> 'n" and bodily animated :: "'p \<Rightarrow> bool"
  assumes one: "whole body = whole soul" and diff: "nature body \<noteq> nature soul"
    and flesh: "bodily (whole body)" and life: "animated (whole soul)"
  shows "(\<exists>p. bodily p \<and> animated p) \<and> \<not> (\<forall>a b. whole a = whole b \<longrightarrow> nature a = nature b)"
proof -
  have limit: "\<not> (\<forall>a b. whole a = whole b \<longrightarrow> nature a = nature b)"
    by (rule one_human_composite_does_not_equate_body_and_soul_in_nature[where forms=whole and nature=nature
      and body=body and soul=soul, OF one diff])
  from one flesh life limit show ?thesis by auto
qed

lemma the_ground_in_personal_union_restricts_the_predicate_to_the_incarnate_subject:
  fixes has united :: "'p \<Rightarrow> 'n \<Rightarrow> bool" and human :: "'p \<Rightarrow> bool"
  assumes shared: "\<forall>p. has p deity" and assumed: "united son deity"
    and proper: "\<forall>p. united p deity \<longrightarrow> p = son" and distinct: "father \<noteq> son"
    and humanity: "\<And>p. human p \<longleftrightarrow> united p deity"
  shows "human son \<and> \<not> (\<forall>p. has p deity \<longrightarrow> human p)"
proof -
  have limit: "(\<exists>p. has p deity \<and> united p deity) \<and> \<not> (\<forall>p. has p deity \<longrightarrow> united p deity)"
    by (rule the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis
      [where hasNature=has and unitedHere=united and father=father and son=son and deity=deity,
       OF shared assumed proper distinct])
  from limit assumed humanity show ?thesis by blast
qed

datatype christological_account = ApparentBody | UnunitedSoulAndBody | GodByParticipation | AssociatedSubjects | HypostaticUnion
definition has_real_humanity where "has_real_humanity a \<longleftrightarrow> a \<noteq> ApparentBody \<and> a \<noteq> UnunitedSoulAndBody"
definition has_natural_deity where "has_natural_deity a \<longleftrightarrow> a \<noteq> GodByParticipation"
definition one_referent where "one_referent a \<longleftrightarrow> a \<noteq> AssociatedSubjects"

lemma literal_predication_requires_both_true_terms_and_a_single_referent:
  "((has_real_humanity a \<and> has_natural_deity a \<and> one_referent a) \<longleftrightarrow> a = HypostaticUnion) \<and>
    (has_real_humanity AssociatedSubjects \<and> has_natural_deity AssociatedSubjects \<and> \<not> one_referent AssociatedSubjects)"
  by (cases a) (auto simp: has_real_humanity_def has_natural_deity_def one_referent_def)

end
