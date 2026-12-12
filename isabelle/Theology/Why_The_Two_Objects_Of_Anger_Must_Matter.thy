theory Why_The_Two_Objects_Of_Anger_Must_Matter
  imports The_Passions_That_Meet_In_Anger
begin

lemma desiring_a_future_good_can_be_common_to_distinct_faculties:
  assumes ordinary: "wantsFuture Desire" and redress: "wantsFuture Anger"
  shows "(\<exists>p. wantsFuture p \<and> faculty_of p = Concupiscible) \<and>
    (\<exists>p. wantsFuture p \<and> faculty_of p = Irascible) \<and> \<not> (\<forall>p. wantsFuture p \<longrightarrow> faculty_of p = Concupiscible)"
proof -
  have irascible: "faculty_of Anger = Irascible" using anger_belongs_to_irascible by blast
  have ordinaryCase: "faculty_of Desire = Concupiscible" by simp
  have apart: "Irascible \<noteq> Concupiscible" by simp
  have first: "\<exists>p. wantsFuture p \<and> faculty_of p = Concupiscible"
    by (rule exI[where x=Desire], rule conjI, fact ordinary, fact ordinaryCase)
  have second: "\<exists>p. wantsFuture p \<and> faculty_of p = Irascible"
    by (rule exI[where x=Anger], rule conjI, fact redress, fact irascible)
  have counter: "\<not> (\<forall>p. wantsFuture p \<longrightarrow> faculty_of p = Concupiscible)"
  proof
    assume h: "\<forall>p. wantsFuture p \<longrightarrow> faculty_of p = Concupiscible"
    have wrong: "faculty_of Anger = Concupiscible" using h[rule_format, OF redress] .
    show False using wrong irascible apart by simp
  qed
  show ?thesis using first second counter by blast
qed

datatype judged_prospect = NegligibleProspect | ReadyToHand | DifficultPossible | ImpossibleProspect

definition qualifies_for_anger :: "judged_prospect \<Rightarrow> bool \<Rightarrow> bool" where
  "qualifies_for_anger answer otherMatters = (answer = DifficultPossible \<and> otherMatters)"

lemma significance_of_one_term_alone_is_insufficient_for_angers_qualified_object:
  shows "(\<forall>a b. qualifies_for_anger a b \<longrightarrow> a = DifficultPossible \<and> b) \<and>
    qualifies_for_anger DifficultPossible True \<and> \<not> qualifies_for_anger DifficultPossible False \<and>
    (\<not> qualifies_for_anger ReadyToHand True \<and> \<not> qualifies_for_anger ImpossibleProspect True \<and> \<not> qualifies_for_anger NegligibleProspect True)"
  by (simp add: qualifies_for_anger_def)

lemma the_faculty_of_anger_is_not_determined_by_the_faculty_of_its_contributing_passions:
  shows "(contributes_to_anger Sorrow \<and> faculty_of Sorrow = Concupiscible) \<and>
    (contributes_to_anger Desire \<and> faculty_of Desire = Concupiscible) \<and>
    (faculty_of Anger = Irascible \<and> \<not> (\<forall>p. contributes_to_anger p \<longrightarrow> faculty_of p = faculty_of Anger))"
proof -
  have sorrow: "contributes_to_anger Sorrow" using opposed_valences_within_angers_causes_can_coexist_with_no_external_partner by blast
  have aspect: "passion_object Anger = ArduousEvil" by simp
  have angry: "faculty_of Anger = Irascible" using irascible_iff_arduous[of Anger] aspect by blast
  have desire: "contributes_to_anger Desire" by (simp add: contributes_to_anger_def)
  have faculties: "faculty_of Sorrow = Concupiscible \<and> faculty_of Desire = Concupiscible \<and> Concupiscible \<noteq> Irascible" by simp
  have counter: "\<not> (\<forall>p. contributes_to_anger p \<longrightarrow> faculty_of p = faculty_of Anger)"
  proof
    assume h: "\<forall>p. contributes_to_anger p \<longrightarrow> faculty_of p = faculty_of Anger"
    have wrong: "faculty_of Sorrow = faculty_of Anger" using h[rule_format, OF sorrow] .
    show False using wrong angry faculties by simp
  qed
  show ?thesis using sorrow angry desire faculties counter by blast
qed

lemma an_anger_that_causes_hatred_and_its_effect_can_belong_to_the_same_person_as_distinct_occurrences:
  fixes who :: "'e \<Rightarrow> 'p" and kind :: "'e \<Rightarrow> passion" and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes person: "who early = who late" and change: "causes early late" and initial: "kind early = Anger" and finalKind: "kind late = Hatred"
  shows "(who early = who late \<and> causes early late) \<and> early \<noteq> late \<and> faculty_of (kind early) \<noteq> faculty_of (kind late)"
  using assms by auto

lemma the_rules_johannine_warning_about_hatred_allows_an_initial_anger_that_is_reconciled:
  shows "\<exists>angryAtFirst reconciled hatesLater incursWarning :: bool \<Rightarrow> bool.
    (\<forall>p::bool. angryAtFirst p) \<and> (\<forall>p. hatesLater p \<longrightarrow> incursWarning p) \<and>
    (reconciled True \<and> \<not> hatesLater True \<and> \<not> incursWarning True) \<and>
    (hatesLater False \<and> incursWarning False) \<and> \<not> (\<forall>p. angryAtFirst p \<longrightarrow> incursWarning p)"
  apply (rule exI[of _ "\<lambda>p::bool. True"])
  apply (rule exI[of _ "\<lambda>p::bool. p"])
  apply (rule exI[of _ "\<lambda>p::bool. \<not>p"])
  apply (rule exI[of _ "\<lambda>p::bool. \<not>p"])
  by auto

end
