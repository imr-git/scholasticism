theory The_Four_Corners_And_The_Four_Subjects
  imports Moral_Cardinal_Virtues
begin

datatype cardinal_subject = SReason | SWill | SConcupiscible | SIrascible
fun rational_office :: "cardinal_subject \<Rightarrow> cardinal_task" where
  "rational_office SReason = Discern" | "rational_office SWill = RenderDue"
| "rational_office SConcupiscible = RestrainImpulse" | "rational_office SIrascible = WithstandWithdrawal"
fun cardinal_seat :: "cardinal_virtue \<Rightarrow> cardinal_subject" where
  "cardinal_seat Prudence = SReason" | "cardinal_seat Justice = SWill"
| "cardinal_seat Temperance = SConcupiscible" | "cardinal_seat Fortitude = SIrascible"

lemma the_formal_office_and_the_principal_subject_give_the_same_cardinal_classification:
  "(\<exists>t. chief_virtue t = v \<and> (\<forall>u. chief_virtue u = v \<longrightarrow> u = t)) \<and>
   chief_virtue (rational_office (cardinal_seat v)) = v \<and> cardinal_seat (chief_virtue (rational_office s)) = s"
proof -
  have forward: "chief_virtue (rational_office (cardinal_seat v)) = v" by (cases v) simp_all
  have subjectLoop: "cardinal_seat (chief_virtue (rational_office s)) = s" by (cases s) simp_all
  show ?thesis using four_tasks_distinguish_four_virtues[of v] forward subjectLoop by blast
qed

lemma participating_in_reason_brings_together_three_subjects_with_distinct_virtues:
  "(SWill \<noteq> SReason \<and> SConcupiscible \<noteq> SReason \<and> SIrascible \<noteq> SReason) \<and>
    (chief_virtue (rational_office SWill) \<noteq> chief_virtue (rational_office SConcupiscible) \<and>
     chief_virtue (rational_office SConcupiscible) \<noteq> chief_virtue (rational_office SIrascible) \<and>
     chief_virtue (rational_office SWill) \<noteq> chief_virtue (rational_office SIrascible))" by simp

lemma overall_direction_by_prudence_leaves_principality_in_the_several_offices:
  fixes directs :: "cardinal_virtue \<Rightarrow> cardinal_virtue \<Rightarrow> bool"
  assumes direction: "\<forall>v. v \<noteq> Prudence \<longrightarrow> directs Prudence v"
  shows "directs Prudence Justice \<and> (chief_virtue RenderDue = Justice \<and> chief_virtue Discern = Prudence) \<and>
    \<not> (\<forall>t. chief_virtue t = Prudence)"
proof -
  have example: "chief_virtue RenderDue \<noteq> Prudence" by simp
  show ?thesis using direction example by (metis cardinal_virtue.distinct chief_virtue.simps)
qed

lemma a_precedence_within_a_cardinal_kind_does_not_add_another_principal_office:
  fixes kind :: "'h \<Rightarrow> cardinal_virtue" and morePrincipal :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes higher: "morePrincipal a b" and same: "kind a = kind b"
  shows "morePrincipal a b \<and> (cardinal_seat (kind a) = cardinal_seat (kind b) \<and> rational_office (cardinal_seat (kind a)) = rational_office (cardinal_seat (kind b))) \<and>
    (\<forall>x. \<exists>t. chief_virtue t = kind x)"
proof -
  have all: "\<And>x. chief_virtue (rational_office (cardinal_seat (kind x))) = kind x"
    using the_formal_office_and_the_principal_subject_give_the_same_cardinal_classification[where s=SWill] by blast
  show ?thesis using higher same all by metis
qed

lemma gregorys_four_supports_require_more_than_one_corner_for_the_integrity_of_the_whole:
  fixes sound :: "'w \<Rightarrow> bool" and supports :: "'w \<Rightarrow> cardinal_virtue \<Rightarrow> bool"
  assumes necessary: "\<forall>x. sound x \<longrightarrow> (\<forall>v. supports x v)" and present: "supports w Prudence" and missing: "\<not> supports w Fortitude"
  shows "\<not> sound w \<and> \<not> (\<forall>x. supports x Prudence \<longrightarrow> sound x)"
  using assms by blast

end
