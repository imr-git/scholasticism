theory Circumstances_And_Their_Subject
  imports Moral_Circumstances
begin

lemma the_strength_added_by_a_circumstance_does_not_make_it_the_primary_ground_of_accusation:
  fixes plain aggravated :: "'case"
    and substance deceit charge :: "'case \<Rightarrow> bool"
    and weight :: "'case \<Rightarrow> nat"
  assumes sameKind: "substance plain \<and> substance aggravated"
    and primaryGround: "(\<forall> x. substance x \<longrightarrow> charge x)"
    and difference: "\<not> deceit plain \<and> deceit aggravated"
    and stronger: "weight plain < weight aggravated"
  shows "(charge plain \<and> charge aggravated) \<and> weight plain < weight aggravated \<and> \<not> ((\<forall> x. charge x \<longrightarrow> deceit x))"
using assms by blast

lemma a_particular_condition_of_this_act_falls_under_the_individuating_accidents:
  fixes c :: "'condition"
    and a :: "'act"
    and circumstance particular individuates :: "'condition \<Rightarrow> 'act \<Rightarrow> bool"
  assumes givenC: "circumstance c a"
    and aristotle: "(\<forall> x y. circumstance x y \<longrightarrow> particular x y)"
    and major: "(\<forall> x y. particular x y \<longrightarrow> individuates x y)"
  shows "particular c a \<and> individuates c a"
using assms by blast

lemma the_transferred_spatial_name_requires_both_exteriority_and_a_bearing_on_the_act:
  fixes c distant :: "'condition"
    and a :: "'act"
    and circumstance touches essential accident :: "'condition \<Rightarrow> 'act \<Rightarrow> bool"
  assumes outside: "\<not> essential c a"
    and ordered: "touches c a"
    and irrelevant: "\<not> essential distant a \<and> \<not> touches distant a"
    and nameRule: "(\<forall> x y. circumstance x y \<longleftrightarrow> touches x y \<and> \<not> essential x y)"
    and category: "(\<forall> x y. touches x y \<longrightarrow> \<not> essential x y \<longrightarrow> accident x y)"
  shows "(circumstance c a \<and> accident c a) \<and> \<not> circumstance distant a \<and> \<not> ((\<forall> x. \<not> essential x a \<longrightarrow> circumstance x a))"
proof -
  have named: "circumstance c a" using nameRule ordered outside by blast
  have location: "\<forall>x y. circumstance x y \<longrightarrow> touches x y \<and> \<not> essential x y" using nameRule by blast
  have classification: "accident c a" by (rule circumstances_as_accidents[where a=a and c=c and circumstance=circumstance and touches=touches and essential=essential and accident=accident, OF location category named])
  from nameRule irrelevant have excluded: "\<not> circumstance distant a" by blast
  from named classification excluded irrelevant show ?thesis by blast
qed

datatype subject_term = SocratesTerm | PaleTerm | MusicalTerm | BodyTerm | SurfaceTerm | ColorTerm

fun received_by :: "subject_term \<Rightarrow> subject_term \<Rightarrow> bool" where
  "received_by PaleTerm SocratesTerm = True" | "received_by MusicalTerm SocratesTerm = True"
| "received_by SurfaceTerm BodyTerm = True" | "received_by ColorTerm SurfaceTerm = True"
| "received_by _ _ = False"

definition same_immediate_subject :: "subject_term \<Rightarrow> subject_term \<Rightarrow> bool" where
  "same_immediate_subject x y \<longleftrightarrow> (\<exists>s. received_by x s \<and> received_by y s)"

lemma coincidence_in_one_subject_does_not_require_mutual_inherence:
  "same_immediate_subject PaleTerm MusicalTerm \<and>
   \<not> received_by PaleTerm MusicalTerm \<and> \<not> received_by MusicalTerm PaleTerm"
  unfolding same_immediate_subject_def by (metis received_by.simps)

lemma a_mediating_surface_gives_an_order_absent_from_simple_coincidence:
  "(\<exists>m. received_by ColorTerm m \<and> received_by m BodyTerm) \<and>
   \<not> same_immediate_subject ColorTerm SurfaceTerm \<and> \<not> received_by ColorTerm BodyTerm"
proof -
  have witness: "received_by ColorTerm SurfaceTerm \<and> received_by SurfaceTerm BodyTerm" by simp
  have different: "\<And>s. \<not> (received_by ColorTerm s \<and> received_by SurfaceTerm s)" by (case_tac s) simp_all
  have path: "\<exists>m. received_by ColorTerm m \<and> received_by m BodyTerm" by (rule exI[where x=SurfaceTerm], rule witness)
  have separate: "\<not> same_immediate_subject ColorTerm SurfaceTerm" unfolding same_immediate_subject_def using different by blast
  from path separate show ?thesis by simp
qed

lemma a_personal_condition_and_the_manner_of_an_act_need_not_be_received_in_the_same_order:
  fixes before during :: "'time"
    and present acting manner :: "'time \<Rightarrow> bool"
  assumes located: "present before \<and> present during"
    and occurs: "\<not> acting before \<and> acting during"
    and qualifiedAct: "manner during"
    and mediated: "(\<forall> t. manner t \<longrightarrow> acting t)"
  shows "(present before \<and> \<not> manner before) \<and> (acting during \<and> manner during) \<and> \<not> ((\<forall> t. present t \<longrightarrow> acting t))"
using assms by blast

end
