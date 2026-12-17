theory The_Soul_And_Its_Object
  imports Body_And_Pleasure Aquinas_Perfection
begin

lemma the_tripartition_of_goods_can_include_an_extrinsic_object_of_the_soul:
  assumes "\<And>g. exterior g \<or> bodily g \<or> inherent g \<or> object_good g" "\<not> exterior ultimate" "\<not> bodily ultimate" "\<not> inherent ultimate"
  shows "object_good ultimate \<and> \<not> (\<forall>g. object_good g \<longrightarrow> inherent g)" using assms by blast

lemma a_beneficiary_and_the_good_wished_for_that_beneficiary_can_differ:
  assumes "wishes self self happiness" "wishes self friend money" "self \<noteq> happiness"
  shows "(\<exists>g. wishes self self g \<and> g \<noteq> self) \<and> (\<exists>p. wishes self p money)" using assms by metis

lemma an_inherent_act_of_attainment_can_have_an_extrinsic_perfecting_object:
  assumes "in_soul act" "attains act obj" "\<not> in_soul obj"
  shows "(\<exists>a. in_soul a \<and> attains a obj) \<and> obj \<noteq> act" using assms by auto

lemma augustines_order_of_love_excludes_an_inherent_good_as_the_final_object:
  assumes "\<And>x. in_human x \<Longrightarrow> for_sake x god"
  shows "\<forall>x. in_human x \<longrightarrow> \<not> final_good for_sake x" using assms unfolding final_good_def by blast

lemma a_soul_in_potency_is_ordered_to_its_exercise_as_completion:
  assumes "potential_for soul knowledge" "potential_for soul virtue" "\<And>x y. potential_for x y \<Longrightarrow> ordered_to x y"
  shows "ordered_to soul knowledge \<and> ordered_to soul virtue \<and> \<not> final_good ordered_to soul"
  using assms unfolding final_good_def by blast

lemma limited_inherent_goods_can_coexist_with_attainment_of_an_extrinsic_object:
  assumes inside: "inherent x" and share: "\<And>g. inherent g \<Longrightarrow> participated g"
    and limit: "\<And>g. participated g \<Longrightarrow> \<exists>k. desired k \<and> \<not> supplies g k" and here: "inherent act" and attainment: "attains act ultimate"
  shows "\<not> adequate_good desired supplies x \<and> (\<exists>g. inherent g \<and> attains g ultimate)"
  using particular_soul_good_inadequate[where inherent=inherent and participated=participated and desired=desired and supplies=supplies and g=x, OF inside share limit] here attainment by blast

lemma likeness_to_an_angel_can_mark_a_stage_below_the_common_source:
  assumes "resembles human angel" "serves angel god"
  shows "resembles human angel \<and> \<not> final_good serves angel" using assms unfolding final_good_def by blast

lemma an_ordered_whole_can_transmit_an_ulterior_end_to_its_part:
  assumes "serves human world" "serves world god" "\<And>x y z. serves x y \<Longrightarrow> serves y z \<Longrightarrow> serves x z"
  shows "serves human god \<and> \<not> final_good serves world" using assms unfolding final_good_def by blast

lemma finite_inherent_capacity_is_compatible_with_unbounded_objective_scope:
  fixes cap :: nat
  shows "\<exists>(inherent :: nat \<Rightarrow> bool) (accessible :: nat \<Rightarrow> bool).
    (\<forall>n. inherent n \<longrightarrow> n \<le> cap) \<and> (\<forall>n. accessible n) \<and> (\<forall>k. \<exists>n. k < n \<and> accessible n) \<and> (\<exists>n. accessible n \<and> \<not> inherent n)"
proof -
  have over: "\<exists>n. \<not> n \<le> cap" by (rule exI[of _ "Suc cap"], simp)
  have more: "\<forall>k::nat. \<exists>n. k < n" by (meson lessI)
  show ?thesis by (rule exI[of _ "\<lambda>n. n \<le> cap"], rule exI[of _ "\<lambda>_. True"], use over more in auto)
qed

lemma distinct_life_giving_relations_can_hold_of_the_same_blessed_person:
  assumes "\<And>x. alive x \<Longrightarrow> bodily_source x = soul" "\<And>x. blessed x \<Longrightarrow> beatifying_source x = god"
    "alive p" "blessed p" "soul \<noteq> god"
  shows "bodily_source p = soul \<and> beatifying_source p = god \<and> bodily_source p \<noteq> beatifying_source p" using assms by metis

lemma a_witness_of_complete_satisfaction_identifies_the_object_as_god:
  assumes division: "\<And>g. g = god \<or> created g" and receives: "\<And>g. created g \<Longrightarrow> participated g"
    and limited: "\<And>g. participated g \<Longrightarrow> \<exists>x. desired x \<and> \<not> supplies g x" and presence: "\<exists>g. adequate_good desired supplies g"
  shows "adequate_good desired supplies god \<and> (\<forall>g. adequate_good desired supplies g \<longrightarrow> g = god)"
proof -
  have unique: "\<And>g. adequate_good desired supplies g \<Longrightarrow> g = god"
    by (rule only_god_adequate[where desired=desired and supplies=supplies and god=god and created=created and participated=participated], assumption, rule division, erule receives, erule limited)
  with presence show ?thesis by metis
qed

lemma the_universal_source_can_answer_each_desired_perfection:
  assumes first: "\<forall>x. creature x \<longrightarrow> causes god x" and preexistence: "\<forall>a x f. causes a x \<longrightarrow> has x f \<longrightarrow> has a f \<or> eminent a f"
    and scope: "\<And>f. desirable f \<Longrightarrow> has god f \<or> (\<exists>x. creature x \<and> has x f)"
    and sufficiency: "\<And>f. has god f \<or> eminent god f \<Longrightarrow> can_answer god f"
  shows "\<forall>f. desirable f \<longrightarrow> can_answer god f"
  using perfections_present_in_first_cause[where god=god and creature=creature and causes=causes and has=has and eminent=eminent, OF first preexistence] scope sufficiency by blast

end
