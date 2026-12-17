theory Remembering_Instances_And_Grasping_Their_Common_Nature
  imports Body_And_Pleasure
begin

lemma a_kind_can_extend_beyond_all_the_particulars_retained_in_an_experience:
  fixes first bound :: nat and remembered :: "nat \<Rightarrow> bool"
  assumes kept: "remembered first" and bounded: "\<And>n. remembered n \<Longrightarrow> n \<le> bound"
  shows "\<exists>kind :: nat \<Rightarrow> bool. kind first \<and> remembered first \<and>
    (\<forall>n. remembered n \<longrightarrow> kind n) \<and> (\<forall>k. \<exists>n. k < n \<and> kind n \<and> \<not> remembered n)"
proof -
  obtain sensed kind :: "nat \<Rightarrow> bool" where all: "\<forall>n. kind n"
    and more: "\<forall>k. \<exists>n. k < n \<and> kind n \<and> \<not> sensed n"
    using no_single_sensed_instance_exhausts_an_unbounded_concepts_extension[of first] by blast
  have beyond: "\<exists>n. k < n \<and> kind n \<and> \<not> remembered n" for k
  proof -
    obtain n where above: "max k bound < n" and member: "kind n" using more by blast
    have "k < n" "bound < n" using above by auto
    then show ?thesis using member bounded by (meson leD)
  qed
  show ?thesis using all kept beyond by blast
qed

end
