theory The_Geometer_Who_Also_Knows_Arithmetic
  imports Moral_Habit_Distinctions Aquinas_HumanKnowledge
begin

record bodily_dispositions =
  humour_proportion :: bool
  tissue_proportion :: bool
  member_proportion :: bool

lemma a_change_in_the_proportion_of_members_need_not_change_the_other_two_comparisons:
  shows "\<exists>(a::bodily_dispositions) (b::bodily_dispositions). humour_proportion a \<and>
    humour_proportion a = humour_proportion b \<and> tissue_proportion a = tissue_proportion b \<and>
    member_proportion a \<noteq> member_proportion b"
  apply (rule exI[where x="\<lparr>humour_proportion=True, tissue_proportion=True, member_proportion=False\<rparr>"])
  apply (rule exI[where x="\<lparr>humour_proportion=True, tissue_proportion=True, member_proportion=True\<rparr>"])
  by simp

datatype scientific_work = ConsiderNumber | ConsiderFigure

lemma one_intellect_can_be_the_bearer_of_two_specifically_distinct_sciences:
  fixes intellect :: "'p"
  shows "\<exists>(h::scientific_work) (k::scientific_work). (\<lambda>_::scientific_work. intellect) h =
    (\<lambda>_::scientific_work. intellect) k \<and> h \<noteq> k"
proof -
  have first: "(\<lambda>_::scientific_work. intellect) ConsiderNumber = intellect" by simp
  have second: "(\<lambda>_::scientific_work. intellect) ConsiderFigure = intellect" by simp
  have distinct: "id ConsiderNumber \<noteq> id ConsiderFigure" by simp
  have witness: "(\<lambda>_::scientific_work. intellect) ConsiderNumber = (\<lambda>_::scientific_work. intellect) ConsiderFigure \<and> ConsiderNumber \<noteq> ConsiderFigure"
    by (rule many_habits_in_one_power[where subject="\<lambda>_::scientific_work. intellect" and operation=id
       and h=ConsiderNumber and k=ConsiderFigure and power=intellect, OF first second distinct])
  show ?thesis using witness by blast
qed

lemma the_partition_by_species_can_be_finer_than_the_partition_by_genus:
  fixes genus :: "'s \<Rightarrow> 'g" assumes "a \<noteq> b" "genus a = genus b"
  shows "(\<forall>x y. genus x \<noteq> genus y \<longrightarrow> x \<noteq> y) \<and> \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> genus x \<noteq> genus y)"
  using assms by auto

lemma varying_the_object_can_diversify_operation_with_the_receiver_held_fixed:
  fixes receiver :: "'p"
  shows "\<exists>respond::'p \<Rightarrow> scientific_work \<Rightarrow> scientific_work. respond receiver ConsiderNumber \<noteq> respond receiver ConsiderFigure"
  apply (rule exI[where x="\<lambda>_ w. w"])
  by simp

lemma simultaneous_possession_leaves_the_limit_on_independent_attention_intact:
  fixes a b :: "'e" and t :: "'t" and knows :: "'e \<Rightarrow> bool" and attends :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and atTime :: "'t \<Rightarrow> 'e" and formal :: "'e \<Rightarrow> 'e"
  assumes "knows a \<and> knows b" "formal a \<noteq> formal b" "\<forall>x time. attends x time \<longrightarrow> formal x = atTime time"
  shows "(knows a \<and> knows b) \<and> \<not> (attends a t \<and> attends b t)"
proof -
  have separate: "\<not> (attends a t \<and> attends b t)" by (rule distinct_simultaneous_intelligibles_require_a_common_form[OF assms(2,3)])
  show ?thesis using assms(1) separate by blast
qed

lemma the_vertices_of_an_inscribed_triangle_need_not_exhaust_the_outer_figure:
  shows "(\<forall>v::nat. v < 3 \<longrightarrow> v < 4) \<and> (\<exists>v::nat. v < 4 \<and> \<not> v < 3)"
  by (auto intro!: exI[of _ "3::nat"])

end
