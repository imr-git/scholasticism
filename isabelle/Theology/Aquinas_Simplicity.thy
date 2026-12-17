theory Aquinas_Simplicity
  imports Aquinas_Existence
begin

locale composition =
  fixes body matter potential quantitative :: bool
    and substance essence act_of_being :: 'e
    and self_gives_being :: bool and efficient :: "'e \<Rightarrow> bool"
    and species reduced extends_beyond :: "'g \<Rightarrow> bool"
    and accident part_of :: "'e \<Rightarrow> bool" and acts_through_another :: bool
begin

lemma first_is_incorporeal:
  assumes "body \<Longrightarrow> quantitative" "quantitative \<Longrightarrow> potential" "\<not> potential"
  shows "\<not> body" using assms by blast

lemma no_material_composition:
  assumes "matter \<Longrightarrow> potential" "\<not> potential"
  shows "\<not> matter" using assms by blast

lemma subsistent_nature:
  assumes "matter \<Longrightarrow> potential" "\<not> potential" "substance \<noteq> essence \<Longrightarrow> matter"
  shows "substance = essence"
  using no_material_composition[OF assms(1,2)] assms(3) by blast

lemma essence_is_existence:
  assumes "essence \<noteq> act_of_being \<Longrightarrow> self_gives_being \<or> (\<exists>x. efficient x)"
    "\<not> self_gives_being" "\<And>x. \<not> efficient x"
  shows "essence = act_of_being" using assms by blast

lemma outside_every_genus:
  assumes "\<And>g. species g \<Longrightarrow> potential" "\<not> potential"
    "\<And>g. reduced g \<Longrightarrow> \<not> extends_beyond g" "\<And>g. extends_beyond g"
  shows "\<forall>g. \<not> species g \<and> \<not> reduced g" using assms by blast

lemma no_inhering_accident:
  assumes "\<And>a. accident a \<Longrightarrow> potential" "\<not> potential"
  shows "\<forall>a. \<not> accident a" using assms by blast

definition has_composition where
  "has_composition \<longleftrightarrow> quantitative \<or> matter \<or> substance \<noteq> essence \<or> essence \<noteq> act_of_being \<or>
    (\<exists>g. species g) \<or> (\<exists>a. accident a)"

lemma absolutely_simple:
  assumes "\<not> quantitative" "\<not> matter" "substance = essence" "essence = act_of_being"
    "\<And>g. \<not> species g \<and> \<not> reduced g" "\<And>a. \<not> accident a"
  shows "\<not> has_composition" using assms unfolding has_composition_def by blast

lemma first_agent_is_no_part:
  assumes "\<And>w. part_of w \<Longrightarrow> acts_through_another" "\<not> acts_through_another"
  shows "\<forall>w. \<not> part_of w" using assms by blast

end
end
