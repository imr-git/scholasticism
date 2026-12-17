theory Lombard_Things_And_Signs
  imports Main
begin

lemma things_extend_beyond_signs:
  assumes "\<And>x. sign x \<Longrightarrow> thing x" "\<exists>x. thing x \<and> \<not> sign x"
  shows "(\<forall>x. sign x \<longrightarrow> thing x) \<and> \<not> (\<forall>x. thing x \<longrightarrow> sign x)"
  using assms by blast

lemma virtue_can_be_loved_for_itself_without_final_enjoyment:
  assumes "loved_for_itself virtue" "referred virtue beatitude" "beatitude \<noteq> virtue"
    "\<And>x y. enjoyed x \<Longrightarrow> referred x y \<Longrightarrow> y = x"
  shows "loved_for_itself virtue \<and> \<not> enjoyed virtue"
  using assms by blast

lemma loving_a_neighbor_in_god:
  assumes "loved neighbor" "end_of_love neighbor = god" "god \<noteq> neighbor"
  shows "loved neighbor \<and> end_of_love neighbor \<noteq> neighbor"
  using assms by auto

lemma divine_use_from_independence:
  assumes loves "loves \<longrightarrow> uses \<or> enjoys" "enjoys \<longrightarrow> needs" "\<not> needs"
  shows "uses \<and> \<not> enjoys"
  using assms by blast

lemma making_has_wider_scope_than_creation:
  assumes "from_matter work" "\<not> from_nothing work"
  shows "(\<forall>a. from_nothing a \<longrightarrow> (from_nothing a \<or> from_matter a)) \<and>
    (\<exists>a. (from_nothing a \<or> from_matter a) \<and> \<not> from_nothing a)"
  using assms by blast

datatype person = Father | Son | Spirit

lemma common_work_personal_assumption:
  "\<exists>effects_for :: person \<Rightarrow> person \<Rightarrow> bool.
    (\<forall>agent. effects_for agent Son) \<and>
    (\<forall>recipient. (\<exists>agent. effects_for agent recipient) \<longleftrightarrow> recipient = Son)"
  by (rule exI[of _ "\<lambda>_ recipient. recipient = Son"]) simp

end
