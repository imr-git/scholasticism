theory Lombard_Divine_Unity
  imports Main
begin

lemma genesis_plural_and_one_image:
  assumes "\<exists>p. speaks p \<and> p \<noteq> speaker"
    "\<And>p. speaks p \<Longrightarrow> nature p = model" "speaks speaker"
  shows "\<exists>p. speaks p \<and> p \<noteq> speaker \<and> nature p = nature speaker"
  using assms by metis

lemma baptismal_name_identifies_one_nature:
  assumes "name_of father = invoked" "name_of son = invoked" "name_of spirit = invoked"
    "father \<noteq> son" "father \<noteq> spirit" "son \<noteq> spirit"
  shows "(father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit) \<and>
    (\<exists>n. nature_named (name_of father) = n \<and> nature_named (name_of son) = n \<and>
      nature_named (name_of spirit) = n)"
  using assms by auto

lemma mutable_work_points_beyond_human_art:
  assumes "\<exists>agent. makes agent work" "\<And>agent. human agent \<Longrightarrow> \<not> makes agent work"
    "mutable work" "\<And>x. mutable x \<Longrightarrow> \<not> makes x x"
  shows "\<exists>agent. makes agent work \<and> \<not> human agent \<and> agent \<noteq> work"
  using assms by metis

lemma powers_of_mind_have_equal_scope:
  assumes "\<And>x. intellect x \<Longrightarrow> memory x" "\<And>x. will x \<Longrightarrow> intellect x"
    "\<And>x. memory x \<Longrightarrow> will x"
  shows "\<forall>x. (memory x \<longleftrightarrow> intellect x) \<and> (intellect x \<longleftrightarrow> will x)"
  using assms by blast

lemma first_principles_cannot_be_two:
  assumes "\<And>x a. first x \<Longrightarrow> has x a"
    "\<And>x y. first x \<Longrightarrow> first y \<Longrightarrow> x \<noteq> y \<Longrightarrow> \<exists>a. has y a \<and> \<not> has x a"
  shows "\<forall>x y. first x \<longrightarrow> first y \<longrightarrow> x = y"
  using assms by blast

lemma begotten_is_another_person_of_the_same_nature:
  assumes "begets father son" "\<And>p. \<not> begets p p"
    "\<And>x y. begets x y \<Longrightarrow> nature x = nature y"
  shows "father \<noteq> son \<and> \<not> (nature father \<noteq> nature son)"
  using assms by metis

lemma one_god_collectively_names_the_three:
  assumes "\<And>p. p = father \<or> p = son \<or> p = spirit"
    "nature father = one" "nature son = one" "nature spirit = one"
  shows "\<forall>p. nature p = one \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit"
  using assms by metis

end
