theory Integral_Humanity
  imports Personal_Union
begin

lemma a_real_body_by_three_arguments:
  assumes "human \<Longrightarrow> body" "salvation \<Longrightarrow> dies" "phantom \<Longrightarrow> \<not> dies"
    "phantom \<Longrightarrow> deceives" "\<not> deceives"
  shows "(human \<longrightarrow> body) \<and> (salvation \<longrightarrow> \<not> phantom) \<and> \<not> phantom"
  using assms by blast

lemma likeness_has_two_distinct_uses:
  "\<exists>(bodied :: nat \<Rightarrow> bool) (figures :: nat \<Rightarrow> nat \<Rightarrow> bool) (same_species :: nat \<Rightarrow> nat \<Rightarrow> bool).
    figures 0 1 \<and> \<not> bodied 0 \<and> bodied 1 \<and> same_species 1 2 \<and> bodied 2 \<and>
      \<not> (\<forall>x y. figures x y \<longrightarrow> (bodied x = bodied y))"
  apply (rule exI[of _ "\<lambda>x. x \<noteq> 0"])
  apply (rule exI[of _ "\<lambda>x y. x = 0 \<and> y = 1"])
  apply (rule exI[of _ "\<lambda>(x::nat) (y::nat). x \<noteq> 0 \<and> y \<noteq> 0"])
  by auto

lemma heavenly_matter_fails_three_tests:
  assumes "human \<Longrightarrow> flesh" "celestial \<Longrightarrow> \<not> flesh"
    "celestial \<Longrightarrow> incapable" "incapable \<Longrightarrow> \<not> suffers"
    "shows_flesh \<Longrightarrow> \<not> flesh \<Longrightarrow> deceives"
  shows "(human \<longrightarrow> \<not> celestial) \<and> (suffers \<longrightarrow> \<not> celestial) \<and>
    (shows_flesh \<longrightarrow> \<not> deceives \<longrightarrow> \<not> celestial)"
  using assms by blast

lemma origin_by_power_does_not_fix_material:
  "\<exists>formed_from formed_by guilty penal.
    formed_from True False \<and> formed_by True True \<and> \<not> formed_from True True \<and>
    \<not> guilty True \<and> penal True \<and> \<not> penal False"
  apply (rule exI[of _ "\<lambda>_ m. \<not> m"])
  apply (rule exI[of _ "\<lambda>_ c. c"])
  apply (rule exI[of _ "\<lambda>_. False"])
  apply (rule exI[of _ "\<lambda>t. t"])
  by simp

lemma narrative_affection_requires_a_soul:
  assumes "\<And>r p. history r \<Longrightarrow> about r p \<Longrightarrow> predicated r \<Longrightarrow> experienced p r"
    "\<And>r p. affection r \<Longrightarrow> experienced p r \<Longrightarrow> has_soul p"
    "\<exists>r. history r \<and> about r christ \<and> predicated r \<and> affection r"
  shows "has_soul christ" using assms by blast

datatype omission = Innocent | Alien | Incurable | Despised

lemma the_four_grounds_for_omitting_the_soul_fail:
  assumes "omitted \<Longrightarrow> \<exists>g. ground g" "\<not> ground Innocent" "\<not> ground Alien"
    "\<not> ground Incurable" "\<not> ground Despised"
  shows "\<not> omitted"
proof
  assume omitted
  then obtain g where "ground g" using assms(1) by blast
  then show False using assms(2-5) by (cases g) auto
qed

lemma naming_flesh_and_the_cause_of_its_life:
  assumes "named body" "\<not> named soul" "word_vivifies" "word_vivifies \<Longrightarrow> belongs soul"
  shows "belongs soul \<and> named body \<and> \<not> (\<forall>p. belongs p \<longrightarrow> named p)"
  using assms by blast

lemma wonder_and_healing_require_the_mind:
  assumes "\<exists>e. wonders p e" "\<And>a e. wonders a e \<Longrightarrow> inquires a e"
    "\<And>a e. inquires a e \<Longrightarrow> rational a" "\<And>a. justified a \<Longrightarrow> rational a"
  shows "rational p \<and> (\<forall>a. \<not> rational a \<longrightarrow> \<not> justified a)" using assms by blast

lemma a_present_exemplar_can_perfect_its_image:
  "\<exists>present substitute perfected. present True \<and> \<not> substitute True \<and> perfected True \<and>
    (\<forall>t. present t \<longrightarrow> perfected t) \<and> (\<forall>t. substitute t \<longrightarrow> \<not> present t)"
  apply (rule exI[of _ "\<lambda>t. t"])
  apply (rule exI[of _ "\<lambda>t. \<not> t"])
  apply (rule exI[of _ "\<lambda>t. t"])
  by simp

lemma specifically_human_flesh_requires_a_rational_soul:
  assumes "human_flesh b" "\<And>x. human_flesh x \<Longrightarrow> \<exists>s. forms s x \<and> human_soul s"
    "\<And>s. human_soul s \<Longrightarrow> rational s"
  shows "\<exists>s. forms s b \<and> rational s" using assms by blast

end
