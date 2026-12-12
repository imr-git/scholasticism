theory Aquinas_Processions
  imports Aquinas_Power
begin

lemma revealed_procession_is_immanent:
  fixes word :: "'e"
    and proceeds external immanent :: "'e \<Rightarrow> bool"
  assumes "proceeds word"
      "(\<forall> x. proceeds x \<longrightarrow> external x \<or> immanent x)"
      "\<not> external word"
  shows "proceeds word \<and> immanent word"
  using assms by blast

lemma the_word_proceeds_by_generation:
  fixes word :: "'e"
    and livingFrom likeness sharesNature generation :: "'e \<Rightarrow> bool"
  assumes "livingFrom word"
      "likeness word"
      "sharesNature word"
      "(\<forall> x. livingFrom x \<longrightarrow> likeness x \<longrightarrow> sharesNature x \<longrightarrow> generation x)"
  shows "generation word"
  using assms by blast

lemma two_distinct_processions_from_distinct_termini:
  fixes son spirit :: "'e"
    and verbal loving :: "'f"
    and terminus :: "'f \<Rightarrow> 'e"
    and procession :: "'f \<Rightarrow> bool"
  assumes "procession verbal"
      "procession loving"
      "terminus verbal = son"
      "terminus loving = spirit"
      "son \<noteq> spirit"
  shows "procession verbal \<and> procession loving \<and> verbal \<noteq> loving"
  using assms by metis

lemma procession_of_love_is_not_generation:
  fixes love :: "'e"
    and asLikeness asInclination generated :: "'e \<Rightarrow> bool"
  assumes "asInclination love"
      "(\<forall> x. asInclination x \<longrightarrow> \<not> asLikeness x)"
      "(\<forall> x. generated x \<longrightarrow> asLikeness x)"
  shows "\<not> generated love"
  using assms by blast

lemma only_word_and_love_as_immanent_origins:
  fixes word love :: "'e"
    and procession intellectual voluntary :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. procession p \<longrightarrow> intellectual p \<or> voluntary p)"
      "(\<forall> p. intellectual p \<longrightarrow> p = word)"
      "(\<forall> p. voluntary p \<longrightarrow> p = love)"
      "word \<noteq> love"
  shows "word \<noteq> love \<and> ((\<forall> p. procession p \<longrightarrow> p = word \<or> p = love))"
  using assms by blast

lemma real_relations_from_origins_in_the_same_nature:
  fixes source proceeding :: "'e"
    and nature :: "'e \<Rightarrow> 'f"
    and proceedsFrom sharesOrder reallyRelated :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "proceedsFrom proceeding source"
      "nature proceeding = nature source"
      "(\<forall> x y. proceedsFrom x y \<longrightarrow> nature x = nature y \<longrightarrow> sharesOrder x y)"
      "(\<forall> x y. sharesOrder x y \<longrightarrow> reallyRelated x y \<and> reallyRelated y x)"
  shows "reallyRelated proceeding source \<and> reallyRelated source proceeding"
  using assms by blast

lemma one_reality_under_absolute_and_relative_accounts:
  fixes essence relationTerm :: "'f"
    and reality :: "'f \<Rightarrow> 'e"
    and account :: "'f \<Rightarrow> 'g"
    and impliesOpposite :: "'g \<Rightarrow> bool"
  assumes "reality relationTerm = reality essence"
      "impliesOpposite (account relationTerm)"
      "\<not> impliesOpposite (account essence)"
  shows "reality relationTerm = reality essence \<and> account relationTerm \<noteq> account essence"
  using assms by metis

lemma opposed_relations_distinguish_without_dividing_essence:
  fixes a b :: "'e"
    and essence :: "'e \<Rightarrow> 'f"
    and opposed :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "opposed a b"
      "(\<forall> x. \<not> opposed x x)"
      "essence a = essence b"
  shows "a \<noteq> b \<and> essence a = essence b"
  using assms by blast

lemma four_relations_of_two_two_sided_origins:
  fixes atSide :: "bool \<Rightarrow> bool \<Rightarrow> 'e"
    and realRelation :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p s. realRelation (atSide p s))"
      "(\<forall> r. realRelation r \<longrightarrow> (\<exists> p s. r = atSide p s))"
      "(\<forall> p s q t. atSide p s = atSide q t \<longrightarrow> p = q \<and> s = t)"
  shows "((\<forall> p s. realRelation (atSide p s))) \<and> ((\<forall> p s q t. atSide p s = atSide q t \<longleftrightarrow> p = q \<and> s = t)) \<and> ((\<forall> r. realRelation r \<longrightarrow> r = atSide False False \<or> r = atSide False True \<or> r = atSide True False \<or> r = atSide True True))"
  proof -
  have coverage: "\<And>r. realRelation r \<Longrightarrow> r = atSide False False \<or> r = atSide False True \<or> r = atSide True False \<or> r = atSide True True"
  proof -
    fix r assume "realRelation r"
    then obtain p s where "r = atSide p s" using assms(2) by blast
    then show "r = atSide False False \<or> r = atSide False True \<or> r = atSide True False \<or> r = atSide True True" by (cases p; cases s; auto)
  qed
  have labels: "\<And>p s q t. atSide p s = atSide q t \<longleftrightarrow> p = q \<and> s = t"
  proof -
    fix p s q t
    show "atSide p s = atSide q t \<longleftrightarrow> p = q \<and> s = t"
    proof
      assume eq: "atSide p s = atSide q t"
      show "p = q \<and> s = t" by (rule assms(3)[rule_format, OF eq])
    next
      assume "p = q \<and> s = t"
      then show "atSide p s = atSide q t" by simp
    qed
  qed
  show ?thesis by (intro conjI allI impI; (rule assms(1)[rule_format] | rule labels | erule coverage))
qed

end
