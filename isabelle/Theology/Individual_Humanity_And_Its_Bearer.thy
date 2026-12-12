theory Individual_Humanity_And_Its_Bearer
  imports Assumable_Nature Lombard_Incarnation
begin

lemma individuating_the_assumed_humanity_cannot_supply_a_second_bearer:
  fixes bears :: "'subject \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes here: "bears word humanity" and onlyBearer: "\<And>s. bears s humanity \<Longrightarrow> s = word"
    and rational: "rational word" and boethius: "\<And>s. rational s \<Longrightarrow> person s"
  shows "(\<exists>s. bears s humanity \<and> person s) \<and> \<not> (\<exists>s. bears s humanity \<and> s \<noteq> word)"
  using assms by blast

lemma unchanged_natural_perfections_can_accompany_different_modes_of_subsistence:
  "\<exists>(essential :: bool \<Rightarrow> bool) (possesses :: bool \<Rightarrow> bool \<Rightarrow> bool) (own :: bool \<Rightarrow> bool).
      (\<forall>u f. essential f \<longrightarrow> possesses u f) \<and> (\<forall>f. possesses False f = possesses True f) \<and>
      own False \<and> \<not> own True \<and> \<not> (\<forall>u. (\<forall>f. essential f \<longrightarrow> possesses u f) \<longrightarrow> own u)"
  by (intro exI[of _ "\<lambda>f. f"] exI[of _ "\<lambda>u f. f"] exI[of _ "\<lambda>u. \<not> u"]; auto)

lemma assuming_flesh_and_soul_together_leaves_no_prior_personal_object:
  fixes prior subsistedApart :: "'subject \<Rightarrow> bool"
  assumes flesh: "takesFlesh" and soul: "takesSoul"
    and priority: "\<And>s. prior s \<Longrightarrow> subsistedApart s"
    and united: "\<And>s. \<not> subsistedApart s"
  shows "(takesFlesh \<and> takesSoul) \<and> \<not> (\<exists>s. prior s)"
proof -
  have "takesFlesh \<and> takesSoul" using flesh soul by blast
  from assumption_excludes_an_antecedent_independent_person[of "takesFlesh \<and> takesSoul" prior subsistedApart]
    this priority united show ?thesis by blast
qed

lemma the_two_grounds_for_the_patristic_locution_leave_its_strict_reading_false:
  fixes has takes :: "'subject \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes take: "takes word humanity" and vesting: "\<And>s n. takes s n \<Longrightarrow> has s n"
    and denotes: "\<And>s. has s humanity \<Longrightarrow> man s" and atTerm: "term word"
    and prior: "\<And>s. antecedent s \<Longrightarrow> \<not> term s"
  shows "(takes word humanity \<and> man word) \<and> \<not> antecedent word"
proof -
  from take vesting denotes atTerm prior have "man word \<and> \<not> antecedent word"
    by (rule concrete_predication_and_the_object_of_assumption)
  with take show ?thesis by blast
qed

lemma a_strict_assumed_man_depends_on_the_hypothesis_of_another_subject:
  "\<exists>bearer :: bool \<Rightarrow> bool \<Rightarrow> bool.
      (\<forall>s. bearer False s \<longrightarrow> s = False) \<and> \<not> (\<exists>s. bearer False s \<and> s \<noteq> False) \<and>
      (bearer True False \<and> (\<exists>s. bearer True s \<and> s \<noteq> False))"
  by (rule exI[of _ "\<lambda>two s. s = False \<or> two"]; auto)

lemma predicating_man_of_the_word_does_not_identify_him_with_peter:
  "\<exists>(human :: bool \<Rightarrow> bool) (natureOf :: bool \<Rightarrow> bool) (taken :: bool \<Rightarrow> bool).
     human False \<and> human True \<and> taken (natureOf False) \<and> \<not> taken (natureOf True) \<and>
     natureOf False \<noteq> natureOf True \<and> \<not> (\<forall>s t. human s \<longrightarrow> human t \<longrightarrow> s = t)"
  by (intro exI[of _ "\<lambda>s. True"] exI[of _ id] exI[of _ "\<lambda>n. n = False"]; auto)

end
