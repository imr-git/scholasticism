theory Three_Ways_Of_Loving_A_Good
  imports Moral_Love Aquinas_RationalChoice
begin

lemma an_inanimate_inclination_can_have_a_known_end_without_knowledge_in_the_inclined_thing:
  fixes fits knows naturallyLoves :: "'b \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fits body place" "\<forall>x e. fits x e \<longrightarrow> knows author e"
    "\<forall>x e. fits x e \<longrightarrow> naturallyLoves x e" "\<not> knows body place" "\<not> vegetative body"
  shows "(naturallyLoves body place \<and> knows author place \<and> \<not> knows body place) \<and>
    \<not> (\<forall>x e. naturallyLoves x e \<longrightarrow> vegetative x) \<and> body \<noteq> author"
  using assms by blast

lemma loving_wisdom_intellectually_leaves_sensory_loves_faculty_determinate:
  fixes intellectuallyLoved sensiblyLoved sensed :: "'e \<Rightarrow> bool"
  assumes "intellectuallyLoved wisdom" "\<not> sensed wisdom" "\<forall>e. sensiblyLoved e \<longrightarrow> sensed e"
  shows "(intellectuallyLoved wisdom \<and> \<not> sensiblyLoved wisdom) \<and>
    (passion_object Love = SimpleGood \<and> faculty_of Love = Concupiscible) \<and>
    \<not> (\<forall>e. intellectuallyLoved e \<longrightarrow> sensiblyLoved e)"
  using assms sensitive_love_concupiscible by blast

lemma love_can_cause_fear_across_the_two_sensitive_appetites:
  assumes "arisesFrom Fear Love"
  shows "arisesFrom Fear Love \<and> faculty_of Fear \<noteq> faculty_of Love \<and>
    \<not> (\<forall>p q. arisesFrom p q \<longrightarrow> faculty_of p = faculty_of q)"
proof -
  have distinct: "faculty_of Fear \<noteq> faculty_of Love" by simp
  from distinct assms show ?thesis by blast
qed

lemma a_sensitive_inclination_can_be_felt_in_a_person_who_withholds_consent:
  fixes felt carriedOut consented :: "'e \<Rightarrow> bool"
  assumes "felt urge" "\<not> consented urge" "\<forall>x. carriedOut x \<longrightarrow> consented x"
  shows "(felt urge \<and> \<not> carriedOut urge) \<and> \<not> (\<forall>x. felt x \<longrightarrow> carriedOut x)"
proof -
  have response: "felt urge \<and> \<not> carriedOut urge"
    by (rule sensitive_urge_alone_does_not_command_human_action[where felt=felt and enacted=carriedOut and consented=consented and urge=urge, OF assms])
  from response show ?thesis by blast
qed

datatype appetite_mode = NaturalInclination | SensitiveInclination | RationalInclination

definition source_of_inclination :: "bool \<Rightarrow> bool \<Rightarrow> appetite_mode" where
  "source_of_inclination own judgment =
    (if own then (if judgment then RationalInclination else SensitiveInclination) else NaturalInclination)"

lemma the_three_appetites_are_distinguished_by_the_ground_of_their_inclination:
  "(source_of_inclination own judgment = NaturalInclination \<longleftrightarrow> own = False) \<and>
   (source_of_inclination own judgment = SensitiveInclination \<longleftrightarrow> own = True \<and> judgment = False) \<and>
   (source_of_inclination own judgment = RationalInclination \<longleftrightarrow> own = True \<and> judgment = True)"
  by (auto simp: source_of_inclination_def split: if_splits)

end
