theory The_Same_Love_And_The_Cause_Of_Its_Perfection
  imports Moral_Virtues_In_Glory
begin

lemma removal_of_an_imperfect_condition_need_not_replace_its_individual_bearer:
  fixes early late :: nat
  assumes "early < late"
  shows "let history = (\<lambda>p::bool. if p then (bearer,late) else (bearer,early))
    in fst (history False) = fst (history True) \<and> snd (history False) < snd (history True) \<and>
       history False \<noteq> history True"
  using assms by simp

lemma love_as_such_need_not_require_absence_or_invisibility:
  fixes beloved :: "'g"
  shows "\<exists>love :: (bool \<times> bool) \<Rightarrow> 'g \<Rightarrow> bool. (\<forall>s. love s beloved) \<and>
    \<not> (\<forall>s. love s beloved \<longrightarrow> fst s = False) \<and> \<not> (\<forall>s. love s beloved \<longrightarrow> snd s = False)"
  by (rule exI[where x="\<lambda>s g. g = beloved"], auto simp: split_paired_All all_bool_eq)

lemma the_love_that_survives_is_the_one_already_present_on_the_way:
  assumes now: "way h" and canLove: "lovesPresent h" and compatible: "\<forall>a. lovesPresent a \<longrightarrow> \<not> essentialLack a"
    and consummates: "\<forall>a. way a \<longrightarrow> \<not> essentialLack a \<longrightarrow> glory a"
  shows "(\<exists>a. a = h \<and> way a \<and> glory a) \<and> \<not> essentialLack h"
proof -
  have both: "way h \<and> glory h" by (rule charity_can_be_the_same_love_under_two_conditions[where presentOnWay=way and remainsInGlory=glory and essentiallyLacksObject=essentialLack and lovesPossessed=lovesPresent and charity=h, OF now canLove compatible consummates])
  with canLove compatible show ?thesis by blast
qed

lemma knowledge_on_the_way_and_vision_can_present_the_same_beloved:
  assumes "way \<noteq> glory" "apprehends way = god" "apprehends glory = god" "\<And>s. loves s = apprehends s"
  shows "(way \<noteq> glory \<and> loves way = loves glory) \<and> \<not> (\<forall>x y. loves x = loves y \<longrightarrow> x = y)"
  using assms by metis

lemma growth_under_one_cause_need_not_reach_the_perfection_due_to_vision:
  "\<exists>(grade :: bool \<Rightarrow> nat \<Rightarrow> nat \<times> nat) (lower :: nat \<times> nat \<Rightarrow> nat \<times> nat \<Rightarrow> bool).
     (\<forall>n. lower (grade False n) (grade False (n+1))) \<and>
     (\<forall>n. lower (grade False n) (grade True 0) \<and> grade False n \<noteq> grade True 0)"
  by (rule exI[where x="\<lambda>v n. (if v then (1::nat) else 0,n)"],
      rule exI[where x="\<lambda>a b. fst a < fst b \<or> (fst a = fst b \<and> snd a < snd b)"], simp)

lemma more_perfect_knowledge_can_strengthen_love_even_while_its_terminus_is_identical:
  fixes knowledge love :: "'m \<Rightarrow> nat"
  assumes same: "object way = object glory" and vision: "knowledge way < knowledge glory"
    and causal: "\<And>a b. object a = object b \<Longrightarrow> knowledge a < knowledge b \<Longrightarrow> love a < love b"
  shows "(object way = object glory \<and> love way < love glory) \<and> \<not> (\<forall>a b. object a = object b \<longrightarrow> love a = love b)"
proof -
  have grows: "love way < love glory" by (rule causal[OF same vision])
  show ?thesis using same grows by (metis less_irrefl)
qed

end
