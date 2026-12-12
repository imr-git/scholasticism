theory Charity_And_Joy
  imports Charity_And_Loving
begin

lemma the_continued_good_of_a_beloved_explains_joy_even_at_a_distance:
  fixes wishesGood rejoicesIn :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and preserved :: "'g \<Rightarrow> bool"
    and lover :: "'p"
    and divineGood :: "'g"
  assumes "wishesGood lover divineGood"
    "preserved divineGood"
    "\<forall> p g. wishesGood p g \<longrightarrow> preserved g \<longrightarrow> rejoicesIn p g"
  shows "rejoicesIn lover divineGood"
  using assms by blast

lemma joy_in_divine_goodness_and_sorrow_at_impaired_participation_can_coexist:
  fixes rejoicesInGod obstructedParticipation sorrowForObstacle :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "rejoicesInGod person"
    "obstructedParticipation person"
    "\<forall> p. obstructedParticipation p \<longrightarrow> sorrowForObstacle p"
  shows "rejoicesInGod person \<and> sorrowForObstacle person"
  using assms by blast

lemma fullness_of_joy_in_the_recipient_requires_no_unsatisfied_desire:
  fixes desires attained :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. desires g \<longrightarrow> attained g"
  shows "\<not> (\<exists> g. desires g \<and> \<not> attained g)"
  using assms by blast

lemma joy_can_proceed_from_the_habit_that_already_gives_love:
  fixes produces :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and followsFrom :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and sameGround :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and charity :: "'h"
    and love joy :: "'a"
  assumes "produces charity love"
    "followsFrom joy love"
    "sameGround joy love"
    "\<forall> h a b. produces h a \<longrightarrow> followsFrom b a \<longrightarrow> sameGround b a \<longrightarrow> produces h b"
  shows "produces charity joy"
  using assms by blast

end
