theory Faith_Effects
  imports Faith_Cause
begin

lemma judgment_of_punishment_and_love_of_god_ground_different_fears:
  fixes expectsPenalty lovesDivineGood servileFear filialFear :: "'a \<Rightarrow> bool"
    and a b :: "'a"
  assumes "expectsPenalty a"
    "lovesDivineGood b"
    "\<forall> x. expectsPenalty x \<longrightarrow> servileFear x"
    "\<forall> x. lovesDivineGood x \<longrightarrow> filialFear x"
  shows "servileFear a \<and> filialFear b"
  using assms by blast

lemma faith_begins_the_upward_movement_of_purification:
  fixes beginsPurification turnsToGod believes :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "beginsPurification a"
    "\<forall> x. beginsPurification x \<longrightarrow> turnsToGod x"
    "\<forall> x. turnsToGod x \<longrightarrow> believes x"
  shows "believes a"
  using assms by blast

end
