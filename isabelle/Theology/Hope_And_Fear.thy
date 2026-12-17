theory Hope_And_Fear
  imports Hope_In_Its_Subjects
begin

lemma fearing_separation_can_presuppose_loving_the_good:
  fixes valued :: "'g \<Rightarrow> bool"
    and loses :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and fearedAsLoss :: "'e \<Rightarrow> bool"
    and separation :: "'e"
    and divineGood :: "'g"
  assumes "valued divineGood"
    "loses separation divineGood"
    "\<forall> e g. loses e g \<longrightarrow> valued g \<longrightarrow> fearedAsLoss e"
  shows "fearedAsLoss separation"
  using assms by blast

record fear_motives =
  fear_penalty :: bool
  fear_offense :: bool

definition mixed_motives :: "fear_motives \<Rightarrow> bool" where
  "mixed_motives f \<longleftrightarrow> fear_penalty f \<and> fear_offense f"

lemma fearing_both_penalty_and_offense_excludes_a_penalty_only_description:
  assumes "mixed_motives f"
  shows "\<not> (fear_penalty f \<and> \<not> fear_offense f)"
  using assms unfolding mixed_motives_def by blast

lemma fear_of_losing_a_worldly_end_inherits_its_disorder:
  fixes finalWorldly :: "'g \<Rightarrow> bool"
    and arisesFromLoveOf :: "'f \<Rightarrow> 'g \<Rightarrow> bool"
    and disordered :: "'f \<Rightarrow> bool"
    and fear :: "'f"
    and temporal :: "'g"
  assumes "finalWorldly temporal"
    "arisesFromLoveOf fear temporal"
    "\<forall> f g. arisesFromLoveOf f g \<longrightarrow> finalWorldly g \<longrightarrow> disordered f"
  shows "disordered fear"
  using assms by blast

lemma one_can_avoid_a_penalty_without_treating_it_as_the_chief_evil:
  fixes fearsPenalty makesPenaltyChief :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "fearsPenalty person"
    "\<not> makesPenaltyChief person"
  shows "\<not> (\<forall> x. fearsPenalty x \<longrightarrow> makesPenaltyChief x)"
  using assms by blast

lemma penalty_and_offense_distinguish_the_formal_objects_of_fear:
  fixes objectOf :: "'f \<Rightarrow> 'e"
    and servile filial :: "'f"
    and penalty fault :: "'e"
  assumes "objectOf servile = penalty"
    "objectOf filial = fault"
    "penalty \<noteq> fault"
  shows "servile \<noteq> filial"
  using assms by metis

lemma a_penalty_can_be_feared_under_charity_as_a_subordinate_evil:
  fixes inCharity fearsPenalty makesPenaltyChief :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "inCharity person"
    "fearsPenalty person"
    "\<forall> x. inCharity x \<longrightarrow> \<not> makesPenaltyChief x"
  shows "fearsPenalty person \<and> \<not> makesPenaltyChief person"
  using assms by blast

lemma a_first_operation_and_a_first_principle_have_different_roles:
  fixes suppliesArticles initiatesPractice :: "'r \<Rightarrow> bool"
    and faith fear :: "'r"
  assumes "suppliesArticles faith"
    "initiatesPractice fear"
    "\<not> suppliesArticles fear"
  shows "faith \<noteq> fear \<and> initiatesPractice fear"
  using assms by metis

lemma initial_and_perfect_filial_fear_can_differ_only_in_state:
  fixes objectOf :: "'f \<Rightarrow> 'e"
    and degree :: "'f \<Rightarrow> 'd"
    and beginning mature :: "'f"
  assumes "objectOf beginning = objectOf mature"
    "degree beginning \<noteq> degree mature"
  shows "beginning \<noteq> mature \<and> objectOf beginning = objectOf mature"
  using assms by metis

lemma reverence_disposes_one_to_be_moved_by_the_spirit:
  fixes reveres withdraws disposed :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "reveres person"
    "\<forall> x. reveres x \<longrightarrow> \<not> withdraws x"
    "\<forall> x. reveres x \<longrightarrow> \<not> withdraws x \<longrightarrow> disposed x"
  shows "disposed person"
  using assms by blast

lemma greater_love_can_increase_fear_of_offense_while_lowering_fear_of_penalty:
  fixes strongerLove greaterFilial lessPenal :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and early late :: "'s"
  assumes "strongerLove late early"
    "\<forall> x y. strongerLove x y \<longrightarrow> greaterFilial x y"
    "\<forall> x y. strongerLove x y \<longrightarrow> lessPenal x y"
  shows "greaterFilial late early \<and> lessPenal late early"
  using assms by blast

lemma secure_beatitude_excludes_anxiety_while_preserving_reverence:
  fixes secure expectsPenalty reveres :: "'a \<Rightarrow> bool"
    and blessed :: "'a"
  assumes "secure blessed"
    "\<forall> x. secure x \<longrightarrow> \<not> expectsPenalty x"
    "reveres blessed"
  shows "reveres blessed \<and> \<not> expectsPenalty blessed"
  using assms by blast

lemma reverent_submission_can_displace_inflated_self_estimation:
  fixes reveres submits inflatesSelf :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "reveres person"
    "\<forall> x. reveres x \<longrightarrow> submits x"
    "\<forall> x. submits x \<longrightarrow> \<not> inflatesSelf x"
  shows "\<not> inflatesSelf person"
  using assms by blast

end
