theory The_First_Step_Of_Wisdom_And_The_Order_Of_Difficult_Matters
  imports Moral_Gifts
begin

lemma being_required_as_a_first_step_does_not_make_fear_the_greatest_perfection:
  shows "\<exists>(stage :: bool \<Rightarrow> nat) (dignity :: bool \<Rightarrow> nat).
    stage False < stage True \<and> dignity False < dignity True \<and> \<not> (\<forall>a b. stage a < stage b \<longrightarrow> dignity b \<le> dignity a)"
  by (rule exI[where x="\<lambda>done. if done then 1 else 0"], rule exI[where x="\<lambda>done. if done then 1 else 0"], auto)

lemma pietys_use_in_every_matter_and_its_superiority_to_exercise_do_not_rank_it_above_every_gift:
  shows "\<exists>(useful :: nat \<Rightarrow> bool \<Rightarrow> bool). \<exists>(dignity :: nat \<Rightarrow> nat).
    (\<forall>setting. useful 1 setting) \<and> (useful 0 True \<and> \<not> useful 0 False) \<and> dignity 0 < dignity 1 \<and> \<not> (\<forall>g. dignity g \<le> dignity 1)"
proof -
  have above: "\<not> (\<forall>g::nat. g \<le> 1)" by (intro notI, drule spec[where x=2], simp)
  show ?thesis using above by (rule_tac x="\<lambda>g s. g = 1 \<or> s" in exI, rule_tac x=id in exI, simp)
qed

lemma a_prophetic_descent_and_an_evangelical_ascent_preserve_the_same_seven_stages:
  shows "rev [WisdomGift,UnderstandingGift,CounselGift,FortitudeGift,KnowledgeGift,PietyGift,FearGift]
    = [FearGift,PietyGift,KnowledgeGift,FortitudeGift,CounselGift,UnderstandingGift,WisdomGift] \<and>
    set [WisdomGift,UnderstandingGift,CounselGift,FortitudeGift,KnowledgeGift,PietyGift,FearGift]
    = set [FearGift,PietyGift,KnowledgeGift,FortitudeGift,CounselGift,UnderstandingGift,WisdomGift]"
  by auto

lemma ranking_the_office_and_ranking_the_obstacle_do_not_induce_one_order_on_the_gifts:
  fixes giftOffice difficult :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "giftOffice piety fortitude" "difficult fortitude piety" "\<And>a b. difficult a b \<Longrightarrow> \<not> difficult b a"
  shows "\<not> (\<forall>a b. giftOffice a b \<longleftrightarrow> difficult a b) \<and> (giftOffice piety fortitude \<and> \<not> difficult piety fortitude)"
  using ranking_by_difficulty_can_reverse_ranking_by_office[where higherOffice=giftOffice and harderMatter=difficult and piety=piety and fortitude=fortitude] assms by blast

lemma deliberation_confined_to_arduous_cases_and_judgment_in_all_cases_have_different_ranges:
  fixes arduous counsel judges :: "'m \<Rightarrow> bool"
  assumes "\<not> arduous ordinary" "\<And>x. counsel x \<Longrightarrow> arduous x" "\<And>x. judges x" "counsel difficult"
  shows "(judges ordinary \<and> \<not> counsel ordinary) \<and> (judges difficult \<and> counsel difficult) \<and> \<not> (\<forall>x. judges x \<longrightarrow> counsel x)"
  using assms by blast

lemma the_director_of_an_arduous_act_can_be_grouped_with_its_executor:
  fixes directs executes :: "'g \<Rightarrow> 'c \<Rightarrow> bool" and difficultCase :: "'c \<Rightarrow> bool"
  assumes "directs counsel danger \<and> directs knowledge ordinary" "executes fortitude danger \<and> executes piety ordinary" "difficultCase danger \<and> \<not> difficultCase ordinary"
  shows "(\<exists>c. difficultCase c \<and> directs counsel c \<and> executes fortitude c) \<and>
    (\<exists>c. \<not> difficultCase c \<and> directs knowledge c \<and> executes piety c) \<and> danger \<noteq> ordinary"
  using assms by blast

lemma placing_counsel_in_ordinary_matters_would_change_the_premises_of_the_printed_comparison:
  fixes common arduous counsel :: "'c \<Rightarrow> bool"
  assumes "\<And>x. common x \<Longrightarrow> \<not> arduous x" "\<And>x. counsel x \<Longrightarrow> arduous x"
  shows "\<not> (\<exists>x. common x \<and> counsel x)" using assms by blast

end
