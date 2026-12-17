theory The_Text_On_Retaining_Money_And_The_Peace_Shared_With_Babylon
  imports Wealth_And_Honor The_Soul_And_Its_Object
begin

lemma substituting_money_for_beatitude_in_the_retention_premise_changes_the_comparison:
  fixes money happiness :: "'g" and keep give :: "'g \<Rightarrow> nat"
  assumes possessing: "give happiness < keep happiness" and liberality: "keep money < give money"
  shows "money \<noteq> happiness \<and> \<not> give money < keep money \<and>
    (\<exists>(otherKeep :: 'g \<Rightarrow> nat) (otherGive :: 'g \<Rightarrow> nat). otherGive money < otherKeep money \<and> keep money < give money)"
proof -
  have diff: "money \<noteq> happiness" by (rule the_superiority_of_generous_distribution_distinguishes_wealth_from_happiness[OF possessing liberality])
  have contrast: "\<exists>(otherKeep :: 'g \<Rightarrow> nat) (otherGive :: 'g \<Rightarrow> nat). otherGive money < otherKeep money \<and> keep money < give money"
    by (rule exI[of _ "\<lambda>_. 1"], rule exI[of _ "\<lambda>_. 0"]) (simp add: liberality)
  from diff contrast liberality show ?thesis by auto
qed

lemma one_voice_can_reach_two_hearers_whole_while_the_same_coin_cannot_be_the_exclusive_possession_of_both:
  fixes giver receiver :: "'p" and coin voice :: "'o" and ownsAfter hearsAll :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
  assumes different: "giver \<noteq> receiver" and transferred: "ownsAfter receiver coin"
    and exclusive: "\<And>p q. ownsAfter p coin \<Longrightarrow> ownsAfter q coin \<Longrightarrow> p = q"
    and hear: "hearsAll giver voice \<and> hearsAll receiver voice"
  shows "\<not> ownsAfter giver coin \<and> hearsAll giver voice \<and> hearsAll receiver voice \<and>
    \<not> (\<forall>p q. hearsAll p voice \<longrightarrow> hearsAll q voice \<longrightarrow> p = q)"
  using assms by blast

lemma the_temporary_peace_shared_with_babylon_can_benefit_both_cities_without_settling_their_final_good:
  fixes pilgrims babylon :: "'c" and civicPeace :: "'p" and uses benefits :: "'c \<Rightarrow> 'p \<Rightarrow> bool"
  assumes shared: "uses pilgrims civicPeace \<and> uses babylon civicPeace" and good: "\<And>c. uses c civicPeace \<Longrightarrow> benefits c civicPeace"
    and alienated: "\<not> turnedToGod babylon" and source: "\<And>c. blessed c \<Longrightarrow> turnedToGod c"
  shows "(benefits pilgrims civicPeace \<and> benefits babylon civicPeace) \<and> \<not> blessed babylon \<and>
    \<not> (\<forall>c. benefits c civicPeace \<longrightarrow> blessed c)"
  using assms by blast

end
