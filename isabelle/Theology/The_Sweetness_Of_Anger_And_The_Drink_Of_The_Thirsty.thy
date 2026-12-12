theory The_Sweetness_Of_Anger_And_The_Drink_Of_The_Thirsty
  imports Moral_Anger_Effects Moral_Sorrow_Remedies
begin

lemma grief_at_the_injury_and_joy_at_imagined_redress_can_have_distinct_objects:
  fixes grieves enjoys :: "'o \<Rightarrow> bool"
  assumes hurt: "grieves injury" and hope: "enjoys redress" and contrary: "\<forall>x. grieves x \<longrightarrow> \<not> enjoys x"
  shows "injury \<noteq> redress \<and> (\<exists>x. grieves x) \<and> (\<exists>x. enjoys x)"
  using assms by blast

lemma hope_and_repeated_thought_can_present_redress_before_the_grievance_is_settled:
  fixes hopes dwells presented enjoys actual settled :: "'e \<Rightarrow> bool"
  assumes byHope: "\<forall>x. hopes x \<longrightarrow> presented x" and byThought: "\<forall>x. dwells x \<longrightarrow> presented x"
    and sweet: "\<forall>x. presented x \<longrightarrow> enjoys x" and requires: "\<forall>x. settled x \<longrightarrow> actual x"
    and anticipation: "hopes e \<or> dwells e" and absent: "\<not> actual e"
  shows "enjoys e \<and> \<not> settled e \<and> \<not> (\<forall>x. enjoys x \<longrightarrow> actual x)"
proof -
  have here: "presented e" using byHope byThought anticipation by blast
  have incomplete: "enjoys e \<and> \<not> settled e"
    by (rule imagined_redress_gives_incomplete_delight[OF here sweet absent requires])
  then show ?thesis using absent by blast
qed

lemma the_pleasure_of_fulfilled_redress_can_calm_an_anger_which_anticipated_pleasure_accompanies:
  fixes actual full enjoys sad angry :: "'e \<Rightarrow> bool"
  assumes attained: "actual after" and finish: "\<forall>x. actual x \<longrightarrow> full x"
    and joy: "\<forall>x. full x \<longrightarrow> enjoys x" and ends: "\<forall>x. full x \<longrightarrow> \<not> sad x"
    and depends: "\<forall>x. angry x \<longrightarrow> sad x" and prospect: "enjoys before \<and> angry before"
  shows "(enjoys after \<and> \<not> angry after) \<and> (sad before \<and> before \<noteq> after) \<and> \<not> (\<forall>x. enjoys x \<longrightarrow> \<not> angry x)"
  using assms by blast

lemma greater_thirst_can_make_the_same_drink_more_pleasant_as_a_remedy:
  fixes pleasant repose relievesSorrow :: "'e \<Rightarrow> bool" and drink :: "'e \<Rightarrow> 'g"
    and need feltPleasure :: "'e \<Rightarrow> nat"
  assumes rest1: "\<And>x. pleasant x \<Longrightarrow> repose x" and rest2: "\<And>x. repose x \<Longrightarrow> relievesSorrow x"
    and same: "drink thirsty = drink other" and both: "pleasant thirsty \<and> pleasant other"
    and greater: "need other < need thirsty"
    and remedy: "\<forall>a b. drink a = drink b \<longrightarrow> relievesSorrow a \<longrightarrow> relievesSorrow b \<longrightarrow> need b < need a \<longrightarrow> feltPleasure b < feltPleasure a"
  shows "feltPleasure other < feltPleasure thirsty \<and> \<not> (\<forall>a b. drink a = drink b \<longrightarrow> feltPleasure a = feltPleasure b)"
proof -
  interpret rest: Moral_Sorrow_Remedies.account pleasant repose relievesSorrow by (unfold_locales; fact)
  have first: "relievesSorrow thirsty" using both rest.pleasure_as_rest by blast
  have second: "relievesSorrow other" using both rest.pleasure_as_rest by blast
  have more: "feltPleasure other < feltPleasure thirsty" using remedy same first second greater by blast
  then show ?thesis using same by (metis less_irrefl)
qed

lemma a_pleasure_which_heads_off_anger_and_one_caused_by_anger_have_different_positions:
  fixes pleasant preventsSorrow preventsAnger fromAnger :: "'e \<Rightarrow> bool"
  assumes first: "pleasant prior \<and> preventsSorrow prior" and second: "pleasant later \<and> fromAnger later"
    and blocks: "\<forall>x. preventsSorrow x \<longrightarrow> preventsAnger x" and sameEpisode: "\<forall>x. fromAnger x \<longrightarrow> \<not> preventsAnger x"
  shows "preventsAnger prior \<and> \<not> preventsAnger later \<and> prior \<noteq> later \<and> \<not> (\<forall>x. pleasant x \<longrightarrow> preventsAnger x)"
  using assms by blast

lemma the_sweetness_of_achilles_anger_can_coexist_with_his_wish_to_be_free_of_it:
  fixes tastesSweet wantsGone endorsed :: "'e \<Rightarrow> bool"
  assumes experience: "tastesSweet quarrel" and regret: "wantsGone quarrel" and repudiation: "\<forall>x. wantsGone x \<longrightarrow> \<not> endorsed x"
  shows "(tastesSweet quarrel \<and> wantsGone quarrel) \<and> \<not> (\<forall>x. tastesSweet x \<longrightarrow> endorsed x)"
  using assms by blast

end
