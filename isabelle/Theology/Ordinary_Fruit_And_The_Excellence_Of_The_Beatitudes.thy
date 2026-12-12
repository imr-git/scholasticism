theory Ordinary_Fruit_And_The_Excellence_Of_The_Beatitudes
  imports Moral_Fruits
begin

lemma attributing_the_beatitudes_to_gifts_proves_the_inclusion_in_one_direction:
  fixes beatitude giftAct moved fruit :: "'a \<Rightarrow> bool"
  assumes "\<forall> x. beatitude x \<longrightarrow> giftAct x" "\<forall> x. giftAct x \<longrightarrow> moved x" "\<forall> x. moved x \<longrightarrow> fruit x"
    "fruit ordinary \<and> \<not> beatitude ordinary"
  shows "(\<forall> x. beatitude x \<longrightarrow> fruit x) \<and> \<not> (\<forall> x. fruit x \<longrightarrow> beatitude x)" using assms by blast

lemma coincidence_in_the_homeland_does_not_imply_coincidence_in_the_present:
  shows "\<exists> (fruit :: bool \<Rightarrow> bool \<Rightarrow> bool) (blessed :: bool \<Rightarrow> bool \<Rightarrow> bool).
    (\<forall> x. fruit True x \<longleftrightarrow> blessed True x) \<and> (\<exists> x. fruit True x) \<and>
    (\<exists> x. fruit False x \<and> blessed False x) \<and> (\<exists> x. fruit False x \<and> \<not> blessed False x)"
  by (rule exI[where x="\<lambda>s x. s = False \<or> x = True"], rule exI[where x="\<lambda>s x. x = True"], auto)

lemma a_shared_account_of_delight_leaves_excellence_to_be_established:
  fixes last joy excellent :: "'a \<Rightarrow> bool"
  assumes "last ordinary \<and> joy ordinary" "\<not> excellent ordinary"
  shows "(\<forall> a. (last a \<and> joy a) \<and> excellent a \<longrightarrow> last a \<and> joy a) \<and>
    \<not> (\<forall> a. last a \<and> joy a \<longrightarrow> (last a \<and> joy a) \<and> excellent a)"
  using beatitudes_are_fruits_though_the_converse_fails[where fruitfulWork="\<lambda>a. last a \<and> joy a"
    and excellent=excellent and ordinary=ordinary] assms by blast

lemma distinct_partitions_of_the_same_works_can_coexist:
  shows "\<exists> (byObject :: bool \<times> bool \<Rightarrow> bool) (byDegree :: bool \<times> bool \<Rightarrow> bool).
    (\<exists> x y. byObject x = byObject y \<and> byDegree x \<noteq> byDegree y) \<and>
    (\<exists> x y. byDegree x = byDegree y \<and> byObject x \<noteq> byObject y)"
  apply (rule exI[where x=fst], rule exI[where x=snd], rule conjI)
   apply (rule exI[where x="(False,False)"], rule exI[where x="(False,True)"], simp)
  by (rule exI[where x="(False,False)"], rule exI[where x="(True,False)"], simp)

lemma absolute_perfection_can_identify_the_final_fruit_under_a_common_end:
  fixes absolute :: "'a \<Rightarrow> bool"
  assumes "absolute harvest \<and> absolute happiness" "\<forall> x y. absolute x \<longrightarrow> absolute y \<longrightarrow> x = y"
    "\<not> absolute present"
  shows "harvest = happiness \<and> present \<noteq> harvest" using assms by blast

end
