theory Boethius_On_Sharing_Happiness_And_Augustine_On_Enjoyment
  imports Participation_And_Attainment
begin

lemma two_complete_goods_are_one_if_distinct_goods_differ_in_a_perfection:
  fixes has :: "'g \<Rightarrow> 'k \<Rightarrow> bool"
  assumes first: "\<And>k. has x k" and second: "\<And>k. has y k"
    and difference: "x \<noteq> y \<Longrightarrow> \<exists>k. (has x k \<and> \<not> has y k) \<or> (has y k \<and> \<not> has x k)"
  shows "x = y" using first second difference by blast

lemma distinct_subjects_can_agree_in_every_registered_good_making_perfection:
  shows "\<exists>(has :: bool \<Rightarrow> unit \<Rightarrow> bool) x y.
    x \<noteq> y \<and> (\<forall>k. has x k) \<and> (\<forall>k. has y k)"
  by (rule exI[where x="\<lambda>_ _. True"], rule exI[where x=True], rule exI[where x=False], simp)

lemma a_single_underived_good_admits_distinct_recipients_of_its_beatitude:
  shows "\<exists>(essential :: nat \<Rightarrow> bool) (created :: nat \<Rightarrow> bool) (shares :: nat \<Rightarrow> nat \<Rightarrow> bool).
    (\<forall>g. essential g \<longleftrightarrow> g = 0) \<and>
    (\<forall>n. shares (Suc n) 0 \<and> created (Suc n) \<and> \<not> essential (Suc n)) \<and>
    (\<forall>n m. n \<noteq> m \<longrightarrow> Suc n \<noteq> Suc m)"
proof -
  let ?E = "\<lambda>x :: nat. x = 0"
  let ?C = "\<lambda>x :: nat. x \<noteq> 0"
  let ?S = "\<lambda>x y :: nat. x \<noteq> 0 \<and> y = 0"
  have gift: "?C (Suc n) \<and> \<not> ?E (Suc n) \<and> Suc n \<noteq> 0" for n
    by (rule essential_beatitude_and_its_received_participation_have_distinct_bearers[where god="0::nat" and gift="Suc n" and essential="?E" and created="?C" and shares="?S"], auto)
  show ?thesis
    apply (rule exI[where x="?E"], rule exI[where x="?C"], rule exI[where x="?S"])
    using gift by auto
qed

lemma a_good_that_helps_toward_happiness_need_not_itself_be_an_object_of_final_enjoyment:
  assumes enjoy: "toEnjoy endGood" and original: "\<And>g. toEnjoy g \<Longrightarrow> makesBlessed g"
    and on_way: "helps aid" and use_alone: "\<not> toEnjoy aid"
  shows "makesBlessed endGood \<and> aid \<noteq> endGood \<and> \<not> (\<forall>g. helps g \<longrightarrow> toEnjoy g)"
  using assms by blast

end
