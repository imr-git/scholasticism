theory Augustines_Two_Cases_Of_Endurance_And_Varros_Natural_Goods
  imports Order_Of_Ends
begin

lemma catiline_and_the_apostles_cannot_be_judged_from_the_shared_outward_hardship_alone:
  fixes apostolic catilines :: "'a" and outward :: "'a \<Rightarrow> 'k" and goal :: "'a \<Rightarrow> 'g"
    and worthy unworthy :: "'g \<Rightarrow> bool" and praised blamed :: "'a \<Rightarrow> bool"
  assumes same: "outward apostolic = outward catilines" and praise: "\<And>a. praised a \<longleftrightarrow> worthy (goal a)"
    and blame: "\<And>a. blamed a \<longleftrightarrow> unworthy (goal a)" and opposite: "\<And>g. unworthy g \<Longrightarrow> \<not> worthy g"
    and restraint: "worthy (goal apostolic)" and indulgence: "unworthy (goal catilines)"
  shows "praised apostolic \<and> blamed catilines \<and> \<not> (\<exists>verdict :: 'k \<Rightarrow> bool. \<forall>a. praised a \<longleftrightarrow> verdict (outward a))"
proof -
  have judgments: "praised apostolic \<and> blamed catilines \<and> apostolic \<noteq> catilines"
    by (rule opposed_evaluations_from_the_intended_end_distinguish_the_work_in_that_respect[where a=apostolic and b=catilines and goal=goal and praiseworthy=worthy and blameworthy=unworthy and praise_from_end=praised and blame_from_end=blamed, OF praise blame opposite restraint indulgence])
  from judgments same praise opposite indulgence show ?thesis by metis
qed

lemma varros_first_goods_of_nature_include_both_pleasure_and_repose_and_extend_beyond_them:
  fixes joy rest integrity :: "'g" and pleasure repose natural :: "'g \<Rightarrow> bool"
  assumes joyful: "pleasure joy" and restful: "repose rest" and first: "\<forall>g. pleasure g \<or> repose g \<longrightarrow> natural g"
    and soundness: "natural integrity \<and> \<not> pleasure integrity \<and> \<not> repose integrity"
  shows "(natural joy \<and> natural rest) \<and> (\<exists>g. natural g \<and> \<not> (pleasure g \<or> repose g)) \<and>
    \<not> (\<forall>g. natural g \<longleftrightarrow> pleasure g \<or> repose g)"
  using assms by blast

lemma measuring_each_good_individually_and_bounding_a_whole_distribution_make_different_claims:
  fixes bound :: nat
  shows "(\<exists>magnitude :: nat \<Rightarrow> nat. (\<forall>n. \<exists>k. magnitude n = k) \<and> \<not> (\<exists>b. \<forall>n. magnitude n \<le> b)) \<and>
    (\<exists>actual :: nat \<Rightarrow> bool. actual bound \<and> \<not> actual (Suc bound) \<and> (\<forall>n. actual n \<longrightarrow> n \<le> bound))"
proof -
  have unbounded: "\<not> (\<exists>b :: nat. \<forall>n. n \<le> b)" proof
    assume "\<exists>b :: nat. \<forall>n. n \<le> b"
    then obtain b :: nat where all: "\<forall>n. n \<le> b" by blast
    have "Suc b \<le> b" using all by blast
    then show False by simp
  qed
  have first: "\<exists>magnitude :: nat \<Rightarrow> nat. (\<forall>n. \<exists>k. magnitude n = k) \<and> \<not> (\<exists>b. \<forall>n. magnitude n \<le> b)"
    by (rule exI[of _ id]) (simp add: unbounded)
  from first a_measured_actual_distribution_can_leave_the_further_possible_open[of bound] show ?thesis by blast
qed

end
