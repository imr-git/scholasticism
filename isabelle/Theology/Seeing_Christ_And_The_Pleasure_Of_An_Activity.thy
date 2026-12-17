theory Seeing_Christ_And_The_Pleasure_Of_An_Activity
  imports Delight_And_Its_Object
begin

lemma seeing_the_same_christ_in_humility_does_not_make_that_sight_the_promised_reward:
  fixes witness recipient :: "'p" and christ :: "'o" and vision :: "'g"
    and earthly faceToFace :: "'p \<Rightarrow> 'o \<Rightarrow> bool" and awarded :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and rests delights :: "'p \<Rightarrow> bool"
  assumes saw: "earthly witness christ" and mode: "\<not> faceToFace witness christ"
    and paid: "awarded recipient vision" and whole: "\<And>g. awarded recipient g \<Longrightarrow> g = vision"
    and promised: "\<And>p. awarded p vision \<Longrightarrow> faceToFace p christ"
    and settled: "\<And>p. awarded p vision \<Longrightarrow> rests p" and joy: "\<And>p. rests p \<Longrightarrow> delights p"
  shows "(\<not> (\<forall>p. earthly p christ \<longrightarrow> faceToFace p christ)) \<and> faceToFace recipient christ \<and>
    delights recipient \<and> \<not> (\<exists>g. awarded recipient g \<and> g \<noteq> vision)"
proof -
  have result: "delights recipient \<and> \<not> (\<exists>g. awarded recipient g \<and> g \<noteq> vision)"
    by (rule payment_of_one_entire_reward_can_entail_repose_without_a_second_payment[where p=recipient and vision=vision and awarded=awarded and rests=rests and delights=delights, OF paid whole settled joy])
  show ?thesis using result promised[OF paid] saw mode by blast
qed

lemma one_pleasure_can_favor_music_and_divert_attention_from_an_argument:
  fixes musicJoy :: "'j" and music reasoning :: "'a"
    and proper preferredElsewhere sustains impedes :: "'j \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "proper musicJoy music" "preferredElsewhere musicJoy reasoning"
    "\<And>j a. proper j a \<Longrightarrow> sustains j a" "\<And>j a. preferredElsewhere j a \<Longrightarrow> impedes j a"
    "\<And>j a. sustains j a \<Longrightarrow> \<not> impedes j a"
  shows "music \<noteq> reasoning \<and> sustains musicJoy music \<and> impedes musicJoy reasoning \<and>
    \<not> (\<exists>harmful :: 'j \<Rightarrow> bool. \<forall>j a. impedes j a \<longleftrightarrow> harmful j)"
  using assms by metis

lemma impairment_of_speculation_leaves_the_comparison_with_prudence_undecided:
  shows "(\<exists>speculative practical :: nat. 0 < speculative \<and> practical < speculative) \<and>
    (\<exists>speculative practical :: nat. 0 < speculative \<and> speculative < practical) \<and>
    (\<exists>speculative practical :: nat. speculative < practical \<and> \<not> 0 < speculative)"
proof -
  have a: "(0::nat) < 2 \<and> 1 < (2::nat)" by simp
  have b: "(0::nat) < 1 \<and> 1 < (2::nat)" by simp
  have c: "(0::nat) < 1 \<and> \<not> 0 < (0::nat)" by simp
  show ?thesis using a b c by blast
qed

end
