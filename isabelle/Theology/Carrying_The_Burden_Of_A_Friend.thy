theory Carrying_The_Burden_Of_A_Friend
  imports Relief_And_The_Memory_Of_A_Lost_Friend The_Praise_Of_Another_And_The_Joy_Of_John
begin

lemma imagining_a_burden_shared_can_change_what_is_borne_without_dividing_the_loss:
  fixes original felt :: "'c \<Rightarrow> nat" and seesCompanion expectsHelp :: "'c \<Rightarrow> bool"
  assumes sameLoss: "original alone = original accompanied" and friend: "seesCompanion accompanied"
    and solidarity: "\<And>c. seesCompanion c \<Longrightarrow> expectsHelp c"
    and comparison: "expectsHelp accompanied \<Longrightarrow> felt accompanied < felt alone"
  shows "(original alone = original accompanied \<and> felt accompanied < felt alone) \<and> \<not> (\<forall>x y. original x = original y \<longrightarrow> felt x = felt y)"
proof -
  have lighter: "felt accompanied < felt alone" using comparison solidarity friend by blast
  have different: "felt alone \<noteq> felt accompanied" using lighter by auto
  from lighter different sameLoss show ?thesis by blast
qed

lemma a_friends_response_can_ease_a_grief_through_the_love_it_makes_known:
  fixes sympathy informs benefits shares enjoys rests :: "'a \<Rightarrow> bool" and afflicts :: "'s \<Rightarrow> bool" and relieves :: "'a \<Rightarrow> 's \<Rightarrow> bool"
  assumes condolence: "sympathy act" and recognized: "\<And>a. sympathy a \<Longrightarrow> informs a"
    and effect: "\<And>a. benefits a \<Longrightarrow> enjoys a" and awareness: "\<And>a. informs a \<Longrightarrow> enjoys a"
    and union: "\<And>a. shares a \<Longrightarrow> enjoys a" and present: "afflicts grief"
    and repose: "\<And>a. enjoys a \<Longrightarrow> rests a" and medicine: "\<And>a s. rests a \<Longrightarrow> afflicts s \<Longrightarrow> relieves a s"
  shows "informs act \<and> enjoys act \<and> relieves act grief"
proof -
  have known: "informs act" using recognized condolence by blast
  have occasion: "benefits act \<or> informs act \<or> shares act" using known by blast
  from anothers_act_can_be_connected_by_effect_appraisal_or_affection[where act=act and benefits=benefits and informs=informs and shares=shares and enjoyed=enjoys, OF occasion effect awareness union]
  have delight: "enjoys act" by blast
  have general: "\<forall>a s. enjoys a \<longrightarrow> afflicts s \<longrightarrow> relieves a s"
    apply (rule any_actual_repose_in_good_can_mitigate_a_sorrow_from_another_source[where pleasant=enjoys and rests=rests and afflicts=afflicts and relieves=relieves])
    using repose medicine by blast+
  from known delight general present show ?thesis by blast
qed

lemma a_sign_of_friendship_can_gladden_both_the_rejoicing_and_the_afflicted:
  fixes sharedJoy sharedGrief sign delightful relieved increased :: "'a \<Rightarrow> bool"
  assumes "sharedJoy conversion" "sharedGrief loss" "\<And>a. sharedJoy a \<or> sharedGrief a \<Longrightarrow> sign a"
    "\<And>a. sign a \<Longrightarrow> delightful a" "\<And>a. sharedGrief a \<Longrightarrow> delightful a \<Longrightarrow> relieved a"
    "\<And>a. relieved a \<Longrightarrow> \<not> increased a"
  shows "(delightful conversion \<and> delightful loss) \<and> \<not> (\<forall>a. sharedGrief a \<longrightarrow> increased a)"
  using assms by blast

lemma the_new_sorrow_for_a_friend_can_be_outweighed_by_the_pleasure_of_being_loved:
  fixes original addedGrief comfort :: nat
  assumes "0 < original" "0 < addedGrief" "addedGrief < comfort"
  shows "original < original + addedGrief \<and> original + addedGrief - comfort < original"
  using assms by arith

context Moral_Sorrow_Remedies.account
begin

lemma a_friend_can_be_saddened_by_anothers_pain_and_consoled_by_its_cause:
  assumes pity: "condoles occasion" and reciprocates: "\<And>e. condoles e \<Longrightarrow> grievesForFriend e"
    and evidence: "\<forall>e. condoles e \<longrightarrow> perceivesLove e" and loved: "\<forall>e. perceivesLove e \<longrightarrow> pleasant e"
  shows "(grievesForFriend occasion \<and> relieves_sorrow occasion) \<and> \<not> (\<forall>e. grievesForFriend e \<longrightarrow> \<not> relieves_sorrow e)"
  using friends_grief_signifies_love[where friendCondoles=condoles and perceivesLove=perceivesLove and x=occasion, OF pity evidence loved] reciprocates pity by blast

end

lemma the_compassion_shown_by_visiting_job_does_not_justify_every_subsequent_rebuke:
  fixes friendsAct seeksToConsole compassion harsh relievesByItsWords :: "'a \<Rightarrow> bool"
  assumes "friendsAct visit \<and> seeksToConsole visit" "\<And>a. seeksToConsole a \<Longrightarrow> compassion a"
    "friendsAct accusation \<and> harsh accusation" "\<And>a. harsh a \<Longrightarrow> \<not> relievesByItsWords a"
  shows "(compassion visit \<and> \<not> relievesByItsWords accusation) \<and> \<not> (\<forall>a. friendsAct a \<longrightarrow> relievesByItsWords a)"
  using assms by blast

end
