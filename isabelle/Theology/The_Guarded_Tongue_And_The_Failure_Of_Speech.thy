theory The_Guarded_Tongue_And_The_Failure_Of_Speech
  imports Moral_Anger_Effects What_Intensifies_Anger_And_How_It_Is_Expressed
begin

lemma restraining_the_tongue_and_losing_the_power_of_speech_can_have_the_same_visible_result:
  fixes restrains disabled silent unruly :: "'e \<Rightarrow> bool"
  assumes restraint: "restrains guarded" and disturbance: "disabled overwhelmed"
    and reason0: "\<forall>e. restrains e \<longrightarrow> silent e" and organ: "\<forall>e. disabled e \<longrightarrow> silent e"
    and able: "\<not> disabled guarded" and desire: "unruly guarded"
  shows "(silent guarded \<and> silent overwhelmed \<and> guarded \<noteq> overwhelmed) \<and>
    \<not> (\<forall>e. silent e \<longrightarrow> \<not> unruly e) \<and> \<not> (\<forall>e. silent e \<longrightarrow> disabled e)"
  using two_routes_to_silence[OF restraint disturbance reason0 organ able] desire able by blast

lemma matthews_progression_to_an_uttered_insult_leaves_room_for_an_unspoken_anger:
  fixes inward expressive insult speechWorks :: "'e \<Rightarrow> bool"
  assumes source0: "\<forall>x. expressive x \<longrightarrow> inward x" and utterance: "\<forall>x. insult x \<longrightarrow> expressive x"
    and unspoken: "inward silent \<and> \<not> expressive silent" and completed: "insult finished"
    and needs: "\<forall>x. expressive x \<longrightarrow> speechWorks x" and inhibited: "\<not> speechWorks silent"
  shows "(speechWorks finished \<and> inward finished) \<and> (inward silent \<and> \<not> insult silent) \<and>
    \<not> (\<forall>x. inward x \<longrightarrow> speechWorks x)"
  using the_completed_insult_includes_two_earlier_stages_without_making_every_inward_anger_an_insult[OF source0 utterance unspoken completed]
    needs inhibited by blast

lemma the_absence_of_rational_restraint_is_insufficient_for_an_unruly_utterance:
  fixes unguarded canSpeak outburst :: "'e \<Rightarrow> bool"
  assumes "unguarded vocal \<and> canSpeak vocal" "unguarded mute \<and> \<not> canSpeak mute"
    "\<forall>e. unguarded e \<longrightarrow> canSpeak e \<longrightarrow> outburst e" "\<forall>e. outburst e \<longrightarrow> canSpeak e"
  shows "outburst vocal \<and> \<not> outburst mute \<and> \<not> (\<forall>e. unguarded e \<longrightarrow> outburst e)"
  using assms by blast

lemma loss_of_braking_and_loss_of_execution_can_give_silence_speech_and_silence_in_order:
  shows "let guard = (\<lambda>i::nat. i < 1); mobile = (\<lambda>i::nat. i < 2); erupts = (\<lambda>i. \<not> guard i \<and> mobile i)
    in (guard 0 \<and> mobile 0 \<and> \<not> erupts 0) \<and> (\<not> guard 1 \<and> erupts 1) \<and>
    (\<not> guard 2 \<and> \<not> mobile 2 \<and> \<not> erupts 2) \<and> \<not> (\<forall>i j. i < j \<longrightarrow> erupts i \<longrightarrow> erupts j)"
  by (simp add: Let_def; presburger)

lemma inward_anger_can_grow_during_silence_when_the_subject_rehearses_the_quarrel:
  fixes silent broods :: "'e \<Rightarrow> bool" and before after :: "'e \<Rightarrow> nat"
  assumes "silent e" "broods e" "\<forall>x. silent x \<longrightarrow> broods x \<longrightarrow> before x < after x"
  shows "before e < after e \<and> \<not> (\<forall>x. silent x \<longrightarrow> after x \<le> before x)"
  using assms by (metis not_less)

lemma extremity_of_disturbance_can_block_expression_without_making_every_silent_episode_fatal:
  fixes full speaks immobile dies :: "'e \<Rightarrow> bool"
  assumes "full outcry \<and> speaks outcry" "full still \<and> immobile still \<and> \<not> dies still" "\<forall>e. immobile e \<longrightarrow> \<not> speaks e"
  shows "(full outcry \<and> speaks outcry) \<and> (full still \<and> \<not> speaks still) \<and>
    \<not> (\<forall>e. full e \<longrightarrow> speaks e) \<and> \<not> (\<forall>e. immobile e \<longrightarrow> dies e)"
  using assms by blast

end
