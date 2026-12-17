theory Relief_And_The_Memory_Of_A_Lost_Friend
  imports Moral_Sorrow_Remedies What_Joy_And_Sorrow_Are_About
begin

lemma any_actual_repose_in_good_can_mitigate_a_sorrow_from_another_source:
  fixes pleasant rests :: "'j \<Rightarrow> bool" and afflicts :: "'s \<Rightarrow> bool" and relieves :: "'j \<Rightarrow> 's \<Rightarrow> bool"
  assumes repose: "\<And>j. pleasant j \<Longrightarrow> rests j" and bridge: "\<And>j s. rests j \<Longrightarrow> afflicts s \<Longrightarrow> relieves j s"
  shows "\<forall>j s. pleasant j \<longrightarrow> afflicts s \<longrightarrow> relieves j s"
proof (intro allI impI)
  fix j s assume pleasure: "pleasant j" and sorrow: "afflicts s"
  interpret remedy: Moral_Sorrow_Remedies.account pleasant rests "\<lambda>a. relieves a s"
    by unfold_locales (use repose bridge sorrow in blast)+
  from remedy.pleasure_as_rest[OF pleasure] show "relieves j s" .
qed

lemma the_contraries_used_in_a_remedy_can_be_opposed_in_the_subject_alone:
  fixes rest flight :: "'a \<Rightarrow> bool" and relieves impedes specific :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes quiet: "rest joy" and repelled: "flight grief"
    and support: "\<And>a b. rest a \<Longrightarrow> flight b \<Longrightarrow> relieves a b"
    and burden: "\<And>a b. flight a \<Longrightarrow> rest b \<Longrightarrow> impedes a b" and different: "\<not> specific joy grief"
  shows "(relieves joy grief \<and> \<not> specific joy grief) \<and> impedes grief joy \<and> \<not> (\<forall>a b. relieves a b \<longrightarrow> specific a b)"
  using relief_and_interference_can_belong_to_the_same_subject_across_different_objects[where repose=rest and flight=flight and relieves=relieves and impedes=impedes and contrary=specific and joy=joy and grief=grief, OF quiet repelled support burden different] different by blast

lemma a_pleasure_can_lessen_a_grief_it_is_not_yet_strong_enough_to_expel:
  fixes pain pleasure :: nat
  assumes "0 < pleasure" "pleasure < pain"
  shows "(0 < pain - pleasure \<and> pain - pleasure < pain) \<and> (\<forall>strong. pain \<le> strong \<longrightarrow> pain - strong = 0)"
  using assms by auto

lemma later_regret_about_a_pleasure_does_not_cancel_the_relief_it_gave_at_the_time:
  fixes enjoyed regrets distressAtAct relief contraryDelight :: "'t \<Rightarrow> bool"
  assumes "enjoyed earlier \<and> \<not> regrets earlier" "regrets later"
    "\<And>t. distressAtAct t \<Longrightarrow> regrets t" "\<And>t. regrets t \<Longrightarrow> distressAtAct t"
    "\<And>t. enjoyed t \<Longrightarrow> relief t" "contraryDelight later" "\<And>t. contraryDelight t \<Longrightarrow> relief t"
  shows "(relief earlier \<and> \<not> distressAtAct earlier) \<and> (distressAtAct later \<and> relief later) \<and> earlier \<noteq> later"
  using assms by blast

lemma leaving_the_familiar_place_can_reduce_reminders_without_removing_the_loss:
  fixes absent :: "'l \<Rightarrow> bool" and cues searching :: "'l \<Rightarrow> nat"
  assumes loss: "absent home \<and> absent away" and change: "cues away < cues home"
    and habit: "\<And>a b. cues a < cues b \<Longrightarrow> searching a < searching b"
  shows "(absent away \<and> searching away < searching home) \<and> \<not> (\<forall>a b. absent a \<longrightarrow> absent b \<longrightarrow> searching a = searching b)"
proof -
  have fewer: "searching away < searching home" using habit change by blast
  have different: "searching away \<noteq> searching home" using fewer by simp
  from fewer different loss show ?thesis by blast
qed

lemma a_stronger_and_longer_present_delight_can_outlast_a_grief_revived_by_memory:
  fixes felt remembered durationOfJoy durationOfMemory :: nat
  assumes stronger: "remembered < felt" and present: "0 < durationOfMemory" and longer: "durationOfMemory < durationOfJoy"
  shows "remembered * durationOfMemory < felt * durationOfJoy \<and> remembered * durationOfMemory - felt * durationOfJoy = 0"
proof -
  have force: "remembered * durationOfMemory < felt * durationOfMemory" using stronger present by simp
  have duration: "felt * durationOfMemory \<le> felt * durationOfJoy" using longer by simp
  have prevails: "remembered * durationOfMemory < felt * durationOfJoy" using force duration by linarith
  then show ?thesis by simp
qed

end
