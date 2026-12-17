theory Silence_Between_Friends_And_The_Removal_Of_A_Restraint
  imports Moral_Habit_Loss Charity_And_Growth
begin

lemma the_same_silence_can_leave_one_friendship_intact_and_another_exposed:
  defines "erodes \<equiv> (\<lambda>s::bool \<times> bool. fst s \<and> snd s)"
  shows "\<not> erodes (True,False) \<and> erodes (True,True) \<and> \<not> erodes (False,True)"
  unfolding erodes_def by simp

lemma ceasing_to_moderate_a_present_passion_can_let_it_weaken_virtue:
  fixes idle pressure moderated disordered weakened :: "'s \<Rightarrow> bool"
  assumes omission: "idle s" and occasion: "pressure s"
    and unrestrained: "\<forall>x. idle x \<longrightarrow> \<not> moderated x"
    and overruns: "\<forall>x. pressure x \<longrightarrow> \<not> moderated x \<longrightarrow> disordered x"
    and erosion: "\<forall>x. disordered x \<longrightarrow> weakened x"
  shows "pressure s \<and> \<not> moderated s \<and> weakened s"
proof -
  have weakness: "weakened s" by (rule disuse_removes_a_restraint[OF omission occasion unrestrained overruns erosion])
  show ?thesis using weakness occasion unrestrained omission by blast
qed

lemma the_presence_of_strange_images_need_not_displace_a_true_judgment:
  defines "alien \<equiv> (\<lambda>s::bool \<times> bool. fst s)" and "misleading \<equiv> (\<lambda>s::bool \<times> bool. fst s \<and> snd s)"
  shows "(\<forall>s. misleading s \<longrightarrow> alien s) \<and> (\<exists>s. alien s \<and> \<not> misleading s) \<and> (\<exists>s. misleading s)"
  unfolding alien_def misleading_def by auto

lemma not_heating_another_body_does_not_by_itself_determine_whether_this_one_cools:
  fixes n :: nat
  shows "\<exists>(stable::bool \<times> nat) (cooled::bool \<times> nat). fst stable = False \<and> fst cooled = False \<and>
    snd stable = n+1 \<and> snd cooled < n+1"
  apply (rule exI[where x="(False,Suc n)"])
  apply (rule exI[where x="(False,n)"])
  by simp

lemma temporal_variation_in_available_images_does_not_require_a_change_in_the_intellectual_bearer:
  fixes bearer :: "'b"
  shows "\<exists>history :: bool \<Rightarrow> 'b \<times> bool. (\<forall>t. fst (history t) = bearer) \<and> snd (history False) \<noteq> snd (history True)"
  apply (rule exI[where x="\<lambda>t::bool. (bearer,t)"])
  by simp

lemma loss_from_sinless_nonuse_requires_a_condition_missing_in_infused_charity:
  fixes natural acquired divine lossFromSinlessNonuse :: "'h \<Rightarrow> bool"
  assumes "divine charity" "\<forall>h. divine h \<longrightarrow> \<not> natural h" "\<forall>h. acquired h \<longrightarrow> natural h"
    "\<forall>h. lossFromSinlessNonuse h \<longrightarrow> acquired h"
  shows "\<not> acquired charity \<and> \<not> lossFromSinlessNonuse charity"
proof -
  have gift: "\<not> acquired charity" by (rule a_supernatural_effect_exceeds_unaided_natural_causation[OF assms(1-3)])
  show ?thesis using gift assms(4) by blast
qed

end
