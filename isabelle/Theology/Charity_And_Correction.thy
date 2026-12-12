theory Charity_And_Correction
  imports Charity_And_Alms
begin

lemma correcting_for_the_persons_good_and_for_the_community_have_different_ends:
  fixes endOf :: "'a \<Rightarrow> 'g"
    and fraternal judicial :: "'a"
    and amendment commonRight :: "'g"
  assumes "endOf fraternal = amendment"
    "endOf judicial = commonRight"
    "amendment \<noteq> commonRight"
  shows "fraternal \<noteq> judicial"
  using assms by metis

lemma an_affirmative_precept_need_not_bind_at_every_instant:
  fixes appropriate presentlyObligatory :: "'s \<Rightarrow> bool"
    and occasion :: "'s"
  assumes "\<not> appropriate occasion"
    "\<forall> s. presentlyObligatory s \<longrightarrow> appropriate s"
  shows "\<not> (\<forall> s. presentlyObligatory s)"
  using assms by blast

lemma seeking_a_neighbors_good_can_extend_beyond_holders_of_office:
  fixes office helpsFraternally :: "'p \<Rightarrow> bool"
    and neighbor :: "'p"
  assumes "\<not> office neighbor"
    "helpsFraternally neighbor"
  shows "\<not> (\<forall> p. helpsFraternally p \<longrightarrow> office p)"
  using assms by blast

lemma a_subordinate_can_offer_a_superior_a_respectful_appeal:
  fixes under :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and actsForGood respectful mayAdmonish :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and student superior :: "'p"
  assumes "under student superior"
    "actsForGood student superior"
    "respectful student superior"
    "\<forall> a b. under a b \<longrightarrow> actsForGood a b \<longrightarrow> respectful a b \<longrightarrow> mayAdmonish a b"
  shows "mayAdmonish student superior"
  using assms by blast

lemma sharing_a_fault_allows_a_humble_invitation_to_joint_repentance:
  fixes needsRepentance invited :: "'p \<Rightarrow> bool"
    and speaker hearer :: "'p"
  assumes "needsRepentance speaker"
    "needsRepentance hearer"
    "\<forall> p. needsRepentance p \<longrightarrow> invited p"
  shows "invited speaker \<and> invited hearer"
  using assms by blast

lemma a_remedy_likely_to_worsen_the_fault_fails_its_own_end:
  fixes worsens aptForAmendment requiredAsRemedy :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "worsens warning"
    "\<forall> a. worsens a \<longrightarrow> \<not> aptForAmendment a"
    "\<forall> a. requiredAsRemedy a \<longrightarrow> aptForAmendment a"
  shows "\<not> requiredAsRemedy warning"
  using assms by blast

lemma private_amendment_can_preserve_both_conscience_and_reputation:
  fixes restores protectsReputation :: "'a \<Rightarrow> bool"
    and privateApproach :: "'a"
  assumes "restores privateApproach"
    "protectsReputation privateApproach"
  shows "\<not> (\<forall> a. restores a \<longrightarrow> \<not> protectsReputation a)"
  using assms by blast

lemma a_limited_hearing_can_form_an_intermediate_stage:
  fixes precedes :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and privateAppeal witnesses publicHearing :: "'s"
  assumes "precedes privateAppeal witnesses"
    "precedes witnesses publicHearing"
    "\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z"
  shows "precedes privateAppeal publicHearing"
  using assms by blast

end
