theory Which_Part_Of_The_Act_Remains_Voluntary
  imports Desire_Attention_And_Ignorance Knowledge_Owed_At_The_Time_And_The_Warning_To_Corinth
begin

lemma requiring_voluntariness_for_fault_would_excuse_all_ignorance_if_ignorance_universally_removed_voluntariness:
  fixes ignorant whollyInvoluntary faulty voluntary :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. ignorant a \<longrightarrow> whollyInvoluntary a"
    "\<forall> a. whollyInvoluntary a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. faulty a \<longrightarrow> voluntary a"
  shows "\<forall> a. ignorant a \<longrightarrow> \<not> faulty a"
  using assms by blast

lemma ignorance_concomitant_with_a_continuing_intention_does_not_make_everything_done_in_ignorance_involuntary:
  fixes fixed :: "'a"
    and uninformed persists involuntary :: "'a \<Rightarrow> bool"
  assumes "uninformed fixed \<and> persists fixed"
    "\<forall> a. involuntary a \<longrightarrow> \<not> persists a"
  shows "(uninformed fixed \<and> \<not> involuntary fixed) \<and> \<not> (\<forall> a. uninformed a \<longrightarrow> involuntary a)"
  using assms by blast

lemma a_wholly_unknown_aspect_does_not_give_a_moral_species_on_the_basis_of_an_intention_to_choose_that_aspect:
  fixes aspect :: "'r"
    and known intended incidental specifies :: "'r \<Rightarrow> bool"
  assumes "\<not> known aspect"
    "\<forall> r. intended r \<longrightarrow> known r"
    "\<forall> r. \<not> intended r \<longrightarrow> incidental r"
    "\<forall> r. incidental r \<longrightarrow> \<not> specifies r"
  shows "\<not> specifies aspect"
  using assms by blast

lemma a_known_wrong_can_remain_intended_even_though_an_additional_description_is_incidental_to_the_choice:
  fixes knownWrong missed :: "'r"
    and voluntary intended intentionalFault :: "'r \<Rightarrow> bool"
  assumes "voluntary knownWrong \<and> intentionalFault knownWrong"
    "\<not> intended missed"
    "\<forall> r. voluntary r \<longrightarrow> intended r"
  shows "(intended knownWrong \<and> intentionalFault knownWrong) \<and> knownWrong \<noteq> missed"
  using assms by metis

lemma if_every_ignorance_removed_the_use_of_reason_every_act_done_in_ignorance_would_lack_one_condition_of_imputation:
  fixes ignorance reasonActive responsible :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. ignorance a \<longrightarrow> \<not> reasonActive a"
    "\<forall> a. responsible a \<longrightarrow> reasonActive a"
  shows "\<forall> a. ignorance a \<longrightarrow> \<not> responsible a"
  using assms by blast

lemma total_loss_of_rational_use_and_ignorance_of_one_circumstance_have_different_effects_on_imputation:
  fixes unable limited :: "'a"
    and ignorant reasonActive imputable :: "'a \<Rightarrow> bool"
  assumes "\<not> reasonActive unable"
    "\<forall> a. imputable a \<longrightarrow> reasonActive a"
    "ignorant limited \<and> imputable limited"
  shows "(\<not> imputable unable \<and> reasonActive limited) \<and> \<not> (\<forall> a. ignorant a \<longrightarrow> \<not> imputable a)"
  using assms by blast

lemma the_correction_of_deeds_done_in_ignorance_in_augustine_restricts_the_universal_claim_of_entire_excuse:
  fixes episode :: "'a"
    and throughIgnorance properlyBlamed faulty whollyExcused :: "'a \<Rightarrow> bool"
  assumes "throughIgnorance episode \<and> properlyBlamed episode"
    "\<forall> a. properlyBlamed a \<longrightarrow> faulty a"
    "\<forall> a. whollyExcused a \<longrightarrow> \<not> faulty a"
  shows "(throughIgnorance episode \<and> \<not> whollyExcused episode) \<and> \<not> (\<forall> a. throughIgnorance a \<longrightarrow> whollyExcused a)"
proof -
 note pair = augustines_correction_of_the_excerpt_from_free_choice_admits_human_faults_to_which_ignorance_contributes[where episode=episode and throughIgnorance=throughIgnorance and properlyBlamed=properlyBlamed and faulty=faulty, OF assms(1,2)]
 show ?thesis
 proof (rule conjI)
   show "throughIgnorance episode \<and> \<not> whollyExcused episode" using assms by blast
   have n: "\<not> (\<forall> a. throughIgnorance a \<longrightarrow> \<not> faulty a)" by (rule conjunct2[OF pair])
   from n assms(3) show "\<not> (\<forall> a. throughIgnorance a \<longrightarrow> whollyExcused a)" by blast
 qed
qed

lemma the_same_uninformed_choice_can_have_a_different_measure_of_excuse_according_to_whether_the_ignorance_itself_was_voluntary:
  fixes negligent diligent :: "'p"
    and wouldProceed voluntaryIgnorance causal involuntarySimply involuntaryInPart entirelyExcused :: "'p \<Rightarrow> bool"
  assumes "\<not> wouldProceed negligent \<and> \<not> wouldProceed diligent"
    "voluntaryIgnorance negligent"
    "\<not> voluntaryIgnorance diligent"
    "causal negligent \<and> causal diligent"
    "\<forall> p. causal p \<longrightarrow> \<not> voluntaryIgnorance p \<longrightarrow> \<not> wouldProceed p \<longrightarrow> involuntarySimply p"
    "\<forall> p. causal p \<longrightarrow> voluntaryIgnorance p \<longrightarrow> \<not> wouldProceed p \<longrightarrow> involuntaryInPart p \<and> \<not> involuntarySimply p"
    "\<forall> p. entirelyExcused p \<longleftrightarrow> involuntarySimply p"
  shows "((involuntaryInPart negligent \<and> \<not> entirelyExcused negligent) \<and> entirelyExcused diligent) \<and> \<not> (\<forall> p. \<not> wouldProceed p \<longrightarrow> entirelyExcused p)"
proof -
 note h = the_same_counterfactual_refusal_can_accompany_voluntary_or_inculpable_ignorance[where negligent=negligent and diligent=diligent and wouldProceed=wouldProceed and voluntaryIgnorance=voluntaryIgnorance and causalIgnorance=causal and involuntarySimply=involuntarySimply and involuntaryInARespect=involuntaryInPart, OF assms(1-6)]
 from h assms(1,7) show ?thesis by blast
qed

end
