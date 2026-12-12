theory The_Closed_Window_And_The_Withdrawal_Of_Light
  imports The_Act_The_Limp_And_The_Motive_Power
begin

lemma augustines_exclusion_of_divine_authorship_of_moral_deterioration_reaches_hardening_when_hardening_is_taken_as_the_wrong_of_the_agent:
  fixes hardening :: "'e"
    and worsens authored :: "'e \<Rightarrow> bool"
  assumes "worsens hardening"
    "\<forall> e. worsens e \<longrightarrow> \<not> authored e"
  shows "\<not> authored hardening"
  using assms by blast

lemma the_withdrawal_incurred_after_a_prior_fault_is_a_penalty_without_being_the_origin_of_the_persons_moral_deterioration:
  fixes fault withholding :: "'e"
    and prior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and morallyWorsens penalty originOfCorruption :: "'e \<Rightarrow> bool"
  assumes "prior fault withholding"
    "morallyWorsens fault"
    "penalty withholding"
    "\<forall> x. originOfCorruption x \<longrightarrow> \<not> (\<exists> y. morallyWorsens y \<and> prior y x)"
  shows "(penalty withholding \<and> \<not> originOfCorruption withholding) \<and> \<not> (\<forall> x. penalty x \<longrightarrow> originOfCorruption x)"
  using assms by blast

lemma the_warning_to_the_hardened_heart_in_sirach_can_yield_non_authorship_of_the_fault_that_is_punished:
  fixes resistance :: "'e"
    and punished culpable authored :: "'e \<Rightarrow> bool"
  assumes "punished resistance"
    "culpable resistance"
    "\<forall> e. punished e \<longrightarrow> culpable e \<longrightarrow> \<not> authored e"
  shows "punished resistance \<and> \<not> authored resistance"
  using assms by blast

lemma fulgentiuss_exclusion_of_authorship_of_the_punished_iniquity_does_not_exclude_authorship_of_the_just_judgment:
  fixes sentence resistance :: "'e"
    and judgeOrdains culpable penalty :: "'e \<Rightarrow> bool"
  assumes "judgeOrdains sentence"
    "penalty sentence"
    "culpable resistance"
    "\<forall> e. culpable e \<longrightarrow> \<not> judgeOrdains e"
  shows "(judgeOrdains sentence \<and> \<not> judgeOrdains resistance) \<and> sentence \<noteq> resistance"
proof -
 note r = the_penalty_of_death_does_not_make_its_judge_author_of_the_deserving_fault[where death=sentence and fault=resistance and ordains=judgeOrdains and culpable=culpable and penalty=penalty, OF assms]
 from r show ?thesis by blast
qed

lemma attributing_blindness_to_the_agents_malice_and_to_the_adversary_rules_out_divine_judgment_only_under_an_exclusive_causal_description:
  fixes human adversary god :: "'c"
    and blindness :: "'e"
    and causes :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and contrary :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "causes human blindness"
    "causes adversary blindness"
    "contrary human god \<and> contrary adversary god"
    "\<forall> x y z. contrary x y \<longrightarrow> causes x z \<longrightarrow> \<not> causes y z"
  shows "(causes human blindness \<and> causes adversary blindness) \<and> \<not> causes god blindness"
  using assms by blast

lemma inducement_to_fault_and_the_desert_of_a_penalty_supply_two_steps_in_the_attribution_of_blinding_to_the_adversary:
  fixes adversary :: "'c"
    and malice blindness :: "'e"
    and induces :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and penalFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and mediated :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "induces adversary malice"
    "penalFor blindness malice"
    "\<forall> c e p. induces c e \<longrightarrow> penalFor p e \<longrightarrow> mediated c p"
  shows "(\<exists> e. induces adversary e \<and> penalFor blindness e) \<and> mediated adversary blindness"
  using assms by blast

lemma the_prophetic_charge_to_make_blind_and_pauls_contrast_of_mercy_and_hardening_require_some_attribution_without_yet_specifying_its_respect:
  fixes pharaoh :: "'p"
    and citedForHardening attributedHardening :: "'p \<Rightarrow> bool"
    and aspect :: "'p \<Rightarrow> bool"
  assumes "citedForHardening pharaoh"
    "\<forall> p. citedForHardening p \<longrightarrow> attributedHardening p"
  shows "(\<exists> p. attributedHardening p) \<and> ((\<forall> p. attributedHardening p \<longrightarrow> aspect p) \<longrightarrow> aspect pharaoh)"
  using assms by blast

lemma the_person_who_closes_a_window_and_the_sun_acting_by_nature_differ_from_an_agent_who_withholds_light_by_judgment:
  fixes caseAct :: "'a"
    and human god sun :: "'c"
    and clings withheld :: "'a \<Rightarrow> bool"
    and causeOfAversion causeOfWithdrawal :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and byJudgment :: "'c \<Rightarrow> bool"
  assumes "clings caseAct"
    "withheld caseAct"
    "\<forall> x. clings x \<longrightarrow> causeOfAversion x human"
    "\<forall> x. withheld x \<longrightarrow> causeOfWithdrawal x god"
    "byJudgment god \<and> \<not> byJudgment sun"
  shows "(causeOfAversion caseAct human \<and> causeOfWithdrawal caseAct god) \<and> (god \<noteq> sun \<and> \<not> (\<forall> c. causeOfWithdrawal caseAct c \<longrightarrow> \<not> byJudgment c))"
proof -
 note a = hardening_has_an_active_and_a_privative_aspect[where clingsToEvil=clings and aidWithheld=withheld and causeOfAversion=causeOfAversion and causeOfWithdrawal=causeOfWithdrawal and a=caseAct and sinner=human and god=god, OF assms(1-4)]
 from a assms(5) show ?thesis by metis
qed

end
