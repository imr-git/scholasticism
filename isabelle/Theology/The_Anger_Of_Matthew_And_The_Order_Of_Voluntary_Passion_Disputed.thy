theory The_Anger_Of_Matthew_And_The_Order_Of_Voluntary_Passion_Disputed
  imports Equity_Restraint_And_The_Motives_For_Relieving_Harm_Disputed
begin

lemma omitting_without_cause_removes_a_condition_from_the_matthean_prohibition:
  fixes anger hasCause :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "anger witness"
    "hasCause witness"
  shows "(\<forall> a. anger a \<and> \<not> hasCause a \<longrightarrow> anger a) \<and> \<not> (\<forall> a. anger a \<longrightarrow> anger a \<and> \<not> hasCause a)"
  using assms by blast

lemma a_disturbance_of_judgment_can_explain_cassians_warning_without_a_universal_claim_about_every_anger:
  fixes disturbed impedes judgesFreely :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "disturbed agent"
    "\<forall> p. disturbed p \<longrightarrow> impedes p"
    "\<forall> p. judgesFreely p \<longrightarrow> \<not> impedes p"
  shows "\<not> judgesFreely agent"
  by (rule anger_can_disturb_judgment_indirectly[where disturbed=disturbed and sensoryImpediment=impedes and judgesFreely=judgesFreely and p=agent, OF assms])

lemma the_exclusive_reading_of_divine_judgment_in_deuteronomy_repeats_the_earlier_objection_about_authority:
  fixes humanJudgment usurps wrongful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. humanJudgment a \<longrightarrow> usurps a"
    "\<forall> a. usurps a \<longrightarrow> wrongful a"
  shows "\<forall> a. humanJudgment a \<longrightarrow> wrongful a"
  by (rule the_objection_from_deuteronomy_requires_every_human_claim_of_judgment_to_usurp_a_divine_prerogative[where claimsJudgment=humanJudgment and usurps=usurps and wrongful=wrongful, OF assms])

lemma divine_tranquillity_excludes_every_human_sensitive_movement_only_if_likeness_requires_the_same_mode:
  fixes good :: "'p \<Rightarrow> 'g"
    and mode :: "'p \<Rightarrow> 'm"
    and human god :: "'p"
  assumes "good human = good god"
    "mode human \<noteq> mode god"
  shows "\<not> (\<forall> a b. good a = good b \<longrightarrow> mode a = mode b)"
  using assms by blast

lemma a_case_of_reason_governed_zeal_defeats_the_claim_that_every_movement_called_anger_is_vicious:
  fixes anger regulated vicious :: "'a \<Rightarrow> bool"
    and zeal :: "'a"
  assumes "anger zeal"
    "regulated zeal"
    "\<forall> a. vicious a \<longrightarrow> \<not> regulated a"
  shows "\<exists> a. anger a \<and> \<not> vicious a"
  by (rule anger_as_a_passion_can_be_governed_by_reason[where anger=anger and governedByReason=regulated and viciousAnger=vicious and response=zeal, OF assms])

lemma jeromes_prohibition_can_cover_the_narrow_sense_while_a_regulated_movement_satisfies_the_broader_sense:
  fixes sensitive regulated broad narrow :: "'a \<Rightarrow> bool"
    and zeal :: "'a"
  assumes "sensitive zeal"
    "regulated zeal"
    "\<forall> a. sensitive a \<longrightarrow> broad a"
    "\<forall> a. narrow a \<longrightarrow> \<not> regulated a"
  shows "broad zeal \<and> \<not> narrow zeal"
  by (rule two_senses_of_passion[where sensitive=sensitive and regulated=regulated and peripatetic=broad and stoic=narrow and p=zeal, OF assms])

lemma interruption_of_further_deliberation_during_execution_need_not_undo_the_reasoned_choice:
  fixes executing stillDeliberates soundJudgment :: "'a \<Rightarrow> bool"
    and craft :: "'a"
  assumes "executing craft"
    "\<not> stillDeliberates craft"
    "soundJudgment craft"
  shows "\<exists> a. executing a \<and> \<not> stillDeliberates a \<and> soundJudgment a"
  using assms by blast

lemma wishing_the_neighbors_suffering_for_its_own_sake_is_excluded_by_the_earlier_rule_of_charity:
  fixes restsInHarm contraryToCharity permissible :: "'a \<Rightarrow> bool"
    and intention :: "'a"
  assumes "restsInHarm intention"
    "\<forall> a. restsInHarm a \<longrightarrow> contraryToCharity a"
    "\<forall> a. permissible a \<longrightarrow> \<not> contraryToCharity a"
  shows "\<not> permissible intention"
  by (rule making_anothers_suffering_the_end_of_redress_conflicts_with_charity[where restsInAnothersSuffering=restsInHarm and opposedToCharity=contraryToCharity and licit=permissible and act=intention, OF assms])

lemma the_divine_and_human_desire_for_good_can_share_an_end_while_only_the_human_mode_involves_sensitive_appetite:
  fixes goal :: "'p \<Rightarrow> 'g"
    and mode :: "'p \<Rightarrow> 'm"
    and sensitive :: "'m \<Rightarrow> bool"
    and god human :: "'p"
  assumes "goal human = goal god"
    "sensitive (mode human)"
    "\<not> sensitive (mode god)"
  shows "goal human = goal god \<and> mode human \<noteq> mode god"
  using assms by metis

lemma treating_every_passion_as_morally_unassessable_would_exclude_anger_only_on_an_unqualified_reading_of_aristotle:
  fixes anger passion morallyAssessable sin :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. anger a \<longrightarrow> passion a"
    "\<forall> a. passion a \<longrightarrow> \<not> morallyAssessable a"
    "\<forall> a. sin a \<longrightarrow> morallyAssessable a"
  shows "\<forall> a. anger a \<longrightarrow> \<not> sin a"
  using assms by blast

lemma an_apparent_good_of_redress_is_compatible_with_resentment_of_an_injury:
  fixes soughtAsGood resented :: "'g \<Rightarrow> bool"
    and redress wrongdoer :: "'g"
    and purelyHarm :: "'g \<Rightarrow> bool"
  assumes "soughtAsGood redress"
    "resented wrongdoer"
    "\<forall> g. soughtAsGood g \<longrightarrow> \<not> purelyHarm g"
  shows "\<not> purelyHarm redress \<and> resented wrongdoer"
  by (rule anger_has_two_aspects_of_object[where soughtAsGood=soughtAsGood and resentedAsHarmful=resented and redress=redress and wrongdoer=wrongdoer and willedPurelyAsHarm=purelyHarm, OF assms])

lemma a_persons_grief_over_a_perceived_injury_does_not_show_that_the_subsequent_anger_itself_is_unwilled:
  fixes grieves :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and person :: "'p"
    and injury response :: "'e"
  assumes "grieves person injury"
    "\<not> grieves person response"
  shows "injury \<noteq> response"
  using assms by metis

lemma the_natural_power_to_be_angry_and_the_moral_measure_of_its_exercise_are_different_questions:
  fixes fromNaturalPower measured entirelyOrdered :: "'a \<Rightarrow> bool"
    and excessive :: "'a"
  assumes "fromNaturalPower excessive"
    "\<not> measured excessive"
    "\<forall> a. entirelyOrdered a \<longrightarrow> measured a"
  shows "\<not> (\<forall> a. fromNaturalPower a \<longrightarrow> entirelyOrdered a)"
  using assms by blast

lemma pauls_instruction_to_put_away_anger_and_the_psalms_qualification_require_a_distinction_of_scope:
  fixes anger censured :: "'a \<Rightarrow> bool"
    and fault zeal :: "'a"
  assumes "anger fault \<and> censured fault"
    "anger zeal \<and> \<not> censured zeal"
  shows "(\<exists> a. anger a \<and> censured a) \<and> \<not> (\<forall> a. anger a \<longrightarrow> censured a)"
  using assms by blast

lemma voluntary_permission_or_command_can_bring_a_particular_anger_under_moral_appraisal:
  fixes commanded permitted voluntary assessable :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "commanded episode \<or> permitted episode"
    "\<forall> a. commanded a \<longrightarrow> voluntary a"
    "\<forall> a. permitted a \<longrightarrow> voluntary a"
    "\<forall> a. voluntary a \<longrightarrow> assessable a"
  shows "assessable episode"
  by (rule passions_evaluated_through_voluntariness[where commanded=commanded and permitted=permitted and voluntary=voluntary and morallyAssessable=assessable and a=episode, OF assms])

lemma an_anticipated_redress_can_attract_appetite_as_a_changeable_apparent_good_even_when_wrongly_sought:
  fixes appearsGood attracts changeable :: "'g \<Rightarrow> bool"
    and redress :: "'g"
  assumes "appearsGood redress"
    "changeable redress"
    "\<forall> g. appearsGood g \<longrightarrow> attracts g"
  shows "\<exists> g. changeable g \<and> attracts g"
  using assms by blast

lemma distinguishing_a_separate_opportunity_to_check_each_movement_from_preventing_every_movement_together_reuses_the_earlier_quantifier_example:
  "(\<forall>event :: bool. \<exists>course :: bool. course = event) \<and>
   \<not>(\<exists>course :: bool. \<forall>event :: bool. course = event)"
  by (rule particular_avoidability_is_not_joint_avoidability)

lemma a_natural_faculty_can_have_an_exercise_that_fails_the_human_standard_of_reason:
  fixes fromFaculty followsReason naturalInHumanMode :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "fromFaculty episode"
    "\<not> followsReason episode"
    "\<forall> a. naturalInHumanMode a \<longrightarrow> followsReason a"
  shows "fromFaculty episode \<and> \<not> naturalInHumanMode episode"
  using assms by blast

end
