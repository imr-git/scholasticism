theory The_Use_Of_Knowledge_And_The_Grounds_Of_Responsibility_Under_Passion
  imports Lombard_Consent_And_Free_Judgment_Arguments Passion_Prior_Resolution_And_The_Three_Senses_Of_Venial
begin

lemma the_two_greek_forms_of_susannas_examination_agree_on_beautys_deception_while_only_one_adds_the_clause_about_the_elders_heart:
  fixes older later :: "'w"
    and beauty heart :: "'c"
    and attests :: "'w \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "attests older beauty \<and> \<not> attests older heart"
    "attests later beauty \<and> attests later heart"
  shows "(attests older beauty \<and> attests later beauty) \<and> (attests later heart \<and> \<not> attests older heart) \<and> older \<noteq> later \<and> beauty \<noteq> heart \<and> \<not> (\<forall> w. attests w beauty \<longrightarrow> attests w heart)"
  using assms by blast

lemma the_mule_conclusion_can_follow_from_two_known_premises_which_the_observer_has_not_considered_together:
  fixes animal :: "'a"
    and learner :: "'p"
    and mule sterile :: "'a \<Rightarrow> bool"
    and knowsMajor knowsMinor joins deniesConclusion :: "'p \<Rightarrow> bool"
  assumes "\<forall> x. mule x \<longrightarrow> sterile x"
    "mule animal"
    "knowsMajor learner \<and> knowsMinor learner"
    "deniesConclusion learner"
    "\<forall> p. joins p \<longrightarrow> \<not> deniesConclusion p"
  shows "sterile animal \<and> (knowsMajor learner \<and> knowsMinor learner \<and> \<not> joins learner) \<and> \<not> (\<forall> p. knowsMajor p \<longrightarrow> knowsMinor p \<longrightarrow> \<not> deniesConclusion p)"
proof -
 note h = the_mule_syllogism_yields_a_singular_conclusion_when_the_universal_rule_and_the_animals_membership_are_both_applied[where animal=animal and mule=mule and sterile=sterile, OF assms(1,2)]
 from h assms(3-5) show ?thesis by blast
qed

lemma the_continent_and_incontinent_agents_can_have_the_same_two_available_rules_while_applying_different_ones_in_their_contrary_choices:
  fixes continent yielding :: "'p"
    and reason pleasure :: "'r"
    and available applies :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and acts :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. available p reason \<and> available p pleasure"
    "applies continent reason"
    "applies yielding pleasure"
    "\<forall> p. applies p reason \<longrightarrow> \<not> acts p"
    "\<forall> p. applies p pleasure \<longrightarrow> acts p"
  shows "((available continent reason \<and> available continent pleasure) \<and> \<not> acts continent) \<and> ((available yielding reason \<and> available yielding pleasure) \<and> acts yielding) \<and> continent \<noteq> yielding \<and> reason \<noteq> pleasure"
  using assms by blast

lemma a_past_judgment_under_lukes_command_and_a_present_opportunity_for_good_in_james_do_not_force_performance:
  fixes servant unable :: "'p"
    and knows canDo neglects performs culpable :: "'p \<Rightarrow> bool"
  assumes "knows servant \<and> canDo servant \<and> neglects servant"
    "\<forall> p. neglects p \<longrightarrow> \<not> performs p"
    "\<forall> p. knows p \<longrightarrow> canDo p \<longrightarrow> neglects p \<longrightarrow> culpable p"
    "knows unable \<and> \<not> canDo unable \<and> \<not> performs unable"
    "\<forall> p. culpable p \<longrightarrow> canDo p"
  shows "(knows servant \<and> \<not> performs servant \<and> culpable servant) \<and> (knows unable \<and> \<not> performs unable \<and> \<not> culpable unable) \<and> \<not> (\<forall> p. knows p \<longrightarrow> \<not> performs p \<longrightarrow> culpable p)"
  using assms by blast

lemma the_two_objects_of_dominion_in_the_possible_readings_of_genesis_are_not_interchangeable_in_augustines_argument:
  fixes motion brother :: "'o"
    and underGovernance assentsTo person :: "'o \<Rightarrow> bool"
  assumes "underGovernance motion"
    "\<not> assentsTo motion"
    "person brother"
    "\<forall> x. person x \<longrightarrow> \<not> underGovernance x"
  shows "(underGovernance motion \<and> \<not> assentsTo motion) \<and> \<not> underGovernance brother \<and> motion \<noteq> brother \<and> \<not> (\<forall> x. underGovernance x \<longrightarrow> assentsTo x)"
  using assms by blast

lemma augustines_witness_can_face_both_the_lure_of_payment_and_the_fear_of_loss_without_the_two_temporal_goods_being_his_final_reason_for_truth:
  fixes witness :: "'p"
    and offered threatened prizesTruth takesOffer yieldsThreat tellsTruth :: "'p \<Rightarrow> bool"
  assumes "offered witness \<and> threatened witness"
    "prizesTruth witness"
    "\<forall> p. prizesTruth p \<longrightarrow> tellsTruth p"
    "\<forall> p. offered p \<longrightarrow> tellsTruth p \<longrightarrow> \<not> takesOffer p"
    "\<forall> p. threatened p \<longrightarrow> tellsTruth p \<longrightarrow> \<not> yieldsThreat p"
  shows "(offered witness \<and> \<not> takesOffer witness) \<and> (threatened witness \<and> \<not> yieldsThreat witness) \<and> tellsTruth witness \<and> \<not> (\<forall> p. offered p \<longrightarrow> threatened p \<longrightarrow> takesOffer p \<or> yieldsThreat p)"
  using assms by blast

lemma augustines_five_pairs_of_oxen_distinguish_sensory_objects_even_when_a_single_word_for_seeing_is_applied_to_them:
  fixes light sound :: "'o"
    and termedSeeing seenByEye heard :: "'o \<Rightarrow> bool"
  assumes "termedSeeing light \<and> seenByEye light"
    "termedSeeing sound \<and> heard sound"
    "\<forall> item. heard item \<longrightarrow> \<not> seenByEye item"
  shows "(termedSeeing light \<and> seenByEye light) \<and> (termedSeeing sound \<and> \<not> seenByEye sound) \<and> light \<noteq> sound \<and> \<not> (\<forall> item. termedSeeing item \<longrightarrow> seenByEye item)"
  using assms by blast

lemma an_easy_precept_with_abundant_alternatives_and_no_rebellious_impulse_can_be_gravely_broken_even_when_the_food_is_good:
  fixes forbidden permitted :: "'f"
    and first :: "'p"
    and good allowed :: "'f \<Rightarrow> bool"
    and assaults appetiteRebels :: "'p \<Rightarrow> bool"
    and takes :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and disregards lightFault :: "'p \<Rightarrow> bool"
  assumes "good forbidden \<and> \<not> allowed forbidden \<and> good permitted \<and> allowed permitted"
    "takes first forbidden"
    "\<not> assaults first \<and> \<not> appetiteRebels first"
    "\<forall> p f. takes p f \<longrightarrow> \<not> allowed f \<longrightarrow> disregards p"
    "\<forall> p. disregards p \<longrightarrow> \<not> assaults p \<longrightarrow> \<not> appetiteRebels p \<longrightarrow> \<not> lightFault p"
  shows "(good forbidden \<and> disregards first \<and> \<not> lightFault first) \<and> (good permitted \<and> allowed permitted \<and> forbidden \<noteq> permitted) \<and> \<not> (\<forall> p f. takes p f \<longrightarrow> good f \<longrightarrow> lightFault p)"
  using assms by blast

lemma the_free_judgment_that_makes_a_fault_voluntary_cannot_be_inferred_from_sensation_and_desire_alone_even_when_another_subject_deliberately_consents:
  fixes animal human :: "'p"
    and senses desires discerns freeJudgment consents accountable :: "'p \<Rightarrow> bool"
  assumes "senses animal"
    "desires animal"
    "\<not> discerns animal"
    "\<forall> p. freeJudgment p \<longrightarrow> discerns p"
    "desires human \<and> freeJudgment human \<and> consents human"
    "\<forall> p. accountable p \<longleftrightarrow> freeJudgment p \<and> consents p"
  shows "(desires animal \<and> \<not> accountable animal) \<and> (desires human \<and> accountable human) \<and> animal \<noteq> human \<and> \<not> (\<forall> p. desires p \<longrightarrow> accountable p)"
proof -
 note h = sensation_and_appetite_are_insufficient_for_the_rational_choice_lombard_defines[where animal=animal and senses=senses and desires=desires and discerns=discerns and freeJudgment=freeJudgment, OF assms(1-4)]
 from h assms(2,5,6) show ?thesis by blast
qed

lemma in_pauls_two_readings_a_captive_inward_movement_without_consent_and_captivity_with_consent_have_different_limits:
  fixes unmoved resisted yielding :: "'e"
    and suggestion stirred restrained consented crown calledCaptive deed :: "'e \<Rightarrow> bool"
  assumes "suggestion unmoved \<and> \<not> stirred unmoved"
    "suggestion resisted \<and> stirred resisted"
    "restrained resisted"
    "\<forall> e. restrained e \<longrightarrow> \<not> consented e"
    "\<forall> e. stirred e \<longrightarrow> restrained e \<longrightarrow> crown e"
    "\<forall> e. stirred e \<longrightarrow> calledCaptive e"
    "consented yielding \<and> deed yielding \<and> calledCaptive yielding"
  shows "(calledCaptive resisted \<and> \<not> consented resisted \<and> crown resisted) \<and> (calledCaptive yielding \<and> consented yielding \<and> deed yielding) \<and> resisted \<noteq> yielding \<and> \<not> (\<forall> e. calledCaptive e \<longrightarrow> consented e)"
proof -
 note h = a_roused_impulse_can_be_restrained_before_consent_and_so_receive_the_outcome_attributed_to_resistance[where unmoved=unmoved and resisted=resisted and suggestion=suggestion and stirred=stirred and restrained=restrained and consented=consented and crown=crown, OF assms(1-5)]
 from h assms(6,7) show ?thesis by blast
qed

lemma the_three_excuses_in_luke_and_the_three_johannine_desires_can_correspond_in_reverse_order_without_the_oxen_being_a_bodily_pleasure:
  fixes estate oxen marriage :: "'e"
    and dominion tests pleasure pride curiosity flesh :: "'e \<Rightarrow> bool"
  assumes "dominion estate \<and> tests oxen \<and> pleasure marriage"
    "(\<forall> e. dominion e \<longrightarrow> pride e) \<and> (\<forall> e. tests e \<longrightarrow> curiosity e) \<and> (\<forall> e. pleasure e \<longrightarrow> flesh e)"
    "\<forall> e. curiosity e \<longrightarrow> \<not> flesh e"
  shows "(pride estate \<and> curiosity oxen \<and> flesh marriage) \<and> \<not> flesh oxen \<and> oxen \<noteq> marriage \<and> \<not> (\<forall> e. tests e \<longrightarrow> flesh e)"
  using assms by blast

lemma reasonable_inquiry_can_leave_one_person_unaware_of_a_circumstance_while_another_fails_to_apply_a_known_rule_to_an_identified_deed:
  fixes diligent distracted :: "'p"
    and sought couldLearn knowsRule canResist applies unaware excusedByCircumstance :: "'p \<Rightarrow> bool"
  assumes "sought diligent \<and> \<not> couldLearn diligent \<and> unaware diligent"
    "knowsRule distracted \<and> canResist distracted \<and> \<not> applies distracted \<and> couldLearn distracted"
    "\<forall> p. sought p \<longrightarrow> \<not> couldLearn p \<longrightarrow> unaware p \<longrightarrow> excusedByCircumstance p"
    "\<forall> p. excusedByCircumstance p \<longrightarrow> \<not> couldLearn p"
  shows "excusedByCircumstance diligent \<and> (knowsRule distracted \<and> \<not> applies distracted \<and> \<not> excusedByCircumstance distracted) \<and> diligent \<noteq> distracted \<and> \<not> (\<forall> p. \<not> applies p \<longrightarrow> excusedByCircumstance p)"
  using assms by blast

lemma a_first_sensible_movement_and_a_later_inward_consent_can_differ_in_imputability_before_any_outward_act_is_done:
  fixes first resolved :: "'e"
    and suggested moved agrees deed imputed venial mortal opposesEnd :: "'e \<Rightarrow> bool"
  assumes "suggested first \<and> moved first"
    "\<not> agrees first"
    "agrees resolved"
    "\<not> deed resolved"
    "\<forall> e. agrees e \<longrightarrow> imputed e"
    "\<forall> e. suggested e \<longrightarrow> moved e \<longrightarrow> \<not> agrees e \<longrightarrow> venial e"
    "\<forall> e. mortal e \<longrightarrow> agrees e"
    "opposesEnd resolved"
    "\<forall> e. agrees e \<longrightarrow> opposesEnd e \<longrightarrow> mortal e"
  shows "(venial first \<and> \<not> mortal first) \<and> (mortal resolved \<and> imputed resolved \<and> \<not> deed resolved) \<and> first \<noteq> resolved \<and> \<not> (\<forall> e. mortal e \<longrightarrow> deed e)"
proof -
 note h = the_unaccepted_sensitive_movement_can_be_a_venial_fault_without_the_free_rational_assent_required_for_mortal_fault[where first=first and resolved=resolved and suggested=suggested and moved=moved and agrees=agrees and deed=deed and imputed=imputed and venial=venial and mortal=mortal, OF assms(1-7)]
 from h assms(2-5,8,9) show ?thesis by blast
qed

lemma a_nearer_good_can_look_larger_until_measurement_reverses_the_comparison_without_a_change_in_the_goods_compared:
  fixes nearGood remoteGood :: "'o"
    and looksGreater measuresGreater reallyGreater :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "looksGreater nearGood remoteGood"
    "measuresGreater remoteGood nearGood"
    "\<forall> x y. measuresGreater x y \<longrightarrow> reallyGreater x y"
    "\<forall> x y. reallyGreater x y \<longrightarrow> \<not> reallyGreater y x"
  shows "(looksGreater nearGood remoteGood \<and> \<not> reallyGreater nearGood remoteGood) \<and> reallyGreater remoteGood nearGood \<and> nearGood \<noteq> remoteGood \<and> \<not> (\<forall> x y. looksGreater x y \<longrightarrow> reallyGreater x y)"
  using assms by blast

lemma the_eye_that_sees_once_but_cannot_repeat_its_operation_distinguishes_one_success_from_the_health_of_a_power:
  fixes sound fatigued :: "'o"
    and seesNow canSeeAgain healthy :: "'o \<Rightarrow> bool"
  assumes "healthy sound"
    "seesNow fatigued \<and> \<not> canSeeAgain fatigued"
    "\<forall> item. healthy item \<longrightarrow> seesNow item \<and> canSeeAgain item"
  shows "(seesNow sound \<and> canSeeAgain sound) \<and> (seesNow fatigued \<and> \<not> healthy fatigued) \<and> sound \<noteq> fatigued \<and> \<not> (\<forall> item. seesNow item \<longrightarrow> healthy item)"
  using assms by blast

end
