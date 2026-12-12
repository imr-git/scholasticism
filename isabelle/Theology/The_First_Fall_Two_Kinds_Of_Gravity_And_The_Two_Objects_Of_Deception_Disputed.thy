theory The_First_Fall_Two_Kinds_Of_Gravity_And_The_Two_Objects_Of_Deception_Disputed
  imports The_Order_Of_Suggestion_Desire_Belief_And_Action_In_Genesis_Disputed
begin

lemma augustines_argument_from_ease_of_avoiding_sin_ranks_the_condition_of_the_person:
  fixes maximalCircumstance maximalKind :: "'a \<Rightarrow> bool"
    and fall :: "'a"
  assumes "maximalCircumstance fall"
    "\<not> maximalKind fall"
  shows "\<not> (\<forall> a. maximalCircumstance a \<longrightarrow> maximalKind a)"
  by (rule exceptional_gravity_by_circumstance_does_not_imply_maximum_gravity_by_kind[where maximalByCircumstance=maximalCircumstance and maximalByKind=maximalKind and firstFault=fall, OF assms])

lemma the_inference_from_universal_mortality_to_a_maximum_by_kind_requires_a_penalty_proportionate_under_that_very_measure:
  fixes largestConsequence gravestKind :: "'a \<Rightarrow> bool"
    and fall :: "'a"
  assumes "largestConsequence fall"
  shows "(\<forall> a. largestConsequence a \<longrightarrow> gravestKind a) \<longrightarrow> gravestKind fall"
  using assms by blast

lemma being_first_in_a_history_does_not_by_itself_make_the_first_event_the_largest_by_kind:
  "\<exists>t::bool \<Rightarrow> nat. \<exists>g::bool \<Rightarrow> nat. t False < t True \<and> g False < g True"
  apply (rule exI[where x="\<lambda>p::bool. if p then (1::nat) else 0"])
  apply (rule exI[where x="\<lambda>p::bool. if p then (3::nat) else 2"])
  by simp

lemma origens_description_of_descent_by_degrees_excludes_the_lowest_stage_as_the_immediate_successor_if_an_intermediate_stage_is_required:
  fixes advance :: "'s \<Rightarrow> 's"
    and top middle bottom :: "'s"
  assumes "advance top = middle"
    "middle \<noteq> bottom"
  shows "advance top \<noteq> bottom"
  using assms by metis

lemma a_circumstance_of_unusual_ease_can_aggravate_a_fault_without_settling_the_ranking_of_its_species:
  fixes maximalCircumstance maximalKind :: "'a \<Rightarrow> bool"
    and firstAct :: "'a"
  assumes "maximalCircumstance firstAct"
    "\<not> maximalKind firstAct"
  shows "\<not> (\<forall> a. maximalCircumstance a \<longrightarrow> maximalKind a)"
  by (rule exceptional_gravity_by_circumstance_does_not_imply_maximum_gravity_by_kind[where maximalByCircumstance=maximalCircumstance and maximalByKind=maximalKind and firstFault=firstAct, OF assms])

lemma losing_original_integrity_can_explain_a_consequence_that_extends_beyond_the_particular_kind_of_act:
  fixes interruptsState removesIntegrity affectsNature greatestKind :: "'a \<Rightarrow> bool"
    and fall :: "'a"
  assumes "interruptsState fall"
    "\<forall> a. interruptsState a \<longrightarrow> removesIntegrity a"
    "\<forall> a. removesIntegrity a \<longrightarrow> affectsNature a"
    "\<not> greatestKind fall"
  shows "\<exists> a. affectsNature a \<and> \<not> greatestKind a"
  using assms by blast

lemma the_rule_from_a_per_se_order_has_no_instance_until_the_sequence_of_faults_is_shown_to_have_that_order:
  fixes chronological intrinsic :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first later :: "'a"
  assumes "chronological first later"
    "\<not> intrinsic first later"
  shows "\<not> (\<forall> a b. chronological a b \<longrightarrow> intrinsic a b)"
  using assms by blast

lemma a_known_command_and_an_error_about_the_serpents_promise_pertain_to_different_questions_of_ignorance:
  fixes eve :: "'p"
    and command promise :: "'c"
    and knows misjudges excused :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "knows eve command"
    "misjudges eve promise"
    "\<forall> p c. excused p c \<longrightarrow> \<not> knows p c"
  shows "misjudges eve promise \<and> \<not> excused eve command"
  by (rule a_known_precept_blocks_an_excuse_for_ignorance_of_that_precept[where eve=eve and command=command and promise=promise and knows=knows and misjudges=misjudges and excusedForIgnorance=excused, OF assms])

lemma the_historical_argument_from_office_applies_a_duty_premise_to_one_respect_of_the_comparison:
  fixes hasGreaterDuty breached aggravatedByOffice :: "'p \<Rightarrow> bool"
    and adam :: "'p"
  assumes "hasGreaterDuty adam"
    "breached adam"
    "\<forall> p. hasGreaterDuty p \<longrightarrow> breached p \<longrightarrow> aggravatedByOffice p"
  shows "aggravatedByOffice adam"
  using assms by blast

lemma calling_adams_expectation_presumption_requires_identifying_every_hope_of_easy_pardon_with_the_fault:
  fixes expectsPardon mitigates presumptuous :: "'a \<Rightarrow> bool"
    and caseOfAdam :: "'a"
  assumes "expectsPardon caseOfAdam \<and> mitigates caseOfAdam"
    "\<forall> a. expectsPardon a \<longrightarrow> presumptuous a"
  shows "\<exists> a. presumptuous a \<and> mitigates a"
  by (rule the_lombard_objection_requires_equating_every_hope_of_pardon_with_presumption[where hopesPardon=expectsPardon and mitigates=mitigates and countsAsPresumption=presumptuous and caseOfAdam=caseOfAdam, OF assms])

lemma the_argument_from_eves_greater_penalty_to_greater_fault_requires_the_penalties_to_order_faults_in_the_respect_compared:
  fixes moreSeverelyPunished graverInRespect :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and eve adam :: "'p"
  assumes "moreSeverelyPunished eve adam"
    "\<forall> p q. moreSeverelyPunished p q \<longrightarrow> graverInRespect p q"
  shows "graverInRespect eve adam"
  using assms by blast

lemma an_error_arising_from_an_antecedent_disordered_desire_does_not_have_the_same_excusing_force_as_an_involuntary_ignorance:
  fixes fromWilledDesire antecedentInvoluntary excusedOnThatGround :: "'e \<Rightarrow> bool"
    and belief :: "'e"
  assumes "fromWilledDesire belief"
    "\<forall> e. fromWilledDesire e \<longrightarrow> \<not> antecedentInvoluntary e"
    "\<forall> e. excusedOnThatGround e \<longrightarrow> antecedentInvoluntary e"
  shows "\<not> excusedOnThatGround belief"
  using assms by blast

lemma a_comparison_by_assigned_role_leaves_open_a_different_comparison_by_the_ambition_or_excuse:
  fixes adam eve :: "'p"
    and excuse ambition :: "'r"
    and degree :: "'p \<Rightarrow> 'r \<Rightarrow> nat"
  assumes "degree adam excuse = degree eve excuse"
    "degree adam ambition < degree eve ambition"
  shows "excuse \<noteq> ambition \<and> \<not> (\<forall> r. degree adam r = degree eve r)"
  by (rule equal_pride_in_excusing_does_not_equate_every_aspect_of_the_fault[where adam=adam and eve=eve and excuse=excuse and ambition=ambition and degree=degree, OF assms])

lemma mistaking_the_fault_for_easily_pardoned_differs_from_believing_the_promise_and_from_contempt_for_justice:
  fixes adam eve :: "'p"
    and promise leniency :: "'c"
    and believes :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and despisesJustice presumptuousAgainstSpirit :: "'p \<Rightarrow> bool"
  assumes "believes eve promise"
    "\<not> believes adam promise"
    "believes adam leniency"
    "\<not> despisesJustice adam"
    "\<forall> p. presumptuousAgainstSpirit p \<longrightarrow> despisesJustice p"
  shows "(promise \<noteq> leniency \<and> \<not> (\<forall> c. believes eve c \<longrightarrow> believes adam c)) \<and> \<not> presumptuousAgainstSpirit adam"
proof
 show "promise \<noteq> leniency \<and> \<not> (\<forall>c. believes eve c \<longrightarrow> believes adam c)"
   by (rule belief_in_leniency_and_belief_in_the_serpents_promise_are_distinct_errors[where adam=adam and eve=eve and equality=promise and leniency=leniency and believes=believes, OF assms(1-3)])
 show "\<not> presumptuousAgainstSpirit adam" using assms(4-5) by blast
qed

end
