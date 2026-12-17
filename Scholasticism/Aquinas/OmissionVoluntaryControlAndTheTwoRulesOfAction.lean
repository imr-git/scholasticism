import Scholasticism.Lombard.FirstEvilAndPrivationArguments
import Scholasticism.Aquinas.HabitActAndTheLossOfAnInfusedVirtue

namespace Aquinas.OmissionVoluntaryControlAndTheTwoRulesOfAction

/-- I-II.71.5, arg. 1. Since an act is required for merit, the objection infers the same requirement for fault by analogy. -/
theorem the_inference_from_merit_to_omission_requires_a_symmetry_about_positive_action
    {C : Type}
    (meritorious sinful positive : C → Prop)
    (reward : ∀ c, meritorious c → positive c)
    (symmetry : (∀ c, meritorious c → positive c) → (∀ c, sinful c → positive c)) :
    ∀ c, sinful c → positive c := symmetry reward

/-- I-II.71.5, ad 1. Dionysius’s difference between the whole cause of good and a single defect permits the two rules to be asymmetric. -/
theorem a_due_good_can_be_missing_without_the_positive_performance_required_for_merit
    {C : Type}
    (omission : C)
    (duty voluntary performs meritorious culpable : C → Prop)
    (caseOfFailure : duty omission ∧ voluntary omission ∧ ¬ performs omission)
    (defect : ∀ c, duty c → voluntary c → ¬ performs c → culpable c)
    (merit : ∀ c, meritorious c → performs c) :
    (culpable omission ∧ ¬ meritorious omission) ∧ ¬ (∀ c, culpable c → performs c) := by
  have f := defect omission caseOfFailure.1 caseOfFailure.2.1 caseOfFailure.2.2
  exact ⟨⟨f,fun h => caseOfFailure.2.2 (merit omission h)⟩,fun all => caseOfFailure.2.2 (all omission f)⟩

/-- I-II.71.5, arg. 2. The Summa cites On Free Choice. The Leonine margin points to On True Religion 14, with a comparison to the other work. The objection adds its own inference to a positive volition. -/
theorem augustines_requirement_of_voluntariness_gives_a_current_act_of_willing_only_if_voluntary_has_that_restricted_meaning
    {C : Type}
    (fault : C)
    (sinful voluntary currentVolition : C → Prop)
    (caseOfFault : sinful fault)
    (augustine : ∀ c, sinful c → voluntary c)
    (narrow : ∀ c, voluntary c → currentVolition c) :
    voluntary fault ∧ currentVolition fault := ⟨augustine fault caseOfFault,narrow fault (augustine fault caseOfFault)⟩

/-- I-II.71.5, ad 2. Aquinas invokes Ethics III for what lies within our power. He applies that description to not willing. -/
theorem the_power_to_will_or_to_refrain_supplies_a_sense_of_voluntary_without_a_present_positive_volition
    {C : Type}
    (occasion : C)
    (canWill canRefrain presentlyWills voluntary : C → Prop)
    (control : canWill occasion ∧ canRefrain occasion)
    (omission : ¬ presentlyWills occasion)
    (scope : ∀ c, canWill c → canRefrain c → voluntary c) :
    (voluntary occasion ∧ ¬ presentlyWills occasion) ∧ ¬ (∀ c, voluntary c → presentlyWills c) := by
  have v := scope occasion control.1 control.2
  exact ⟨⟨v,omission⟩,fun all => omission (all occasion v)⟩

/-- I-II.71.5, arg. 3. The objection puts the same person’s uninterrupted failure alongside an affirmative obligation whose time has yet to be specified. -/
theorem treating_every_moment_of_nonperformance_as_the_moment_when_a_duty_is_due_would_make_nonperformance_a_continuous_fault
    {T : Type}
    (absent culpable : T → Prop)
    (neverDone : ∀ t, absent t)
    (anytime : ∀ t, absent t → culpable t) :
    ∀ t, culpable t := fun t => anytime t (neverDone t)

/-- I-II.71.5, ad 3. The precept always binds but not to performance at every instant. Two moments of the same nonperformance can be morally different. -/
theorem an_affirmative_precept_can_bind_throughout_while_requiring_performance_only_at_a_particular_time
    {T : Type}
    (dueTime otherTime : T)
    (preceptBinds dueNow omitted culpable : T → Prop)
    (standing : ∀ t, preceptBinds t)
    (timing : dueNow dueTime ∧ ¬ dueNow otherTime)
    (nonperformance : omitted dueTime ∧ omitted otherTime)
    (criteria : ∀ t, omitted t → (culpable t ↔ dueNow t)) :
    (preceptBinds dueTime ∧ culpable dueTime) ∧ preceptBinds otherTime ∧ ¬ culpable otherTime := ⟨⟨standing dueTime,(criteria dueTime nonperformance.1).2 timing.1⟩,standing otherTime,fun h => timing.2 ((criteria otherTime nonperformance.2).1 h)⟩

/-- I-II.71.5, s. c.. James 4:17 describes sin through what was left undone. The author’s account of causes and voluntary control further determines when the omission is imputable. -/
theorem james_case_of_knowing_the_good_and_not_doing_it_supplies_a_form_of_culpable_nonperformance
    {C : Type}
    (occasion : C)
    (knowsGood doesGood culpable : C → Prop)
    (text : knowsGood occasion ∧ ¬ doesGood occasion)
    (james : ∀ c, knowsGood c → ¬ doesGood c → culpable c) :
    ∃ c, ¬ doesGood c ∧ culpable c := ⟨occasion,text.2,james occasion text.1 text.2⟩

/-- I-II.71.5, co.. Lombard II.35 reports the same example of not attending church. Aquinas distinguishes deliberate refusal, other voluntary causes and a hindrance beyond the person’s power. The earlier option model expresses the negative constituent. -/
theorem the_reported_contempt_account_explains_one_failure_to_attend_while_nonperformance_alone_does_not_distinguish_refusal_from_illness
    {P : Type}
    (refusing sick : P)
    (attends contempt outsideControl culpable : P → Prop)
    (refusal : ¬ attends refusing)
    (intention : contempt refusing)
    (illness : ¬ attends sick)
    (innocence : ¬ contempt sick)
    (illnessBeyondPower : outsideControl sick)
    (exemption : ∀ p, outsideControl p → ¬ culpable p)
    (deliberate : ∀ p, ¬ attends p → contempt p → culpable p) :
    ((∃ p, ¬ attends p ∧ contempt p) ∧ ¬ (∀ p, ¬ attends p → contempt p)) ∧ culpable refusing ∧ ¬ culpable sick := ⟨Lombard.a_negative_description_of_omission_can_signify_a_real_culpable_choice refusing sick attends contempt refusal intention illness innocence,deliberate refusing refusal intention,exemption sick illnessBeyondPower⟩

/-- I-II.71.6, arg. 1. The argument presses the preceding article against the grammar of Augustine’s definition. Here material inclusion is construed as a positive act only. -/
theorem the_positive_reading_of_word_deed_and_desire_would_leave_out_the_case_of_omission
    {C : Type}
    (omission : C)
    (sinful positive withinDefinition : C → Prop)
    (caseOfOmission : sinful omission ∧ ¬ positive omission)
    (literal : ∀ c, withinDefinition c → positive c) :
    sinful omission ∧ ¬ (∀ c, sinful c → withinDefinition c) := ⟨caseOfOmission.1,fun all => caseOfOmission.2 (literal omission (all omission caseOfOmission.1))⟩

/-- I-II.71.6, ad 1. Aquinas invokes Augustine on begotten and unbegotten in Trinity V. The analogy extends said and done to corresponding cases of the voluntarily unsaid or undone. -/
theorem affirmation_and_negation_can_share_a_genus_without_having_the_same_truth_value
    {D G : Type}
    (performedCase omittedCase : D)
    (genusOf : D → G)
    (performed : D → Prop)
    (genus : genusOf performedCase = genusOf omittedCase)
    (opposite : performed performedCase ∧ ¬ performed omittedCase) :
    (genusOf performedCase = genusOf omittedCase ∧ performedCase ≠ omittedCase) ∧ ¬ (∀ x y, genusOf x = genusOf y → (performed x ↔ performed y)) := ⟨⟨genus,fun e => opposite.2 (e ▸ opposite.1)⟩,fun all => opposite.2 ((all performedCase omittedCase genus).1 opposite.1)⟩

/-- I-II.71.6, arg. 2. Augustine’s On Two Souls speaks of a will to attain or keep what justice forbids. The objection takes the will’s primacy as grounds for omitting mention of outward speech and deed. -/
theorem a_definition_at_the_level_of_volition_would_seem_sufficient_if_every_other_component_of_fault_reduced_to_the_first_cause
    {A : Type}
    (fault : A)
    (willed coveredByDesire fullyDescribed : A → Prop)
    (definitionOfWill : willed fault)
    (broadDesire : ∀ a, willed a → coveredByDesire a)
    (sufficiency : ∀ a, coveredByDesire a → fullyDescribed a) :
    fullyDescribed fault := sufficiency fault (broadDesire fault definitionOfWill)

/-- I-II.71.6, ad 2. The human act may be commanded by the will and still be a constituent of the fault in its own right. -/
theorem the_wills_causality_does_not_remove_the_outward_act_from_what_can_be_worked_or_said_wrongly
    {A : Type}
    (utterance : A)
    (commanded outward disordered constituent : A → Prop)
    (word : commanded utterance ∧ outward utterance ∧ disordered utterance)
    (inclusion : ∀ a, commanded a → outward a → disordered a → constituent a) :
    (commanded utterance ∧ constituent utterance) ∧ outward utterance := ⟨⟨word.1,inclusion utterance word.1 word.2.1 word.2.2⟩,word.2.1⟩

/-- I-II.71.6, arg. 3. Augustine’s accounts in On Free Choice and Eighty-Three Questions are read as requiring an explicit relation to eternal goods and the right order of enjoyment and use. -/
theorem defining_fault_by_turning_from_the_end_would_expose_a_gap_if_contrariety_to_law_were_silent_about_the_end
    {A : Type}
    (fault : A)
    (abandonsEnd lawfulSpecification : A → Prop)
    (disorder : abandonsEnd fault)
    (supposedLimit : ∀ a, lawfulSpecification a → ¬ abandonsEnd a) :
    ¬ lawfulSpecification fault := fun h => supposedLimit fault h disorder

/-- I-II.71.6, ad 3. The law orders a person to the end first and consequently orders what serves that end. -/
theorem the_eternal_laws_ordering_of_end_and_means_can_cover_both_aversion_from_the_end_and_other_disorders
    {A : Type}
    (abandonsEnd disordersMeans againstLaw : A → Prop)
    (a b : A)
    (departure : abandonsEnd a)
    (means : disordersMeans b)
    (endRule : ∀ x, abandonsEnd x → againstLaw x)
    (wayRule : ∀ x, disordersMeans x → againstLaw x) :
    againstLaw a ∧ againstLaw b := ⟨endRule a departure,wayRule b means⟩

/-- I-II.71.6, arg. 4. The objection distinguishes the reason for a positive prohibition from the antecedent disorder that explains the prohibition. -/
theorem a_fault_that_is_prohibited_because_already_bad_tests_the_interpretation_that_every_fault_is_made_bad_by_a_positive_enactment
    {A : Type}
    (wrong : A)
    (alreadyBad madeBadByStatute : A → Prop)
    (priorFault : alreadyBad wrong ∧ ¬ madeBadByStatute wrong) :
    ¬ (∀ a, alreadyBad a → madeBadByStatute a) := fun all => priorFault.2 (all wrong priorFault.1)

/-- I-II.71.6, ad 4. Aquinas distinguishes positive enactment and the prior standard of rational order contained in eternal law. The act’s intrinsic disorder is what makes it contrary to the latter. -/
theorem an_act_antagonistic_to_natural_right_can_be_prior_to_its_prohibition_in_positive_law
    {A : Type}
    (act : A)
    (disordered againstNaturalRight againstEternalRule madeBadByStatute : A → Prop)
    (caseOfFault : disordered act ∧ ¬ madeBadByStatute act)
    (naturalMeasure : ∀ a, disordered a → againstNaturalRight a)
    (eternalMeasure : ∀ a, againstNaturalRight a → againstEternalRule a) :
    (againstNaturalRight act ∧ againstEternalRule act) ∧ ¬ madeBadByStatute act := by
  have n := naturalMeasure act caseOfFault.1
  exact ⟨⟨n,eternalMeasure act n⟩,caseOfFault.2⟩

/-- I-II.71.6, arg. 5. Dionysius describes human evil by departure from reason. The objection takes that description to displace eternal law in a definition. -/
theorem the_proximate_rule_of_human_reason_would_exhaust_the_definition_only_if_every_relevant_standard_were_proximate
    {R : Type}
    (reason : R)
    (proximate belongsInDefinition : R → Prop)
    (dionysius : proximate reason)
    (criterion : ∀ r, proximate r → belongsInDefinition r) :
    belongsInDefinition reason := criterion reason dionysius

/-- I-II.71.6, ad 5. The moral philosopher considers irrationality; the theologian also considers offense against God and the revealed matters of faith. Different scopes do not exclude agreement on matters accessible to reason. -/
theorem a_theological_rule_with_a_revealed_object_can_go_beyond_the_reach_of_unaided_moral_reason
    {A : Type}
    (common revealed : A)
    (inRationalScope inTheologicalScope : A → Prop)
    (shared : inRationalScope common ∧ inTheologicalScope common)
    (faith : inTheologicalScope revealed ∧ ¬ inRationalScope revealed) :
    (inRationalScope common ∧ inTheologicalScope common) ∧ ¬ (∀ a, inTheologicalScope a → inRationalScope a) := ⟨shared,fun all => faith.2 (all revealed faith.1)⟩

/-- I-II.71.6, co.. Augustine’s definition gives word, deed or desire, and then their opposition to the eternal rule. Aquinas distinguishes acts elicited and commanded by the will and identifies reason as a proximate rule. -/
theorem the_substance_of_the_voluntary_act_and_its_failure_of_due_measure_distinguish_the_material_and_formal_descriptions_of_fault
    {A : Type}
    (deed : A)
    (human againstLaw disordered sinful : A → Prop)
    (material : human deed)
    (rule : againstLaw deed)
    (measure : ∀ a, againstLaw a → disordered a)
    (account : ∀ a, human a → disordered a → sinful a) :
    (human deed ∧ disordered deed) ∧ sinful deed := ⟨⟨material,measure deed rule⟩,Aquinas.MoralVice.formal_and_material_conditions_of_sin human againstLaw disordered sinful deed material rule measure account⟩

end Aquinas.OmissionVoluntaryControlAndTheTwoRulesOfAction
