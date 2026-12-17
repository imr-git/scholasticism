import Scholasticism.Aquinas.SupplementCompetenceAndMinisterialFitness

namespace Aquinas.Supplement

/-- ST Suppl. 36.4. How many helpers are needed (objection 1). -/
theorem a_shortage_of_fully_qualified_assistants_would_excuse_an_unfit_promotion_only_under_a_numerical_needs_rule
    (E : Type)
    (diocese : E)
    (needsAssistants lacksEnoughFit mayPromoteUnfit : E → Prop)
    (demand : needsAssistants diocese)
    (allegedShortage : lacksEnoughFit diocese)
    (quantityRule : ∀ x, needsAssistants x → lacksEnoughFit x → mayPromoteUnfit x)
    : mayPromoteUnfit diocese := quantityRule diocese demand allegedShortage

/-- ST Suppl. 36.4. Temporal competence (objection 2). -/
theorem a_candidate_useful_for_temporal_administration_qualifies_for_sacred_office_only_if_that_usefulness_is_sufficient
    (E : Type)
    (candidate : E)
    (effectiveAdministrator fittedForOrdination : E → Prop)
    (abilities : effectiveAdministrator candidate)
    (sufficiency : ∀ x, effectiveAdministrator x → fittedForOrdination x)
    : fittedForOrdination candidate := sufficiency candidate abilities

/-- ST Suppl. 36.4. The inference from observed inquiry (objection 3). -/
theorem a_failure_to_observe_universal_inquiry_tells_against_culpability_only_if_such_inquiry_would_necessarily_be_observed
    (E : Type)
    (setting : E)
    (bishopsAccountable maximumInquiryObserved : E → Prop)
    (practice : ¬ maximumInquiryObserved setting)
    (operationalAssumption : ∀ x, bishopsAccountable x → maximumInquiryObserved x)
    : ¬ bishopsAccountable setting := fun h => practice (operationalAssumption setting h)

/-- ST Suppl. 36.4. Eli’s failure to correct (contrary argument 1). -/
theorem the_case_of_eli_supports_the_graver_promotion_case_via_a_comparative_moral_principle
    (E : Type)
    (neglect promotion : E)
    (worse : E → E → Prop)
    (grave : E → Prop)
    (eli : grave neglect)
    (comparison : worse promotion neglect)
    (moralOrder : ∀ x y, worse x y → grave y → grave x)
    : grave promotion := moralOrder promotion neglect comparison eli

/-- ST Suppl. 36.4. The good exposed to danger (contrary argument 2). -/
theorem the_argument_from_endangered_temporal_goods_to_endangered_spiritual_goods_requires_a_known_grave_risk
    (E : Type)
    (promotion : E)
    (exposesSpiritualGood graveFault : E → Prop)
    (contempt : exposesSpiritualGood promotion)
    (priority : ∀ x, exposesSpiritualGood x → graveFault x)
    : graveFault promotion := priority promotion contempt

/-- ST Suppl. 36.4. A smaller sufficient number (reply 1). -/
theorem a_sufficient_fitting_staff_can_be_smaller_than_the_current_staff
    (needed sufficientStaff current : Nat)
    (sufficiency : needed ≤ sufficientStaff)
    (fewer : sufficientStaff < current)
    : needed < current ∧ ¬ current ≤ sufficientStaff := ⟨Nat.lt_of_le_of_lt sufficiency fewer, Nat.not_le_of_gt fewer⟩

/-- ST Suppl. 36.4. Temporal means and a spiritual end (reply 2). -/
theorem subordination_of_temporal_advantage_to_a_spiritual_end_rules_out_an_action_which_would_sacrifice_that_end
    (E : Type)
    (promotion : E)
    (bringsTemporalGain harmsSpiritualEnd justifiedByGain : E → Prop)
    (benefit : bringsTemporalGain promotion)
    (harm : harmsSpiritualEnd promotion)
    (priority : ∀ x, justifiedByGain x → ¬ harmsSpiritualEnd x)
    : bringsTemporalGain promotion ∧ ¬ justifiedByGain promotion := ⟨benefit, fun h => priority promotion h harm⟩

/-- ST Suppl. 36.4. Evidence proportionate to the office (reply 3). -/
theorem inquiry_proportionate_to_office_can_require_positive_testimony_beyond_absence_of_known_fault
    (E : Type)
    (candidate : E)
    (knownFault positivelyAttested authorizedAfterInquiry : E → Prop)
    (ignoranceOfFault : ¬ knownFault candidate)
    (noAttestation : ¬ positivelyAttested candidate)
    (highOffice : ∀ x, authorizedAfterInquiry x → positivelyAttested x)
    : ¬ knownFault candidate ∧ ¬ authorizedAfterInquiry candidate := ⟨ignoranceOfFault, fun h => noAttestation (highOffice candidate h)⟩

/-- ST Suppl. 36.5. The apparent dilemma (objection 1). -/
theorem a_forced_choice_between_faulty_action_and_faulty_omission_requires_excluding_other_courses
    (E : Type)
    (acts failsToAct incursFault : E → Prop)
    (exhaustive : ∀ p, acts p ∨ failsToAct p)
    (actsWrongly : ∀ p, acts p → incursFault p)
    (omitsWrongly : ∀ p, failsToAct p → incursFault p)
    : ∀ p, incursFault p := fun p => (exhaustive p).elim (actsWrongly p) (omitsWrongly p)

/-- ST Suppl. 36.5. The reach of a dispensation (objection 2). -/
theorem a_dispensation_would_relax_the_rule_only_if_this_kind_of_law_were_dispensable
    (E : Type)
    (requirement : E)
    (dispensable relaxed : E → Prop)
    (powerToRelax : dispensable requirement)
    (assumedGrant : ∀ r, dispensable r → relaxed r)
    : relaxed requirement := assumedGrant requirement powerToRelax

/-- ST Suppl. 36.5. Receiving and sharing responsibility (objection 3). -/
theorem the_recipients_fault_follows_only_if_receiving_from_a_wrongdoing_minister_is_itself_participation_in_the_wrong
    (E : Type)
    (recipient : E)
    (receivesFromMinister sharesWrong graveFault : E → Prop)
    (receipt : receivesFromMinister recipient)
    (assimilation : ∀ x, receivesFromMinister x → sharesWrong x)
    (participationRule : ∀ x, sharesWrong x → graveFault x)
    : graveFault recipient := participationRule recipient (assimilation recipient receipt)

/-- ST Suppl. 36.5. Many acts in one execution of office (objection 4). -/
theorem counting_every_partial_act_separately_requires_a_one_to_one_mapping_from_actions_to_faults
    (E F : Type)
    (first second : E)
    (faultOf : E → F)
    (separateActs : first ≠ second)
    (individuates : ∀ x y, faultOf x = faultOf y → x = y)
    : faultOf first ≠ faultOf second := fun h => separateActs (individuates first second h)

/-- ST Suppl. 36.5. Dionysius’s letter to Demophilus (contrary argument 1). -/
theorem the_dionysian_description_of_presumptuous_ministry_yields_the_moral_conclusion_under_the_articles_severity_rule
    (E : Type)
    (actOfOffice : E)
    (unworthyPerformance profanesSigns graveFault : E → Prop)
    (conduct : unworthyPerformance actOfOffice)
    (dionysius : ∀ x, unworthyPerformance x → profanesSigns x)
    (gravity : ∀ x, profanesSigns x → graveFault x)
    : graveFault actOfOffice := gravity actOfOffice (dionysius actOfOffice conduct)

/-- ST Suppl. 36.5. From reception of the office to its exercise (contrary argument 2). -/
theorem the_graver_case_of_exercising_an_office_includes_the_fitness_required_when_it_is_received
    (E : Type)
    (seeks acts : E)
    (graver : E → E → Prop)
    (graveFault : E → Prop)
    (entry : graveFault seeks)
    (exercise : graver acts seeks)
    (comparativeRule : ∀ x y, graver x y → graveFault y → graveFault x)
    : graveFault acts := comparativeRule acts seeks exercise entry

/-- ST Suppl. 36.5. Breaking the apparent dilemma (reply 1). -/
theorem repentance_or_resignation_supplies_a_course_outside_the_two_faulty_alternatives
    (E : Type)
    (repentance resignation : E)
    (changesFault releasesDuty permissible : E → Prop)
    (first : changesFault repentance ∧ permissible repentance)
    (second : releasesDuty resignation ∧ permissible resignation)
    : (∃ c, changesFault c ∧ permissible c) ∧ (∃ c, releasesDuty c ∧ permissible c) := ⟨⟨repentance, first⟩, ⟨resignation, second⟩⟩

/-- ST Suppl. 36.5. What the author treats as natural law (reply 2). -/
theorem the_rule_to_handle_holy_things_holily_is_outside_dispensation_on_the_stated_account_of_natural_law
    (E : Type)
    (ruleOfReverence : E)
    (naturalLaw canDispense : E → Prop)
    (kind : naturalLaw ruleOfReverence)
    (limit : ∀ r, naturalLaw r → ¬ canDispense r)
    : ¬ canDispense ruleOfReverence := limit ruleOfReverence kind

/-- ST Suppl. 36.5. Receiving, inducing and present knowledge (reply 3). -/
theorem a_duty_to_receive_from_a_recognized_minister_does_not_equate_to_permission_to_provoke_an_act_outside_necessity
    (E : Type)
    (subject : E)
    (obligedToReceive knowsFault emergency safeToInduce : E → Prop)
    (obedience : obligedToReceive subject)
    (presentKnowledge : knowsFault subject)
    (ordinary : ¬ emergency subject)
    (caution : ∀ x, knowsFault x → safeToInduce x → emergency x)
    : obligedToReceive subject ∧ ¬ safeToInduce subject := ⟨obedience, fun h => ordinary (caution subject presentKnowledge h)⟩

/-- ST Suppl. 36.5. How occasions are counted (reply 4). -/
theorem a_distinct_occasional_use_of_office_is_the_unit_of_the_authors_rule_for_repeated_fault
    (E : Type)
    (first second : E)
    (actsAsMinister inDisorder graveFault : E → Prop)
    (occasions : first ≠ second)
    (ministerial : actsAsMinister first ∧ actsAsMinister second)
    (faultAtBoth : inDisorder first ∧ inDisorder second)
    (countRule : ∀ x, actsAsMinister x → inDisorder x → graveFault x)
    : ∃ x y, x ≠ y ∧ graveFault x ∧ graveFault y := ⟨first, second, occasions, countRule first ministerial.1 faultAtBoth.1, countRule second ministerial.2 faultAtBoth.2⟩

end Aquinas.Supplement
