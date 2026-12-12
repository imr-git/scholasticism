import Scholasticism.Aquinas.SupplementThreeMaritalGoods

namespace Aquinas.Supplement

/-- ST Suppl. 49.3. Priority of the end (objection 1). -/
theorem offspring_is_first_under_a_ranking_that_places_the_intended_end_first
    (E : Type)
    (offspring sacrament : E)
    (intendedEnd : E → Prop)
    (priority : E → Nat)
    (endOfMarriage : intendedEnd offspring)
    (precedence : ∀ x y, intendedEnd x → priority y ≤ priority x)
    : priority sacrament ≤ priority offspring := precedence offspring sacrament endOfMarriage

/-- ST Suppl. 49.3. Genus and specific difference (objection 2). -/
theorem priority_of_a_specific_difference_would_subordinate_sacrament_if_it_contributed_only_a_generic_feature
    (E : Type)
    (fidelity offspring sacrament : E)
    (specific genericOnly : E → Prop)
    (rank : E → Nat)
    (specifics : specific fidelity ∧ specific offspring)
    (merelyGeneric : genericOnly sacrament)
    (definitionRule : ∀ x y, specific x → genericOnly y → rank y < rank x)
    : rank sacrament < rank fidelity ∧ rank sacrament < rank offspring := ⟨definitionRule fidelity sacrament specifics.1 merelyGeneric, definitionRule offspring sacrament specifics.2 merelyGeneric⟩

/-- ST Suppl. 49.3. Religious profession after an unconsummated union (objection 3). -/
theorem one_subsisting_marriage_without_its_supposed_inseparability_would_defeat_a_universal_condition_of_the_bond
    (E : Type)
    (beforeProfession : E)
    (marriage inseparable : E → Prop)
    (allegedCase : marriage beforeProfession ∧ ¬ inseparable beforeProfession)
    : ¬ (∀ x, marriage x → inseparable x) := fun h => allegedCase.2 (h beforeProfession allegedCase.1)

/-- ST Suppl. 49.3. A passing act as cause of an enduring bond (objection 4). -/
theorem change_in_the_act_of_consent_would_make_the_bond_changeable_only_if_an_effect_could_not_outlast_its_occurring_cause
    (E : Type)
    (originalConsent bond : E)
    (ceases : E → Prop)
    (causes : E → E → Prop)
    (passingAct : ceases originalConsent)
    (causal : causes originalConsent bond)
    (durationTransfer : ∀ x y, causes x y → ceases x → ceases y)
    : ceases bond := durationTransfer originalConsent bond causal passingAct

/-- ST Suppl. 49.3. Enduring effects and character (objection 5). -/
theorem lack_of_a_character_excludes_inseparability_only_if_every_enduring_sacramental_power_is_a_spiritual_character
    (E : Type)
    (marriage : E)
    (enduring character : E → Prop)
    (noCharacter : ¬ character marriage)
    (generalization : ∀ x, enduring x → character x)
    : ¬ enduring marriage := fun h => noCharacter (generalization marriage h)

/-- ST Suppl. 49.3. The good present in the definition (contrary argument 1). -/
theorem the_definition_can_prioritize_indivisibility_over_goods_that_belong_to_actual_use
    (E : Type)
    (inseparability actualOffspring actualFidelity : E)
    (inDefinition : E → Prop)
    (essentiality : E → Nat)
    (definitionOfBond : inDefinition inseparability ∧ ¬ inDefinition actualOffspring ∧ ¬ inDefinition actualFidelity)
    (comparison : ∀ x y, inDefinition x → ¬ inDefinition y → essentiality y < essentiality x)
    : essentiality actualOffspring < essentiality inseparability ∧ essentiality actualFidelity < essentiality inseparability := ⟨comparison inseparability actualOffspring definitionOfBond.1 definitionOfBond.2.1, comparison inseparability actualFidelity definitionOfBond.1 definitionOfBond.2.2⟩

/-- ST Suppl. 49.3. Priority according to dignity (contrary argument 2). -/
theorem the_sacramental_good_has_priority_in_dignity_on_the_premise_that_grace_surpasses_natural_perfection
    (E : Type)
    (fidelity offspring sacrament : E)
    (ofGrace ofNature : E → Prop)
    (dignity : E → Nat)
    (grace : ofGrace sacrament)
    (natural : ofNature fidelity ∧ ofNature offspring)
    (hierarchy : ∀ x y, ofGrace x → ofNature y → dignity y < dignity x)
    : dignity fidelity < dignity sacrament ∧ dignity offspring < dignity sacrament := ⟨hierarchy sacrament fidelity grace natural.1, hierarchy sacrament offspring grace natural.2⟩

def orderAsConstitutivePrinciple : MaritalGood → Nat
  | .offspring => 3
  | .fidelity => 2
  | .sacrament => 1

def supremeBySacramentalDignity : MaritalGood → Bool
  | .sacrament => true
  | .offspring | .fidelity => false

def belongsToBondApartFromExercise : MaritalGood → Bool
  | .sacrament => true
  | .offspring | .fidelity => false

theorem the_sacramental_good_leads_in_dignity_while_offspring_then_fidelity_precede_it_in_the_order_of_constitutive_principles
    (g : MaritalGood) :
    (supremeBySacramentalDignity g = true ↔ g = .sacrament) ∧
    (belongsToBondApartFromExercise g = true ↔ g = .sacrament) ∧
    orderAsConstitutivePrinciple .sacrament < orderAsConstitutivePrinciple .fidelity ∧
    orderAsConstitutivePrinciple .fidelity < orderAsConstitutivePrinciple .offspring := by
  cases g <;> decide

/-- ST Suppl. 49.3. First intended and last obtained (reply 1). -/
theorem offspring_can_be_first_in_intention_and_last_in_attainment_relative_to_the_same_intervening_means
    (E : Type)
    (offspring means : E)
    (firstInPlan firstInExecution : E → E → Prop)
    (planning : firstInPlan offspring means)
    (execution : firstInExecution means offspring)
    (asymmetry : ∀ x y, firstInExecution x y → ¬ firstInExecution y x)
    : firstInPlan offspring means ∧ ¬ firstInExecution offspring means := ⟨planning, asymmetry means offspring execution⟩

/-- ST Suppl. 49.3. The particular sacred reality signified (reply 2). -/
theorem a_generic_sacred_sign_can_also_have_a_specific_referent_distinguishing_the_marital_sign
    (E F : Type)
    (marriage another : E)
    (signKind : E → F)
    (sacrament : E → Prop)
    (generic : sacrament marriage ∧ sacrament another)
    (specific : signKind marriage ≠ signKind another)
    : ¬ (∀ x y, sacrament x → sacrament y → signKind x = signKind y) := fun h => specific (h marriage another generic.1 generic.2)

/-- ST Suppl. 49.3. The limit of this life (reply 3). -/
theorem the_ordinary_lifetime_bond_and_the_source_distinction_of_bodily_or_spiritual_death_have_different_conditions
    (E : Type)
    (consummated unconsummated : E)
    (bodilyDeathEnds spiritualProfessionEnds : E → Prop)
    (bodily : bodilyDeathEnds consummated)
    (spiritual : spiritualProfessionEnds unconsummated ∧ ¬ spiritualProfessionEnds consummated)
    : bodilyDeathEnds consummated ∧ spiritualProfessionEnds unconsummated ∧ ¬ (∀ x, spiritualProfessionEnds x) := ⟨bodily, spiritual.1, fun h => spiritual.2 (h consummated)⟩

/-- ST Suppl. 49.3. Duration of an act and duration intended (reply 4). -/
theorem a_short_lived_act_of_consent_can_take_a_lifelong_bond_as_its_object
    (E F : Type)
    (consent : E)
    (bond : F)
    (ceases : E → Prop)
    (takesAsObject : E → F → Prop)
    (lifelong : F → Prop)
    (temporalAct : ceases consent)
    (formalObject : takesAsObject consent bond ∧ lifelong bond)
    : ∃ x y, ceases x ∧ takesAsObject x y ∧ lifelong y := ⟨consent, bond, temporalAct, formalObject⟩

/-- ST Suppl. 49.3. An analogy with character (reply 5). -/
theorem an_enduring_capacity_for_bodily_acts_can_share_permanence_with_character_sacraments_without_being_a_spiritual_character
    (E : Type)
    (nuptialPower : E)
    (enduring forSpiritualActs character : E → Prop)
    (endures : enduring nuptialPower)
    (bodily : ¬ forSpiritualActs nuptialPower)
    (kind : ∀ x, character x → forSpiritualActs x)
    : enduring nuptialPower ∧ ¬ character nuptialPower := ⟨endures, fun h => bodily (kind nuptialPower h)⟩

/-- ST Suppl. 49.4. The alleged loss of a greater good (objection 1). -/
theorem choosing_the_lesser_good_at_the_cost_of_a_greater_one_is_disordered_under_the_objections_assessment_of_the_loss
    (E : Type)
    (rationalBenefit otherBenefit : E)
    (worthOfGood : E → Nat)
    (acceptableExchange : E → E → Prop)
    (ranking : worthOfGood otherBenefit < worthOfGood rationalBenefit)
    (rule : ∀ x y, acceptableExchange x y → worthOfGood x ≤ worthOfGood y)
    : ¬ acceptableExchange rationalBenefit otherBenefit := fun h => Nat.not_le_of_gt ranking (rule rationalBenefit otherBenefit h)

/-- ST Suppl. 49.4. What a good circumstance can repair (objection 2). -/
theorem an_intrinsically_wrong_act_cannot_be_made_good_by_a_single_additional_circumstance
    (E : Type)
    (act : E)
    (intrinsicallyWrong excusedByGoods : E → Prop)
    (disputed : intrinsicallyWrong act)
    (principle : ∀ x, intrinsicallyWrong x → ¬ excusedByGoods x)
    : ¬ excusedByGoods act := principle act disputed

/-- ST Suppl. 49.4. Passion and excess (objection 3). -/
theorem intense_pleasure_establishes_vice_only_if_intensity_itself_constitutes_immoderation
    (E : Type)
    (act : E)
    (intense immoderate vicious : E → Prop)
    (intensity : intense act)
    (identification : ∀ x, intense x → immoderate x)
    (moralRule : ∀ x, immoderate x → vicious x)
    : vicious act := moralRule act (identification act intensity)

/-- ST Suppl. 49.4. John Damascene on shame (objection 4). -/
theorem blushing_would_show_moral_fault_if_the_object_of_shame_could_only_be_a_culpable_defect
    (E : Type)
    (act : E)
    (blushesAt faulty : E → Prop)
    (shame : blushesAt act)
    (narrowReading : ∀ x, blushesAt x → faulty x)
    : faulty act := narrowReading act shame

/-- ST Suppl. 49.4. The consequence of denying all sufficiency (contrary argument 1). -/
theorem the_existence_of_a_permitted_marital_act_contradicts_the_claim_that_no_marital_good_can_ever_explain_its_rectitude
    (E : Type)
    (act : E)
    (marital licit groundedInMarriageGoods : E → Prop)
    (caseOfPermissibility : marital act ∧ licit act)
    (distinguishing : ∀ x, marital x → licit x → groundedInMarriageGoods x)
    : ∃ x, marital x ∧ groundedInMarriageGoods x := ⟨act, caseOfPermissibility.1, distinguishing act caseOfPermissibility.1 caseOfPermissibility.2⟩

/-- ST Suppl. 49.4. Due circumstances as formal conditions (contrary argument 2). -/
theorem the_presence_of_the_due_circumstances_can_exclude_wrongness_in_the_act_itself
    (E : Type)
    (act : E)
    (maritalGoods dueCircumstances wrong : E → Prop)
    (goods : maritalGoods act)
    (due : ∀ x, maritalGoods x → dueCircumstances x)
    (rule : ∀ x, dueCircumstances x → ¬ wrong x)
    : ¬ wrong act := rule act (due act goods)

/-- ST Suppl. 49.4. Interruption of an act and loss of a habit (reply 1). -/
theorem lawful_intermittent_action_can_suspend_contemplation_without_destroying_a_rational_habit
    (E : Type)
    (task : E)
    (lawfullyActive interruptsContemplation destroysHabit : E → Prop)
    (exampleOfAction : lawfullyActive task ∧ interruptsContemplation task)
    (habitIntact : ¬ destroysHabit task)
    : (∃ x, lawfullyActive x ∧ interruptsContemplation x) ∧ ¬ (∀ x, interruptsContemplation x → destroysHabit x) := ⟨⟨task, exampleOfAction⟩, fun h => habitIntact (h task exampleOfAction.2)⟩

/-- ST Suppl. 49.4. The defect accompanying the act (reply 2). -/
theorem the_penal_disobedience_of_appetite_cannot_be_used_as_an_intrinsic_fault_without_a_further_moral_premise
    (E : Type)
    (act : E)
    (penalDefect presentFault : E → Prop)
    (caseAtIssue : penalDefect act ∧ ¬ presentFault act)
    : ¬ (∀ x, penalDefect x → presentFault x) := fun h => caseAtIssue.2 (h act caseAtIssue.1)

/-- ST Suppl. 49.4. Proportion to reason (reply 3). -/
theorem intensity_within_the_prior_bound_of_reason_is_compatible_with_the_absence_of_excess
    (E : Type)
    (act : E)
    (intensity rationalLimit : E → Nat)
    (immoderate : E → Prop)
    (within : intensity act ≤ rationalLimit act)
    (definitionByProportion : ∀ x, immoderate x → rationalLimit x < intensity x)
    : ¬ immoderate act := fun h => Nat.not_lt_of_ge within (definitionByProportion act h)

/-- ST Suppl. 49.4. The wider object of shame (reply 4). -/
theorem shame_in_response_to_a_penal_defect_gives_a_counterexample_to_shame_as_a_certain_sign_of_fault
    (E : Type)
    (defect : E)
    (givesShame penal culpable : E → Prop)
    (penalty : penal defect ∧ ¬ culpable defect)
    (response : ∀ x, penal x → givesShame x)
    : ¬ (∀ x, givesShame x → culpable x) := fun h => penalty.2 (h defect (response defect penalty.1))

end Aquinas.Supplement
