import Scholasticism.Aquinas.SupplementDeterminingAnOrdainedPower

namespace Aquinas.Supplement

/-- ST Suppl. 35.1. The kind of grace suited to ignorance (objection 1). -/
theorem an_exclusively_intellectual_remedy_for_ignorance_would_give_no_reason_for_sanctifying_grace
    (E : Type)
    (order : E)
    (exclusivelyAgainstIgnorance sanctifyingGift : E → Prop)
    (proposedAim : exclusivelyAgainstIgnorance order)
    (distinctGifts : ∀ x, exclusivelyAgainstIgnorance x → ¬ sanctifyingGift x)
    : ¬ sanctifyingGift order := distinctGifts order proposedAim

/-- ST Suppl. 35.1. Distinct functions and shared gifts (objection 2). -/
theorem a_gift_shared_by_all_cannot_explain_the_distinction_of_offices_if_its_presence_is_the_only_criterion
    (E : Type)
    (minister lay : E)
    (sanctifyingGift holdsOffice : E → Prop)
    (commonGift : sanctifyingGift minister ∧ sanctifyingGift lay)
    (distinction : holdsOffice minister ∧ ¬ holdsOffice lay)
    : ¬ (∀ x, holdsOffice x ↔ sanctifyingGift x) := fun h => distinction.2 ((h lay).mpr commonGift.2)

/-- ST Suppl. 35.1. A cause and an antecedent disposition (objection 3). -/
theorem what_already_exists_before_ordination_is_not_first_produced_at_ordination_if_the_effect_is_fixed_at_one_level
    (E : Type)
    (ordinand : E)
    (alreadyInGrace firstReceivesGrace : E → Prop)
    (fitness : alreadyInGrace ordinand)
    (priority : ∀ x, firstReceivesGrace x → ¬ alreadyInGrace x)
    : ¬ firstReceivesGrace ordinand := fun h => priority ordinand h fitness

/-- ST Suppl. 35.1. Lombard’s sevenfold comparison (contrary argument 1). -/
theorem the_gifts_signified_by_the_seven_grades_entail_grace_under_the_received_sacramental_premises
    (E : Type)
    (orders : E)
    (signifiesSevenGifts givesSevenGifts givesGrace : E → Prop)
    (lombard : signifiesSevenGifts orders)
    (effectsSignified : ∀ r, signifiesSevenGifts r → givesSevenGifts r)
    (inseparable : ∀ r, givesSevenGifts r → givesGrace r)
    : givesGrace orders := inseparable orders (effectsSignified orders lombard)

/-- ST Suppl. 35.1. The definition of a sacrament of the new law (contrary argument 2). -/
theorem orders_confers_grace_insofar_as_it_meets_the_new_law_definition_that_makes_a_sacrament_a_cause_of_grace
    (E : Type)
    (orders : E)
    (newLawSacrament causeOfGrace : E → Prop)
    (kind : newLawSacrament orders)
    (account : ∀ r, newLawSacrament r → causeOfGrace r)
    : causeOfGrace orders := account orders kind

/-- ST Suppl. 35.1. Whose ignorance is remedied (reply 1). -/
theorem a_commission_to_teach_can_address_the_peoples_ignorance_while_the_minister_still_has_something_to_learn
    (E : Type)
    (minister people : E)
    (assignedToTeach : E → E → Prop)
    (ignorantOfSomething : E → Prop)
    (appointment : assignedToTeach minister people)
    (stillLearning : ignorantOfSomething minister)
    : ¬ (∀ x y, assignedToTeach x y → ¬ ignorantOfSomething x) := fun h => h minister people appointment stillLearning

/-- ST Suppl. 35.1. Charity and the proper exercise of gifts (reply 2). -/
theorem a_suitable_exercise_of_a_distinctive_gift_can_require_a_grace_common_to_other_members
    (E : Type)
    (minister : E)
    (suitablyExercises charity sanctifyingGrace : E → Prop)
    (worthyAct : suitablyExercises minister)
    (fittingness : ∀ x, suitablyExercises x → charity x)
    (graceCondition : ∀ x, charity x → sanctifyingGrace x)
    : sanctifyingGrace minister := graceCondition minister (fittingness minister worthyAct)

/-- ST Suppl. 35.1. A prior gift and a further gift (reply 3). -/
theorem a_positive_increment_is_consistent_with_an_antecedent_measure_already_sufficient_for_membership
    (memberThreshold priorMeasure increment : Nat)
    (priorFitness : memberThreshold ≤ priorMeasure)
    (additionalGift : 0 < increment)
    : memberThreshold ≤ priorMeasure ∧ priorMeasure < priorMeasure + increment := ⟨priorFitness, Nat.lt_add_of_pos_right additionalGift⟩

/-- ST Suppl. 35.2. The offices of porter and acolyte (objection 1). -/
theorem assigning_a_minor_order_only_a_bodily_action_would_exclude_character_if_character_requires_spiritual_power
    (E : Type)
    (minor : E)
    (spiritualMinistry hasCharacter : E → Prop)
    (merelyPhysical : ¬ spiritualMinistry minor)
    (characterRule : ∀ x, hasCharacter x → spiritualMinistry x)
    : ¬ hasCharacter minor := fun h => merelyPhysical (characterRule minor h)

/-- ST Suppl. 35.2. A return to the lay state (objection 2). -/
theorem return_to_lay_status_disproves_character_only_if_a_change_of_status_erases_the_mark
    (E : Type)
    (cleric : E)
    (mayReturnToLay hasCharacter : E → Prop)
    (returnAllowed : mayReturnToLay cleric)
    (statusIdentity : ∀ x, hasCharacter x → ¬ mayReturnToLay x)
    : ¬ hasCharacter cleric := fun h => statusIdentity cleric h returnAllowed

/-- ST Suppl. 35.2. Reception or direct dispensation (objection 3). -/
theorem the_exclusion_of_lower_orders_follows_only_if_the_only_new_character_is_that_of_a_principal_dispenser
    (E : Type)
    (lower : E)
    (newReceptivePower principalDispenser hasCharacter : E → Prop)
    (baptismSufficient : ¬ newReceptivePower lower)
    (priestlyLimit : ¬ principalDispenser lower)
    (exhaustive : ∀ x, hasCharacter x → newReceptivePower x ∨ principalDispenser x)
    : ¬ hasCharacter lower := fun h => (exhaustive lower h).elim baptismSufficient priestlyLimit

/-- ST Suppl. 35.2. The negative test of repetition (contrary argument 1). -/
theorem nonrepetition_of_every_order_entails_character_under_the_contrarys_repeatability_principle
    (E : Type)
    (isOrder repeatable hasCharacter : E → Prop)
    (noReiteration : ∀ x, isOrder x → ¬ repeatable x)
    (alternative : ∀ x, ¬ hasCharacter x → repeatable x)
    : ∀ x, isOrder x → hasCharacter x := by
  intro x hx
  apply Classical.byContradiction
  intro absent
  exact noReiteration x hx (alternative x absent)

/-- ST Suppl. 35.2. Distinction in each order (contrary argument 3). -/
theorem distinction_in_each_grade_yields_character_when_the_distinction_is_a_permanent_sacramental_designation
    (E : Type)
    (isOrder permanentlySetApart hasCharacter : E → Prop)
    (distinguishes : ∀ x, isOrder x → permanentlySetApart x)
    (definingMark : ∀ x, permanentlySetApart x → hasCharacter x)
    : ∀ x, isOrder x → hasCharacter x := fun x hx => definingMark x (distinguishes x hx)

inductive DebateGrade where
  | minor | sacredBelowPriest | priest
  deriving DecidableEq

inductive ExtentOfOrdinalCharacter where
  | priestOnly | sacredOnly | everyGrade
  deriving DecidableEq

def marksDebateGrade : ExtentOfOrdinalCharacter → DebateGrade → Bool
  | .priestOnly, g => g == .priest
  | .sacredOnly, g => g != .minor
  | .everyGrade, _ => true

/-- ST Suppl. 35.2, main answer. What the two test cases determine. -/
theorem the_three_opinions_on_character_diverge_at_the_deacon_and_the_minor_order
    (view : ExtentOfOrdinalCharacter) :
    marksDebateGrade view .priest = true ∧
    ((marksDebateGrade view .sacredBelowPriest = true ∧ marksDebateGrade view .minor = false) ↔ view = .sacredOnly) ∧
    ((∀ g, marksDebateGrade view g = true) ↔ view = .everyGrade) := by
  constructor
  · cases view <;> rfl
  constructor
  · cases view <;> decide
  · constructor
    · intro allGrades
      have low := allGrades .minor
      clear allGrades
      cases view <;> simp_all [marksDebateGrade]
    · rintro rfl g
      rfl

/-- ST Suppl. 35.2. Admitting people to view the sacred rites (reply 1). -/
theorem the_porters_action_can_be_bodily_in_execution_and_ordered_to_sacramental_distribution
    (E : Type)
    (porterAct : E)
    (bodily servesAccess spiritualOfficeRequired : E → Prop)
    (action : bodily porterAct ∧ servesAccess porterAct)
    (relationToRite : ∀ x, servesAccess x → spiritualOfficeRequired x)
    : bodily porterAct ∧ spiritualOfficeRequired porterAct := ⟨action.1, relationToRite porterAct action.2⟩

/-- ST Suppl. 35.2. What happens on return to clerical life (reply 2). -/
theorem no_reordination_on_return_can_evidence_an_enduring_character_despite_a_lay_interval
    (E : Type)
    (formerCleric : E)
    (hadLayInterval reordainedOnReturn retainedMark : E → Prop)
    (layInterval : hadLayInterval formerCleric)
    (noRepeat : ¬ reordainedOnReturn formerCleric)
    (practice : ∀ x, ¬ retainedMark x → reordainedOnReturn x)
    : hadLayInterval formerCleric ∧ retainedMark formerCleric := by
  refine ⟨layInterval, Classical.byContradiction ?_⟩
  intro h
  exact noRepeat (practice formerCleric h)

end Aquinas.Supplement
