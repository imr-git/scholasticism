import Scholasticism.Aquinas.InjusticeItsMatterAndTheChoiceOfTheAgentDisputed
import Scholasticism.Aquinas.MoralIgnorance

namespace Aquinas.ConsentMaterialInequalityAndCulpabilityDisputed

/-- II-II.59.3, arg. 1. The objector proposes an identity of agent and patient in the same act and transfers voluntariness from the acting to the suffering. -/
theorem taking_every_self_caused_disadvantage_as_a_wrong_to_oneself_would_permit_a_willing_recipient_under_the_objection
    {P A : Type}
    (agent recipient : A → P)
    (willing : P → A → Prop)
    (deed : A)
    (samePerson : agent deed = recipient deed)
    (voluntary : willing (agent deed) deed) :
    willing (recipient deed) deed := samePerson ▸ voluntary

/-- II-II.59.3, arg. 2. The objector cites the ancient denial of burial. The existence of a penalty can establish an unspecified wrong under its premise but does not identify the wronged party. -/
theorem the_historical_civic_penalty_invoked_by_aristotle_at_most_implies_some_wrong_under_the_objectors_principle
    {A P : Type}
    (historicallyPenalized : A → Prop)
    (wrongs : A → P → Prop)
    (action : A)
    (historical : historicallyPenalized action)
    (proposedPrinciple : ∀ a, historicallyPenalized a → ∃ p, wrongs a p) :
    ∃ p, wrongs action p := proposedPrinciple action historical

/-- II-II.59.3, arg. 3. The objector assumes every wrong intended by a seller is formally suffered by the buyer and adds a consenting buyer paying above value. -/
theorem the_case_of_a_willing_buyer_challenges_the_claim_that_someone_formally_suffers_wrong_only_if_unwilling
    {A : Type}
    (intendsUnjustSale buyerConsents buyerSuffersFormally : A → Prop)
    (sale : A)
    (caseGiven : intendsUnjustSale sale ∧ buyerConsents sale)
    (correlation : ∀ a, intendsUnjustSale a → buyerSuffersFormally a) :
    buyerConsents sale ∧ buyerSuffersFormally sale := ⟨caseGiven.2, correlation sale caseGiven.1⟩

/-- II-II.59.3, s. c.. The contrary takes injustice formally and appeals to the opposition of doing and suffering. Under the passive condition a consenting recipient cannot occupy the formal role. -/
theorem the_opposed_roles_of_doing_and_suffering_injustice_place_opposite_conditions_on_the_relevant_wills_in_the_contrary
    {A : Type}
    (suffersFormally unwilling consents : A → Prop)
    (transaction : A)
    (passivity : ∀ a, suffersFormally a → unwilling a)
    (opposition : ∀ a, unwilling a → ¬ consents a)
    (consent : consents transaction) :
    ¬ suffersFormally transaction := fun h => opposition transaction (passivity transaction h) consent

/-- II-II.59.3, ad 1. Aquinas distinguishes what remains due under a claim from what the owner gives by choice. The preceding account of consent supplies the inference under the passive condition. -/
theorem a_person_who_voluntarily_gives_more_than_a_debt_does_not_formally_suffer_an_involuntary_loss
    {A : Type}
    (givesExtra willing formallySuffersWrong : A → Prop)
    (gift : A)
    (generosity : givesExtra gift)
    (consent : willing gift)
    (passiveWrong : ∀ a, formallySuffersWrong a → ¬ willing a) :
    givesExtra gift ∧ ¬ formallySuffersWrong gift := Aquinas.JusticeAndInjustice.a_voluntary_gift_beyond_a_debt_is_not_involuntary_loss givesExtra willing formallySuffersWrong gift generosity consent passiveWrong

/-- II-II.59.3, ad 2. In the historical example Aquinas distinguishes the individual considered alone, as member of a city and as a creature and image of God. The formal inference concerns only the different addressees of obligation. -/
theorem a_wrong_to_the_community_or_to_god_and_a_wrong_to_oneself_have_different_relational_terms
    {P : Type}
    (strictWrong : P → P → Prop)
    (person community : P)
    (interpersonal : ∀ p q, strictWrong p q → p ≠ q)
    (civicRelation : strictWrong person community) :
    strictWrong person community ∧ ¬ strictWrong person person := ⟨civicRelation, fun h => interpersonal person person h rfl⟩

structure UnequalTransaction where
  unequal : Bool
  agentIntendsInequality : Bool
  recipientConsents : Bool

def formallyDoesWrong (t : UnequalTransaction) : Prop :=
  t.unequal = true ∧ t.agentIntendsInequality = true

def formallySuffersWrong (t : UnequalTransaction) : Prop :=
  t.unequal = true ∧ t.recipientConsents = false

/-- II-II.59.3, ad 3. Separate the two formal descriptions even with the same unequal outward result. -/
theorem the_wills_of_the_agent_and_recipient_can_diverge_in_both_directions_for_the_same_material_inequality :
    (∃ t, formallyDoesWrong t ∧ ¬ formallySuffersWrong t) ∧
    (∃ t, formallySuffersWrong t ∧ ¬ formallyDoesWrong t) := by
  constructor
  · refine ⟨⟨true, true, true⟩, ⟨rfl, rfl⟩, ?_⟩
    exact fun h => Bool.noConfusion h.2
  · refine ⟨⟨true, false, false⟩, ⟨rfl, rfl⟩, ?_⟩
    exact fun h => Bool.noConfusion h.2

/-- II-II.59.4, arg. 1. The objection opposes venial to mortal and cites Aristotle on acts performed through ignorance. -/
theorem an_ignorant_unequal_act_judged_pardonable_in_aristotles_sense_challenges_an_unqualified_claim_about_mortal_culpability
    {A : Type}
    (materiallyUnjust pardonable mortal : A → Prop)
    (ignorantAct : A)
    (aristotle : materiallyUnjust ignorantAct ∧ pardonable ignorantAct)
    (opposition : ∀ a, pardonable a → ¬ mortal a) :
    ¬ (∀ a, materiallyUnjust a → mortal a) := fun h => opposition ignorantAct aristotle.2 (h ignorantAct aristotle.1)

/-- II-II.59.4, arg. 2. The objection takes a slight deviation from the measure and applies the Ethics on what ranks among lesser evils. -/
theorem a_small_departure_from_the_mean_would_escape_mortal_gravity_under_the_objectors_tolerability_rule
    {A : Type}
    (slight tolerable mortal : A → Prop)
    (deed : A)
    (smallDeparture : slight deed)
    (comparison : ∀ a, slight a → tolerable a)
    (proposedLimit : ∀ a, tolerable a → ¬ mortal a) :
    ¬ mortal deed := proposedLimit deed (comparison deed smallDeparture)

/-- II-II.59.4, arg. 3. The objection argues by analogy from sins opposing other virtues which do not all destroy charity. -/
theorem one_venial_offense_against_a_virtue_refutes_an_unrestricted_move_from_opposition_to_virtue_to_mortal_gravity
    {A : Type}
    (opposesVirtue mortal : A → Prop)
    (venialAct : A)
    (otherVirtue : opposesVirtue venialAct ∧ ¬ mortal venialAct) :
    ¬ (∀ a, opposesVirtue a → mortal a) := fun h => otherVirtue.2 (h venialAct otherVirtue.1)

/-- II-II.59.4, s. c.. The contrary reduces forms of injustice to classes of acts prohibited by divine law. The conclusion is stated in kind, following the qualification in the body. -/
theorem the_contrary_reaches_mortal_gravity_through_the_relation_of_injustice_to_a_prohibition_of_divine_law
    {A : Type}
    (unjust violatesDivinePrecept mortalInKind : A → Prop)
    (deed : A)
    (instanceGiven : unjust deed)
    (decalogue : ∀ a, unjust a → violatesDivinePrecept a)
    (gravity : ∀ a, violatesDivinePrecept a → mortalInKind a) :
    mortalInKind deed := gravity deed (decalogue deed instanceGiven)

/-- II-II.59.4, ad 1. Aquinas identifies ignorance of a fact in Aristotle’s passage. The prior treatment of causative involuntary ignorance gives the consequence where the loss of voluntariness is complete. -/
theorem ignorance_of_a_particular_circumstance_that_wholly_removes_voluntariness_can_exclude_personal_imputation
    {A : Type}
    (causalInvoluntaryIgnorance whollyInvoluntary voluntary culpable : A → Prop)
    (deed : A)
    (defect : causalInvoluntaryIgnorance deed)
    (ignorance : ∀ a, causalInvoluntaryIgnorance a → whollyInvoluntary a)
    (control : ∀ a, whollyInvoluntary a → ¬ voluntary a)
    (imputation : ∀ a, culpable a → voluntary a) :
    ¬ culpable deed := Aquinas.MoralIgnorance.involuntary_causal_ignorance_can_excuse_entirely causalInvoluntaryIgnorance whollyInvoluntary voluntary culpable deed defect ignorance control imputation

/-- II-II.59.4, ad 2. Aquinas’s example of one apple adds a presumption about lack of injury and displeasure. The relational qualification cannot be read off merely from counting the goods. -/
theorem small_quantity_by_itself_does_not_show_whether_the_person_would_object_to_losing_the_good
    {C : Type}
    (amount : C → Nat)
    (recipientObjects : C → Prop)
    (accepted disputed : C)
    (sameScale : amount accepted = amount disputed)
    (attitudes : ¬ recipientObjects accepted ∧ recipientObjects disputed) :
    ¬ (∀ x y, amount x = amount y → (recipientObjects x ↔ recipientObjects y)) := fun h => attitudes.1 ((h accepted disputed sameScale).2 attitudes.2)

/-- II-II.59.4, ad 3. The reply limits the argument to injury to another. Mere opposition to a virtue regulating the passions does not by itself furnish that injury premise. -/
theorem a_disorder_of_passion_that_does_not_injure_a_neighbor_falls_outside_the_particular_argument_for_injustices_gravity
    {A : Type}
    (disorderedPassion injuresNeighbor : A → Prop)
    (caseGiven : A)
    (disorder : disorderedPassion caseGiven)
    (noInjury : ¬ injuresNeighbor caseGiven) :
    ¬ (∀ a, disorderedPassion a → injuresNeighbor a) := fun h => noInjury (h caseGiven disorder)

end Aquinas.ConsentMaterialInequalityAndCulpabilityDisputed
