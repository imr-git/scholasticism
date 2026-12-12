import Scholasticism.Aquinas.MoralAnger
import Scholasticism.Aquinas.TheHabitOfJusticeAndItsRelationToAnotherDisputed
import Scholasticism.Aquinas.TertiaPenanceAndVirtue

namespace Aquinas.WhoCanBeHeldAnswerableForAnInjury

/-- Both termini matter: the injury is imputed to an agent, and that agent is addressed by redress. Membership in this domain is insufficient for an actual episode. -/
theorem a_rationally_addressed_redress_requires_imputability_but_not_every_eligible_party_has_injured_us
    {P : Type} (offender neighbor : P) (angryAt imputed answerable canReceive : P → Prop)
    (passion : angryAt offender) (source : ∀ p, angryAt p → imputed p)
    (agency : ∀ p, imputed p → answerable p) (response : ∀ p, angryAt p → canReceive p)
    (innocent : answerable neighbor ∧ ¬ imputed neighbor) :
    (imputed offender ∧ answerable offender ∧ canReceive offender) ∧
    (answerable neighbor ∧ ¬ angryAt neighbor) ∧ ¬ (∀ p, answerable p → angryAt p) := by
  have eligible := MoralAnger.anger_ranges_over_those_regarded_as_answerable angryAt answerable imputed offender passion source agency
  have absent := fun h : angryAt neighbor => innocent.2 (source neighbor h)
  exact ⟨⟨source _ passion, eligible, response _ passion⟩, ⟨innocent.1, absent⟩, fun all => absent (all _ innocent.1)⟩

inductive Target | pen | horse | deceased | accountableAgent
  deriving DecidableEq

def canFeelResponse : Target → Bool
  | .horse | .accountableAgent => true
  | .pen | .deceased => false

def canCommitInjustice : Target → Bool
  | .accountableAgent => true
  | .pen | .horse | .deceased => false

def properTarget (t : Target) : Prop := canFeelResponse t = true ∧ canCommitInjustice t = true

/-- The pen and horse occur in the objection. The rational account requires both a recipient of felt redress and a subject to whom an injustice can be imputed. -/
theorem the_pen_the_horse_and_the_dead_exhibit_different_limits_of_a_rationally_directed_response :
    ∃ imaginationReports : Target → Prop, (imaginationReports .pen ∧ imaginationReports .horse) ∧
    (¬ canFeelResponse .pen = true ∧ ¬ properTarget .pen) ∧
    (canFeelResponse .horse = true ∧ ¬ properTarget .horse) ∧
    (¬ canFeelResponse .deceased = true ∧ ¬ properTarget .deceased) ∧ properTarget .accountableAgent := by
  refine ⟨fun t => t = .pen ∨ t = .horse, ?_⟩
  exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨by decide, fun h => Bool.noConfusion h.1⟩,
    ⟨rfl, fun h => Bool.noConfusion h.2⟩, ⟨by decide, fun h => Bool.noConfusion h.1⟩, rfl, rfl⟩

/-- Self-reproof involves reason and the two sensory appetites. Distinct powers subject to reason can have one bearer, whereas strict justice requires another party. -/
theorem governance_of_both_appetites_can_be_realized_within_one_bearer_without_strict_interpersonal_redress
    {F P : Type} (reason irascible concupiscible : F) (person : P) (bearer : F → P)
    (governs : F → F → Prop) (strict : P → P → Prop)
    (r : bearer reason = person) (i : bearer irascible = person) (c : bearer concupiscible = person)
    (rule : governs reason irascible ∧ governs reason concupiscible)
    (another : ∀ x y, strict x y → x ≠ y) :
    (governs reason irascible ∧ governs reason concupiscible) ∧
    (¬ strict (bearer reason) (bearer irascible) ∧ ¬ strict (bearer reason) (bearer concupiscible)) := by
  have first := TheHabitOfJusticeAndItsRelationToAnotherDisputed.the_rule_of_reason_over_appetite_within_one_person_uses_the_analogy_of_justice bearer reason irascible person r i
  have second := TheHabitOfJusticeAndItsRelationToAnotherDisputed.the_rule_of_reason_over_appetite_within_one_person_uses_the_analogy_of_justice bearer reason concupiscible person r c
  exact ⟨rule, fun h => first (another _ _ h), fun h => second (another _ _ h)⟩

/-- The penitent can reproach himself while willing reparation to a distinct offended party. The relations have different termini in the same act. -/
theorem penitential_self_reproof_can_accompany_reparation_to_another
    {E P : Type} (e : E) (self offended : P) (rebukes intendsReparation : E → P → Prop)
    (aimsAtRecompense belongsToJustice : E → Prop) (distinct : offended ≠ self)
    (penitent : rebukes e self ∧ intendsReparation e offended)
    (restores : ∀ a, intendsReparation a offended → aimsAtRecompense a)
    (justice : ∀ a, aimsAtRecompense a → belongsToJustice a) :
    (rebukes e self ∧ belongsToJustice e) ∧ (∃ other, intendsReparation e other ∧ other ≠ self) := by
  have just := Tertia.reparation_to_an_offended_party_places_penance_within_the_domain_of_justice
    E e (fun a => intendsReparation a offended) aimsAtRecompense belongsToJustice penitent.2 restores justice
  exact ⟨⟨penitent.1, just⟩, offended, penitent.2, distinct⟩

/-- The city is one historical agent of the injury. Attributing that act to it need not impute it to each inhabitant. -/
theorem one_city_can_be_the_particular_agent_of_an_act_without_each_member_being_its_agent
    {P E : Type} (city resident : P) (act : E) (member : P → P → Prop) (agent : E → P)
    (belongs : member resident city) (distinct : resident ≠ city) (publicAct : agent act = city) :
    (agent act = city ∧ member resident city) ∧ agent act ≠ resident ∧
    ¬ (∀ p, member p city → agent act = p) := by
  have excluded := fun h : agent act = resident => distinct (h.symm.trans publicAct)
  exact ⟨⟨publicAct, belongs⟩, excluded, fun all => excluded (all _ belongs)⟩

/-- A class can be hated for a common quality. Two individuals who share it need not both have performed the singular act which occasions anger. -/
theorem a_shared_description_cannot_identify_who_committed_the_particular_injury
    {P K E : Type} (a b : P) (act : E) (kind : P → K) (actor : E → P) (hatedKind : K → Prop)
    (same : kind a = kind b) (different : a ≠ b) (source : actor act = a) (aversion : hatedKind (kind a)) :
    (hatedKind (kind a) ∧ hatedKind (kind b)) ∧ actor act ≠ b ∧
    ¬ (∃ decides : K → Prop, ∀ p, decides (kind p) ↔ actor act = p) := by
  have other := fun h : actor act = b => different (source.symm.trans h)
  refine ⟨⟨aversion, same ▸ aversion⟩, other, ?_⟩
  rintro ⟨decides, all⟩
  exact other ((all b).mp (same ▸ (all a).mpr source))

inductive Reading | initialImpulse | repentance | correctionOfAnother
  deriving DecidableEq

def observesWarning (reading : Reading) (consentsToSin sinsAgain correctsInordinately : Bool) : Bool :=
  match reading with
  | .initialImpulse => !consentsToSin
  | .repentance => !sinsAgain
  | .correctionOfAnother => !correctsInordinately

/-- In the Psalm lecture the three expositions prohibit consent to a sinful impulse, further sin after repentance, and disorderly correction of another respectively. -/
theorem the_three_expositions_of_the_psalms_warning_place_different_conditions_on_the_response :
    (observesWarning .initialImpulse false true true = true ∧ observesWarning .repentance false true true = false) ∧
    (observesWarning .repentance true false true = true ∧ observesWarning .correctionOfAnother true false true = false) ∧
    (observesWarning .correctionOfAnother true true false = true ∧ observesWarning .initialImpulse true true false = false) := by decide


end Aquinas.WhoCanBeHeldAnswerableForAnInjury

