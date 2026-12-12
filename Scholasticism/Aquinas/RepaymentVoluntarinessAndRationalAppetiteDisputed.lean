import Scholasticism.Aquinas.TheHabitOfJusticeAndItsRelationToAnotherDisputed
import Scholasticism.Aquinas.MoralVoluntary
import Scholasticism.Aquinas.MoralCardinalVirtues

namespace Aquinas.RepaymentVoluntarinessAndRationalAppetiteDisputed

/-- II-II.58.3, arg. 1. Luke 17 calls the servants unprofitable. The objection applies the same predicate to the utility of virtue under Ambrose’s account. -/
theorem equating_every_kind_of_usefulness_would_exclude_an_owed_deed_from_virtuous_acts_on_the_objectors_reading_of_luke
    {A : Type}
    (useful virtuous : A → Prop)
    (owedAct : A)
    (readingOfLuke : ¬ useful owedAct)
    (ambroseReading : ∀ a, virtuous a → useful a) :
    ¬ virtuous owedAct := fun h => readingOfLuke (ambroseReading owedAct h)

/-- II-II.58.3, arg. 2. The objector takes the necessity of paying a due under a single exclusion of merit. -/
theorem if_every_kind_of_necessity_excluded_merit_an_obligatory_payment_would_fail_the_objectors_test_for_virtue
    {A : Type}
    (necessitated meritorious virtuous : A → Prop)
    (payment : A)
    (owed : necessitated payment)
    (exclusion : ∀ a, necessitated a → ¬ meritorious a)
    (criterion : ∀ a, virtuous a → meritorious a) :
    ¬ virtuous payment := fun h => exclusion payment owed (criterion payment h)

/-- II-II.58.3, arg. 3. The objector applies the distinction of facere and agere to the just outward work as if externality settled its classification. -/
theorem classifying_every_external_operation_under_making_would_remove_an_external_just_work_from_the_domain_of_moral_action
    {A : Type}
    (external productive practical : A → Prop)
    (justWork : A)
    (outward : external justWork)
    (classification : ∀ a, external a → productive a)
    (exclusion : ∀ a, productive a → ¬ practical a) :
    ¬ practical justWork := exclusion justWork (classification justWork outward)

/-- II-II.58.3, s. c. Apply the division of the cardinal virtues to Gregory's listed member justice. -/
theorem justice_has_a_determinate_task_in_the_fourfold_division_invoked_by_gregory :
    ∃ a, Aquinas.MoralCardinalVirtues.chiefVirtue a = .justice ∧
      ∀ b, Aquinas.MoralCardinalVirtues.chiefVirtue b = .justice → b = a :=
  Aquinas.MoralCardinalVirtues.four_tasks_distinguish_four_virtues .justice

/-- II-II.58.3, ad 1. The first difference is the unpaid balance, the second is the surplus. -/
theorem exact_repayment_removes_the_shortfall_without_adding_a_surplus_to_the_creditors_claim
    (due paid extra : Nat) (settled : due = paid) :
    due - paid = 0 ∧ paid - due = 0 ∧ (paid + extra) - due = extra := by
  omega

/-- II-II.58.3, ad 2. Aquinas distinguishes necessity of obligation from coercion. The earlier analysis of elicited willing excludes coercion of an act willed from within. -/
theorem a_payment_willed_from_within_can_be_obligatory_without_being_coerced
    {A : Type}
    (elicited fromInclination coerced obligatory : A → Prop)
    (payment : A)
    (sourceOfAct : ∀ a, elicited a → fromInclination a)
    (opposition : ∀ a, coerced a → ¬ fromInclination a)
    (consent : elicited payment)
    (debt : obligatory payment) :
    obligatory payment ∧ ¬ coerced payment := ⟨debt, Aquinas.MoralVoluntary.elicited_willing_excludes_coercion elicited fromInclination coerced payment sourceOfAct opposition consent⟩

/-- II-II.58.3, ad 3. Aquinas assigns making to art and the interpersonal use of the thing to justice. One object can be made by one act and later rendered through another. -/
theorem making_an_object_and_deciding_its_just_delivery_to_a_recipient_can_belong_to_distinct_acts
    {A G P : Type}
    (makes : A → G → Prop)
    (delivers : A → G → P → Prop)
    (production transfer : A)
    (object : G)
    (recipient : P)
    (manufacture : makes production object)
    (allocation : delivers transfer object recipient)
    (noDelivery : ¬ delivers production object recipient) :
    makes production object ∧ delivers transfer object recipient ∧ production ≠ transfer := ⟨manufacture, allocation, fun h => noDelivery (h ▸ allocation)⟩

/-- II-II.58.4, arg. 1. The objection transfers the seat of truth in cognition to justice through a shared use of the term truth. -/
theorem taking_truth_univocally_as_an_intellectual_act_would_place_every_instance_so_named_in_intellect
    {H P : Type}
    (calledTruth : H → Prop)
    (seat : H → P)
    (justice : H)
    (intellect will : P)
    (nameGiven : calledTruth justice)
    (univocity : ∀ h, calledTruth h → seat h = intellect)
    (faculties : intellect ≠ will) :
    seat justice ≠ will := fun h => faculties ((univocity justice nameGiven).symm.trans h)

/-- II-II.58.4, arg. 2. The objection treats the power that makes the comparison with another as necessarily the power in which the virtue inheres. -/
theorem assigning_a_virtue_to_the_power_comparing_two_terms_would_place_justice_in_reason
    {H P : Type}
    (comparingPower seat : H → P)
    (justice : H)
    (reason : P)
    (comparison : comparingPower justice = reason)
    (inference : ∀ h, seat h = comparingPower h) :
    seat justice = reason := (inference justice).trans comparison

/-- II-II.58.4, arg. 3. The objection combines Aristotle’s requirement of participation in reason with an exhaustive reading of irascible and concupiscible. -/
theorem restricting_participation_in_reason_to_two_sensitive_powers_would_exclude_the_will_as_a_seat_of_moral_virtue
    {P : Type}
    (participates seatsMoralVirtue : P → Prop)
    (will irascible concupiscible : P)
    (virtueCriterion : ∀ p, seatsMoralVirtue p → participates p)
    (narrowDivision : ∀ p, participates p → p = irascible ∨ p = concupiscible)
    (distinctPowers : will ≠ irascible ∧ will ≠ concupiscible) :
    ¬ seatsMoralVirtue will := fun h => (narrowDivision will (virtueCriterion will h)).elim distinctPowers.1 distinctPowers.2

/-- II-II.58.4, s. c.. The contrary cites Anselm’s definition of justice as rectitude of will kept for its own sake. It distinguishes that rectitude from compliance arising from some other motive. -/
theorem anselms_requirement_that_rectitude_be_kept_for_its_own_sake_excludes_a_merely_accidental_outward_conformity
    {A : Type}
    (outwardlyRight keptForItself anselmianJustice : A → Prop)
    (conformity : A)
    (motive : outwardlyRight conformity ∧ ¬ keptForItself conformity)
    (anselm : ∀ a, anselmianJustice a → keptForItself a) :
    outwardlyRight conformity ∧ ¬ anselmianJustice conformity := ⟨motive.1,fun h => motive.2 (anselm conformity h)⟩

/-- II-II.58.4, ad 1. Aquinas explains an extended use of truth for rectitude impressed by reason on the rational appetite. -/
theorem a_name_taken_from_rational_truth_can_extend_to_a_will_conformed_to_the_judgment
    {J A : Type}
    (trueJudgment : J → Prop)
    (conforms : A → J → Prop)
    (carriesNameOfTruth : A → Prop)
    (appraisal : J)
    (choice : A)
    (truth : trueJudgment appraisal)
    (conformity : conforms choice appraisal)
    (transferOfName : ∀ a j, trueJudgment j → conforms a j → carriesNameOfTruth a) :
    carriesNameOfTruth choice := transferOfName choice appraisal truth conformity

/-- II-II.58.4, ad 2. Aquinas assigns the comparison to reason and the choice consequent upon it to the will. The model preserves the comparison’s terms in the object chosen. -/
theorem a_will_following_a_rational_appraisal_can_choose_the_due_relation_apprehended_by_reason
    {P D : Type}
    (appraised chosen : P → D)
    (appropriate : D → Prop)
    (agent : P)
    (discernment : appropriate (appraised agent))
    (followsReason : chosen agent = appraised agent) :
    appropriate (chosen agent) := followsReason ▸ discernment

/-- II-II.58.4, ad 3. Aquinas reads the Aristotelian division as covering the whole appetitive part insofar as it can obey reason. -/
theorem the_scope_of_appetite_participating_in_reason_includes_the_will_as_a_rational_appetite
    {P : Type}
    (appetite obeysReason possibleSeat : P → Prop)
    (will : P)
    (rationalAppetite : appetite will)
    (capacity : ∀ p, appetite p → obeysReason p)
    (participation : ∀ p, obeysReason p → possibleSeat p) :
    possibleSeat will := participation will (capacity will rationalAppetite)

end Aquinas.RepaymentVoluntarinessAndRationalAppetiteDisputed
