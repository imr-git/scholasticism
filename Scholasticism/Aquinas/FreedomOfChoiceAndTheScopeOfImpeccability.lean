import Scholasticism.Aquinas.WillingPermissionAndGoodsAttendantOnLoss

namespace Aquinas.Prima

/-- ST I. 19.10, arg. 1 The elder son and the envy of the disciples. -/
theorem jeromes_contrast_with_created_agents_yields_a_denial_of_divine_freedom_only_if_freedom_universally_requires_fallibility
    (Kind : Type)
    (god : Kind)
    (free canSin : Kind → Prop)
    (impeccability : ¬ canSin god)
    (transfer : ∀ x, free x → canSin x)
    : ¬ free god := fun h => impeccability (transfer _ h)

/-- ST I. 19.10, arg. 1 A distinct claim in the patristic witness. -/
theorem the_seen_envy_of_the_disciples_furnishes_an_instance_of_creaturely_fallibility_without_deciding_every_sense_of_freedom
    (Kind : Type)
    (disciple : Kind)
    (holy susceptible actuallyEnvies : Kind → Prop)
    (episode : holy disciple ∧ actuallyEnvies disciple)
    (fromAct : ∀ x, actuallyEnvies x → susceptible x)
    : ∃ x, holy x ∧ susceptible x := ⟨disciple,episode.1,fromAct _ episode.2⟩

/-- ST I. 19.10, arg. 2 A definition from creaturely moral choice. -/
theorem the_definition_by_choice_of_good_and_evil_would_exclude_a_will_that_never_wills_culpa
    (Kind : Type)
    (god : Kind)
    (rationalChoice canChooseGood canChooseFault : Kind → Prop)
    (definitionRule : ∀ x, rationalChoice x → canChooseGood x ∧ canChooseFault x)
    (good : ¬ canChooseFault god)
    : ¬ rationalChoice god := fun h => good ((definitionRule _ h).2)

/-- ST I. 19.10, s. c. Paul and Ambrose on the distribution of gifts. -/
theorem ambroses_reading_of_the_distribution_of_gifts_attributes_a_decision_to_the_spirit
    (Person Kind : Type)
    (spirit : Person)
    (healing mightyWorks : Kind)
    (distributes : Person → Kind → Prop)
    (exercisesJudgment : Person → Prop)
    (paul : distributes spirit healing ∧ distributes spirit mightyWorks)
    (distinct : healing ≠ mightyWorks)
    (ambrose : ∀ p x y, distributes p x → distributes p y → x ≠ y → exercisesJudgment p)
    : exercisesJudgment spirit := ambrose _ _ _ paul.1 paul.2 distinct

/-- ST I. 19.10, co. Free judgment about an effect. -/
theorem the_divine_goodness_is_necessary_as_an_end_while_an_act_concerning_a_created_good_can_be_free
    (Kind : Type)
    (god work : Kind)
    (willed necessary freeChoice : Kind → Prop)
    (endRule : necessary god)
    (other : ∀ x, x ≠ god → willed x → ¬ necessary x)
    (criterion : ∀ x, willed x → ¬ necessary x → freeChoice x)
    (actual : willed work ∧ work ≠ god)
    : necessary god ∧ freeChoice work := by
  have h := freedom_with_respect_to_created_goods Kind god willed necessary freeChoice endRule other criterion
  exact ⟨h.1,h.2 _ actual.2 actual.1⟩

/-- ST I. 19.10, ad 1 How far Jerome’s exclusion extends. -/
theorem lombards_restriction_of_jerome_to_the_creaturely_two_way_sense_is_compatible_with_divine_choice_among_goods
    (Kind : Type)
    (god : Kind)
    (creaturelyChoice canSin freelyWillsGood : Kind → Prop)
    (creaturely : ∀ x, creaturelyChoice x → canSin x)
    (impeccable : ¬ canSin god)
    (freeGood : freelyWillsGood god)
    : ¬ creaturelyChoice god ∧ (∃ x, freelyWillsGood x ∧ ¬ canSin x) := Lombard.the_creaturely_two_way_sense_of_free_choice_cannot_be_attributed_to_an_impeccable_god god creaturelyChoice canSin freelyWillsGood creaturely impeccable freeGood

/-- ST I. 19.10, ad 2 Sitting or refraining. -/
theorem the_alternatives_of_sitting_and_refraining_do_not_require_divergence_in_culpability
    (Kind : Type)
    (sit refrain : Kind)
    (available culpable : Kind → Prop)
    (possibilities : available sit ∧ available refrain)
    (opposed : sit ≠ refrain)
    (blameless : ¬ culpable sit ∧ ¬ culpable refrain)
    : ¬ (∀ x y, available x → available y → x ≠ y → culpable x ∨ culpable y) := fun h => (h _ _ possibilities.1 possibilities.2 opposed).elim blameless.1 blameless.2

end Aquinas.Prima
