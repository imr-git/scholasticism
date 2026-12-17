import Scholasticism.Aquinas.MoralDelight
import Scholasticism.Aquinas.PassionAndItsSubject

namespace Aquinas.PerceivingTheGoodAlreadyPossessed

/-- I-II.31.1 s.c., co. A living perceiver and an insensible thing can
both reach a suitable state. Sensible awareness explains why the inference
from attainment to the passion works only in one of the two examples. -/
theorem reaching_a_fitting_state_does_not_by_itself_supply_the_perception_needed_for_pleasure
    {S : Type} (animal stone : S) (attains senses motion passion enjoys : S → Prop)
    (settled : attains animal ∧ attains stone) (aware : senses animal) (inert : ¬ senses stone)
    (affect : ∀ x, attains x ∧ senses x → motion x) (kind : ∀ x, motion x → passion x)
    (needsSense : ∀ x, enjoys x → senses x) :
    passion animal ∧ attains stone ∧ ¬ enjoys stone ∧ animal ≠ stone := by
  have p := Aquinas.MoralDelight.sensible_perception_of_attainment
    (fun x => attains x ∧ senses x) motion passion animal ⟨settled.1, aware⟩ affect kind
  exact ⟨p, settled.2, fun h => inert (needsSense stone h), fun eq => inert (eq ▸ aware)⟩

/-- I-II.31.1 arg. 1, ad 1. An unobstructed connatural operation may
cause delight, which can in turn perfect that operation. The two directed
relations can hold together without identity or a circle of efficient causes. -/
theorem an_operation_can_cause_delight_and_be_perfected_by_it_without_identity_or_reversed_causation
    {A : Type} (activity pleasure : A) (causes completes : A → A → Prop)
    (cause : causes activity pleasure) (perfects : completes pleasure activity)
    (asymmetric : ∀ a b, causes a b → ¬ causes b a) :
    activity ≠ pleasure ∧ completes pleasure activity ∧ ¬ causes pleasure activity := by
  have reverse := asymmetric activity pleasure cause
  exact ⟨fun eq => asymmetric pleasure pleasure (eq ▸ cause) (eq ▸ cause), perfects, reverse⟩

/-- I-II.31.1 arg. 2, co., ad 2. The executive pursuit ceases when its
goal is attained. Desire can give place to delight as the now possessed
good still affects appetite. Absence and presence index the transition. -/
theorem the_cessation_of_pursuit_does_not_entail_the_cessation_of_appetitive_response
    {T : Type} (before after : T) (possessed pursuing longing enjoys affected : T → Prop)
    (earlier : longing before) (lacks : ∀ t, longing t → ¬ possessed t)
    (achieved : possessed after) (stops : ∀ t, possessed t → ¬ pursuing t)
    (repose : enjoys after) (receives : ∀ t, enjoys t → affected t) :
    before ≠ after ∧ ¬ pursuing after ∧ ¬ longing after ∧ affected after ∧
      ¬ (∀ t, ¬ pursuing t → ¬ affected t) := by
  have rest := stops after achieved
  have response := receives after repose
  exact ⟨fun eq => lacks before earlier (eq.symm ▸ achieved), rest, fun h => lacks after h achieved,
    response, fun all => all after rest response⟩

/-- I-II.31.1 arg. 3, ad 3. A subject may be affected in receiving a
good, as well as in being deprived of a good. Test the extension of the
narrower name for destructive passions against the affirmative example. -/
theorem perfection_in_receiving_a_good_excludes_only_the_destructive_sense_of_passion
    {A : Type} (delight sickness : A) (affected gains destroys : A → Prop)
    (joy : affected delight ∧ gains delight) (ill : affected sickness ∧ destroys sickness)
    (sameRespect : ∀ a, gains a → ¬ destroys a) :
    (∃ a, affected a ∧ ¬ destroys a) ∧ (∃ a, affected a ∧ destroys a) ∧
      delight ≠ sickness ∧ ¬ (∀ a, affected a → destroys a) := by
  have safe := sameRespect delight joy.2
  exact ⟨⟨delight, joy.1, safe⟩, ⟨sickness, ill⟩, fun eq => safe (eq.symm ▸ ill.2),
    fun all => safe (all delight joy.1)⟩

/-- I-II.31.1 co., read with Cajetan, Leonine VI p. 216. Knowledge of
the good and knowledge that one possesses it are distinguished. A gift
already received without the recipient knowing of its arrival witnesses
why knowing the object does not alone yield delight in the possession. -/
theorem knowing_a_good_and_possessing_it_do_not_imply_knowing_of_its_possession :
    ∃ (known held aware enjoys : Bool → Prop),
      (∀ t, aware t → held t) ∧ (∀ t, enjoys t ↔ known t ∧ aware t) ∧
      (known false ∧ held false ∧ ¬ enjoys false) ∧ (held true ∧ enjoys true) := by
  refine ⟨fun _ => True, fun _ => True, fun t => t = true, fun t => t = true,
    fun _ _ => trivial, fun _ => ⟨fun h => ⟨trivial,h⟩, fun h => h.2⟩, ?_, ?_⟩
  · exact ⟨trivial, trivial, by decide⟩
  · exact ⟨trivial, rfl⟩

/-- I-II.31.1 ad 3. Reuse the light, recovery and illness comparison from
I-II.22.1. Displacement of a former state is insufficient to establish loss
of a fitting state. Recovery furnishes a witness even when the more general
example of illumination without displacement is set aside. -/
theorem a_recovery_that_displaces_a_condition_rebuts_the_identification_of_all_change_with_deterioration
    {C : Type} (light recovery illness : C) (receives displaces loses gains : C → Prop)
    (lightReceived : receives light) (noLoss : ¬ displaces light)
    (healing : receives recovery ∧ displaces recovery ∧ gains recovery) (retained : ¬ loses recovery)
    (sick : receives illness ∧ displaces illness ∧ loses illness)
    (loss : ∀ e, loses e → displaces e) :
    (∃ e, displaces e ∧ gains e ∧ ¬ loses e) ∧ ¬ (∀ e, displaces e → loses e) := by
  have prior := Aquinas.PassionAndItsSubject.light_recovery_and_illness_separate_three_senses_of_being_affected
    light recovery illness receives displaces loses gains lightReceived noLoss healing retained sick loss
  obtain ⟨e, _, changed, restored, safe⟩ := prior.2.1
  exact ⟨⟨e, changed, restored, safe⟩, fun all => safe (all e changed)⟩

end Aquinas.PerceivingTheGoodAlreadyPossessed
