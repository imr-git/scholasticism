import Scholasticism.Lombard.TwoWillsAndMeritArguments
import Scholasticism.Aquinas.TertiaRedemption
import Scholasticism.Aquinas.PriorLoveOpenedAccessAndTheGloryOfTheBody

namespace Aquinas.TheRefugeesReturnAndTheRemovalOfTheBarrier

/-- III.49.5 co., CT 49093, with Sentences III.18 c.5. A change of right under Numbers 35 and access to the kingdom have different premises. The one priest’s death is a figure. Personal remission for the participant is an additional premise of the application. -/
theorem the_right_of_return_in_numbers_figures_heavenly_access_while_the_two_barriers_require_distinct_grounds_of_removal {Person Stage : Type}
    (refugee : Person)
    (before after : Stage)
    (sheltered permitted : Person → Stage → Prop)
    (priestDied : Stage → Prop)
    (pilgrim : Person)
    (participates commonBar personalBar access : Person → Prop)
    (shelter : sheltered refugee before ∧ sheltered refugee after)
    (earlier : ¬ priestDied before)
    (later : priestDied after)
    (statute : ∀ p t, sheltered p t → (permitted p t ↔ priestDied t))
    (price : ¬ commonBar pilgrim)
    (participation : participates pilgrim)
    (remission : ∀ p, participates p → ¬ personalBar p)
    (gate : ∀ p, ¬ commonBar p → ¬ personalBar p → access p) :
    (sheltered refugee before ∧ ¬ permitted refugee before ∧ permitted refugee after) ∧ (¬ commonBar pilgrim ∧ ¬ personalBar pilgrim ∧ access pilgrim) ∧ ¬ (∀ p t, sheltered p t → permitted p t) := by
  have refuge := Lombard.the_high_priests_death_changes_the_refugees_right_of_return_under_the_law_of_the_city_of_refuge refugee before after sheltered permitted priestDied shelter earlier later statute
  have individual := remission pilgrim participation
  have opens := Tertia.removal_of_both_barriers_makes_the_gate_open_under_the_stated_definition Person pilgrim commonBar personalBar access price individual gate
  exact ⟨refuge.1,⟨price,individual,opens⟩,refuge.2.2⟩

/-- III.49.5 ad 4, CT 49097, in light of the Numbers figure at CT 49093 and Sentences III.18 c.5. A countermodel to permission entailing actual exercise concerns the figure only. The Summa supplies independent premises about the Passion and Ascension. -/
theorem permission_to_return_does_not_by_itself_assign_the_work_of_opening_and_introducing_to_the_same_event {Person Stage : Type}
    (refugee : Person)
    (before after : Stage)
    (sheltered permitted : Person → Stage → Prop)
    (priestDied : Stage → Prop) {Event : Type}
    (passion ascension : Event)
    (removes leads contributes : Event → Prop)
    (shelter : sheltered refugee before ∧ sheltered refugee after)
    (earlier : ¬ priestDied before)
    (later : priestDied after)
    (statute : ∀ p t, sheltered p t → (permitted p t ↔ priestDied t))
    (redemption : removes passion)
    (introduction : leads ascension)
    (firstRole : ∀ e, removes e → contributes e)
    (secondRole : ∀ e, leads e → contributes e)
    (events : passion ≠ ascension) :
    (permitted refugee after ∧ (∃ exercised : Person → Stage → Prop, (∀ p t, exercised p t → permitted p t) ∧ ¬ exercised refugee after)) ∧ ((contributes passion ∧ contributes ascension) ∧ ¬ (∀ e f, contributes e → contributes f → e = f)) := by
  have refuge := Lombard.the_high_priests_death_changes_the_refugees_right_of_return_under_the_law_of_the_city_of_refuge refugee before after sheltered permitted priestDied shelter earlier later statute
  have roles := PriorLoveOpenedAccessAndTheGloryOfTheBody.removing_the_obstacle_and_leading_into_possession_can_be_assigned_to_distinct_events passion ascension removes leads contributes redemption introduction firstRole secondRole events
  refine ⟨⟨refuge.1.2.2,?_⟩,roles⟩
  exact ⟨fun _ _ => False,fun _ _ h => h.elim,fun impossible => impossible⟩

end Aquinas.TheRefugeesReturnAndTheRemovalOfTheBarrier
