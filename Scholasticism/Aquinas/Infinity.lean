import Scholasticism.Aquinas.Perfection

namespace Aquinas.Prima

/-- ST I.7.1. Infinity of subsistent existence. -/
theorem subsisting_act_is_unbounded
    (E : Type)
    (god : E)
    (receives : E → E → Prop)
    (limited : E → Prop)
    (limitation : ∀ x, limited x → ∃ r, receives r x)
    (subsists : ∀ r, ¬ receives r god)
    : ¬ limited god := by
  intro finite
  obtain ⟨r, receiver⟩ := limitation god finite
  exact subsists r receiver

/-- ST I.7.2. A created form unrestricted by matter. -/
theorem free_of_matter_still_finite_in_being
    (E : Type)
    (created freeOfMatter contracted restricted : E → Prop)
    (receives : E → E → Prop)
    (creation : ∀ x, created x → ∃ n, receives n x)
    (natureBounds : ∀ n x, receives n x → contracted x)
    (matterBounds : ∀ x, restricted x → ¬ freeOfMatter x)
    : ∀ x, created x → freeOfMatter x → contracted x ∧ ¬ restricted x := by
  intro x hx free
  obtain ⟨n, received⟩ := creation x hx
  exact ⟨natureBounds n x received, fun material => matterBounds x material free⟩

/-- ST I.7.3. Bounds of an actual magnitude. -/
theorem determination_of_actual_magnitude
    (E : Type)
    (physical mathematical definiteNature figured bounded : E → Prop)
    (naturalForm : ∀ x, physical x → definiteNature x)
    (accidents : ∀ x, definiteNature x → bounded x)
    (figure : ∀ x, mathematical x → figured x)
    (boundary : ∀ x, figured x → bounded x)
    : ∀ x, physical x ∨ mathematical x → bounded x := by
  intro x h
  cases h with
  | inl p => exact accidents x (naturalForm x p)
  | inr m => exact boundary x (figure x m)

/-- ST I.7.4. An actual multitude and indefinite addition. -/
theorem finite_measure_and_open_successor
    (E : Type)
    (realized : E → Prop)
    (speciesNumber : E → Nat)
    (countedBy : E → Nat → Prop)
    (divisionStage : Nat → Prop)
    (numeration : ∀ x, realized x → countedBy x (speciesNumber x))
    (next : ∀ n, divisionStage n → divisionStage (n + 1))
    : (∀ x, realized x → ∃ n, countedBy x n) ∧ (∀ n, divisionStage n → ∃ m, n < m ∧ divisionStage m) := ⟨fun x h => ⟨speciesNumber x, numeration x h⟩, fun n h => ⟨n + 1, Nat.lt_succ_self n, next n h⟩⟩

/-- ST I.8.1. Presence through conservation in being. -/
theorem immediate_conservation_entails_presence
    (E T : Type)
    (god : E)
    (being : E → T → Prop)
    (sustains presentTo : E → E → T → Prop)
    (conservation : ∀ x t, being x t → sustains god x t)
    (contact : ∀ a x t, sustains a x t → presentTo a x t)
    : ∀ x t, being x t → sustains god x t ∧ presentTo god x t := fun x t h => ⟨conservation x t h, contact god x t (conservation x t h)⟩

/-- ST I.8.2. Presence in every place. -/
theorem gives_being_to_all_in_a_place
    (E G : Type)
    (place : G → Prop)
    (occupies : E → G → Prop)
    (sustains : E → Prop)
    (givesPlaceBeing : G → Prop)
    (realityOfPlace : ∀ p, place p → givesPlaceBeing p)
    (occupancy : ∀ p, place p → ∃ x, occupies x p)
    (beingOfOccupants : ∀ x p, occupies x p → sustains x)
    : ∀ p, place p → givesPlaceBeing p ∧ (∃ x, occupies x p ∧ sustains x) ∧ (∀ y, occupies y p → sustains y) := by
  intro p hp
  obtain ⟨x, hx⟩ := occupancy p hp
  exact ⟨realityOfPlace p hp, ⟨x, hx, beingOfOccupants x p hx⟩, fun y hy => beingOfOccupants y p hy⟩

/-- ST I.8.3. Power, presence and essence. -/
theorem three_relations_of_universal_presence
    (E : Type)
    (creature subjectToPower known sustained : E → Prop)
    (sight efficacy : E → Prop)
    (governance : ∀ x, creature x → subjectToPower x)
    (oversight : ∀ x, subjectToPower x → sight x)
    (knowledge : ∀ x, sight x → known x)
    (creation : ∀ x, creature x → efficacy x)
    (being : ∀ x, efficacy x → sustained x)
    : ∀ x, creature x → subjectToPower x ∧ known x ∧ sustained x := fun x h => ⟨governance x h, knowledge x (oversight x (governance x h)), being x (creation x h)⟩

/-- ST I.8.4. Primary presence wherever a place exists. -/
theorem every_possible_place_and_no_parts
    (E G : Type)
    (god : E)
    (possiblePlace : G → Prop)
    (hasPartIn wholeIn : E → G → Prop)
    (divided : E → Prop)
    (givesExistence : E → G → Prop)
    (source : ∀ p, possiblePlace p → givesExistence god p)
    (presence : ∀ a p, givesExistence a p → hasPartIn a p ∨ wholeIn a p)
    (dispersion : ∀ a p, hasPartIn a p → divided a)
    (simple : ¬ divided god)
    : ∀ p, possiblePlace p → wholeIn god p := by
  intro p h
  cases presence god p (source p h) with
  | inl part => exact (simple (dispersion god p part)).elim
  | inr whole => exact whole

end Aquinas.Prima
