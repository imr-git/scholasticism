import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.RevelationAndScience
import Scholasticism.Aquinas.TheRationalPrincipleAndTheSpeciesOfTheAct

namespace Aquinas.TheEclipseTheFallingStoneAndThePaymentOfADebt

/-- Opposed bodily states remain within the one medical inquiry. Knowing
one through its opposite never requires identifying the underlying states. -/
inductive Condition where | health | disease
  deriving DecidableEq

def opposite : Condition → Condition
  | .health => .disease
  | .disease => .health

theorem a_medical_inquiry_closed_under_the_opposed_condition_covers_both
    (examines : Condition → Prop) (start : Condition) (first : examines start)
    (contrast : ∀ c, examines c → examines (opposite c)) :
    examines .health ∧ examines .disease ∧ Condition.health ≠ .disease := by
  cases start with
  | health => exact ⟨first,contrast _ first,by decide⟩
  | disease => exact ⟨contrast _ first,first,by decide⟩

inductive View where | alongAxis | acrossAxis

def profile (a c : Nat) : View → Nat × Nat
  | .alongAxis => (a,a)
  | .acrossAxis => (a,c)

def circular (axes : Nat × Nat) : Prop := axes.1 = axes.2

/-- In a model of revolution the equatorial axes agree by construction.
The second principal profile supplies the missing polar equality. -/
theorem an_axial_circle_leaves_open_what_a_second_profile_can_determine
    (a c : Nat) :
    ((∀ v, circular (profile a c v)) ↔ a = c) ∧
      (∃ b d : Nat, 0 < d ∧ circular (profile b d .alongAxis) ∧ ¬ circular (profile b d .acrossAxis)) := by
  constructor
  · constructor
    · intro h; exact h .acrossAxis
    · intro h v; cases v with
      | alongAxis => rfl
      | acrossAxis => exact h
  · exact ⟨2,1,by decide,rfl,(by decide : (2 : Nat) ≠ 1)⟩

/-- Given the natural philosopher's equal settlement in all equivalent
directions, transitivity gives one distance from the centre to the boundary. -/
theorem equal_settling_under_changes_of_direction_gives_one_boundary_radius
    {D R : Type} (direction : D) (radius : D → R) (moves : D → D → Prop)
    (equivalent : ∀ d, moves direction d) (settled : ∀ x y, moves x y → radius x = radius y) :
    ∃ r, ∀ d, radius d = r :=
  ⟨radius direction, fun d => (settled direction d (equivalent d)).symm⟩

/-- Bare inward travel, without the further premise about the settled
arrangement, admits unequal final distances from the common centre. -/
theorem inward_motion_alone_does_not_determine_a_spherical_boundary :
    ∃ startLeft startRight finishLeft finishRight : Nat,
      finishLeft < startLeft ∧ finishRight < startRight ∧ startLeft = startRight ∧ finishLeft ≠ finishRight :=
  ⟨3,3,1,2,by decide,by decide,rfl,by decide⟩

/-- From the two actual routes to one conclusion, the middle cannot be
recovered from the conclusion alone. Using a relation allows a science to
demonstrate other propositions as well. -/
theorem the_conclusion_shared_by_two_demonstrations_does_not_determine_the_middle
    {D M C : Type} (sky earth : D) (shadow fall : M) (round : C)
    (middle : D → M) (proves : D → C → Prop)
    (eclipse : proves sky round) (motion : proves earth round)
    (mathematics : middle sky = shadow) (physics : middle earth = fall) (distinct : shadow ≠ fall) :
    sky ≠ earth ∧ ¬ (∃ recover : C → M, ∀ d c, proves d c → recover c = middle d) := by
  have routes := RevelationAndScience.agreement_about_the_earth_leaves_two_kinds_of_demonstration
    sky earth shadow fall round middle proves eclipse motion mathematics physics distinct
  refine ⟨routes.2, ?_⟩
  rintro ⟨recover, rule⟩
  exact distinct (mathematics.symm.trans (((rule _ _ eclipse).symm.trans (rule _ _ motion)).trans physics))

/-- A habit's formal object captures the act's specifying aspect. Material
identity can coexist with different habit species when this aspect changes. -/
theorem identity_of_the_material_object_is_compatible_with_different_habit_species
    {H S F O : Type} (species : H → S) (mark : S → F) (aspect : H → F) (matter : H → O)
    (a b : H) (character : ∀ h, aspect h = mark (species h))
    (same : matter a = matter b) (other : aspect a ≠ aspect b) :
    matter a = matter b ∧ species a ≠ species b :=
  ⟨same,MoralHabitDistinctions.formal_object_distinguishes_habits species mark aspect a b character other⟩

/-- External equality does not recover the specification of the person's
intention. The ends in the article are giving for God and discharging debt. -/
theorem the_external_payment_does_not_determine_the_end_of_the_interior_act
    {A O K : Type} (gift due : A) (matter endSought : A → O) (outward inward : O → K)
    (samePayment : matter gift = matter due) (ends : inward (endSought gift) ≠ inward (endSought due)) :
    ¬ (∃ infer : K → K, ∀ a, inward (endSought a) = infer (outward (matter a))) := by
  obtain ⟨_,insufficient⟩ := TheRationalPrincipleAndTheSpeciesOfTheAct.one_exterior_kind_can_serve_different_interior_choices_as_in_alms_and_vainglory
    gift due matter endSought outward inward samePayment ends
  rintro ⟨infer, rule⟩
  exact insufficient (fun a b h => (rule a).trans ((congrArg infer h).trans (rule b).symm))

/-- The three respects are specifying respects. Mere numerical diversity
of teachers is not a diversity of the active principle in this sense. -/
theorem a_difference_in_any_specifying_respect_excludes_identity_of_habit_species
    {S P N O : Type} (active : S → P) (nature : S → N) (formalObject : S → O) (a b : S)
    (difference : active a ≠ active b ∨ nature a ≠ nature b ∨ formalObject a ≠ formalObject b) :
    a ≠ b := by
  intro same
  subst b
  rcases difference with h | h | h <;> exact h rfl

end Aquinas.TheEclipseTheFallingStoneAndThePaymentOfADebt
