import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.HumanKnowledge

namespace Aquinas.TheGeometerWhoAlsoKnowsArithmetic

/-- Three respects in which one body can be ordered. The variables stand
for judgments of proportion within Aquinas's examples, not clinical measures. -/
structure BodilyDispositions where
  humours : Bool
  tissues : Bool
  members : Bool

theorem a_change_in_the_proportion_of_members_need_not_change_the_other_two_comparisons :
    ∃ a b : BodilyDispositions, a.humours = true ∧ a.humours = b.humours ∧
      a.tissues = b.tissues ∧ a.members ≠ b.members :=
  ⟨⟨true,true,false⟩,⟨true,true,true⟩,rfl,rfl,rfl,by decide⟩

/-- Representative acts of two sciences in one mind. Acts here identify
the scientific respects in which a number or a figure is considered. -/
inductive Work where | considerNumber | considerFigure
  deriving DecidableEq

theorem one_intellect_can_be_the_bearer_of_two_specifically_distinct_sciences
    {P : Type} (intellect : P) :
    ∃ h k : Work, (fun _ : Work => intellect) h = (fun _ => intellect) k ∧ h ≠ k := by
  have pair := MoralHabitDistinctions.many_habits_in_one_power (fun _ : Work => intellect)
    id .considerNumber .considerFigure intellect rfl rfl (by decide)
  exact ⟨.considerNumber,.considerFigure,pair⟩

/-- Difference of genera entails difference of species; two different species
of a single genus witness failure of the converse. -/
theorem the_partition_by_species_can_be_finer_than_the_partition_by_genus
    {S G : Type} (genus : S → G) (a b : S) (siblings : a ≠ b) (common : genus a = genus b) :
    (∀ x y, genus x ≠ genus y → x ≠ y) ∧ ¬ (∀ x y, x ≠ y → genus x ≠ genus y) :=
  ⟨fun _ _ h eq => h (congrArg genus eq),fun reverse => reverse a b siblings common⟩

/-- A faculty considered as one recipient can be determined differently by
different objects. Simplicity of the receiving faculty does not make its
response constant when the object varies. -/
theorem varying_the_object_can_diversify_operation_with_the_receiver_held_fixed
    {P : Type} (receiver : P) :
    ∃ respond : P → Work → Work, respond receiver .considerNumber ≠ respond receiver .considerFigure :=
  ⟨fun _ w => w, (by decide : Work.considerNumber ≠ Work.considerFigure)⟩

/-- Keeping both habits present is compatible with the limit on independent
attention. That limit applies to two disparate formal species in one act. -/
theorem simultaneous_possession_leaves_the_limit_on_independent_attention_intact
    {E T : Type} (a b : E) (t : T) (knows : E → Prop) (attends : E → T → Prop)
    (atTime : T → E) (formal : E → E) (knowsBoth : knows a ∧ knows b)
    (different : formal a ≠ formal b) (one : ∀ x time, attends x time → formal x = atTime time) :
    (knows a ∧ knows b) ∧ ¬ (attends a t ∧ attends b t) :=
  ⟨knowsBoth, Prima.distinct_simultaneous_intelligibles_require_a_common_form E T a b t attends atTime formal different one⟩

/-- Containment in Aquinas's figure analogy: three vertices may be selected
in a four-vertex figure without exhausting that figure's vertices. -/
theorem the_vertices_of_an_inscribed_triangle_need_not_exhaust_the_outer_figure :
    let inTriangle := fun v : Nat => v < 3
    let inQuadrilateral := fun v : Nat => v < 4
    (∀ v, inTriangle v → inQuadrilateral v) ∧ (∃ v, inQuadrilateral v ∧ ¬ inTriangle v) := by
  dsimp
  exact ⟨by intros; omega,⟨3,by decide,by decide⟩⟩

end Aquinas.TheGeometerWhoAlsoKnowsArithmetic
