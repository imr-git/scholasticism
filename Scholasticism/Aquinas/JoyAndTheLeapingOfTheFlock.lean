import Scholasticism.Aquinas.MoralDelight
import Scholasticism.Aquinas.TheFoodDesiredAndTheReasonForDesiringIt

namespace Aquinas.JoyAndTheLeapingOfTheFlock

/-- I-II.31.3 s.c., co. Joy is a species of delight. The animal in the
contrary authority supplies the strictness of the inclusion, given the
article's restriction of the technical term to rational appreciation. -/
theorem animal_pleasure_makes_the_inclusion_of_joy_among_pleasures_strict
    {P : Type} (pleasure approves joy : P → Prop) (animal : P)
    (delighted : pleasure animal) (nonrational : ¬ approves animal)
    (criterion : ∀ p, joy p → approves p) (species : ∀ p, joy p → pleasure p) :
    (∀ p, joy p → pleasure p) ∧ ¬ (∀ p, pleasure p → joy p) ∧ ¬ joy animal :=
  ⟨species, Aquinas.MoralDelight.pleasure_is_wider_than_joy pleasure approves joy animal
    delighted nonrational criterion, fun h => nonrational (criterion animal h)⟩

/-- I-II.31.3 arg. 1, co., ad 1. The same rational individual can take
sensible pleasure in one attained good and rationally disapprove of
taking it. Another acquired good can meet with rational approval. -/
theorem sharing_the_description_of_an_attained_good_does_not_erase_the_difference_of_appraisal
    {G : Type} (first second : G) (has enjoys approves rejoices : G → Prop)
    (body : has first ∧ enjoys first) (disapproves : ¬ approves first)
    (other : has second ∧ enjoys second ∧ approves second)
    (joyOf : ∀ g, rejoices g ↔ enjoys g ∧ approves g) :
    (has first ∧ enjoys first ∧ ¬ rejoices first) ∧ rejoices second ∧ first ≠ second := by
  exact ⟨⟨body.1, body.2, fun j => disapproves ((joyOf first).mp j).2⟩,
    (joyOf second).mpr other.2, fun eq => disapproves (eq.symm ▸ other.2.2)⟩

/-- I-II.31.3 arg. 2, ad 2. A determinate movement has one terminus.
Different modes of desire can have different corresponding modes of
repose without making a single movement terminate in two ends. -/
theorem uniqueness_of_the_terminus_of_each_movement_does_not_identify_the_rest_of_distinct_movements :
    ∃ endOf : Bool → Bool, (∀ m, ∃ e, endOf m = e ∧ ∀ q, endOf m = q → q = e) ∧ endOf false ≠ endOf true := by
  exact ⟨id, fun m => ⟨m, rfl, fun _ h => h.symm⟩, by decide⟩

/-- I-II.31.3 arg. 3, ad 3, Cajetan and Augustine. A sign also seen in
an animal underdetermines the rational affection that can express itself
through it. Names drawn from different effects can belong to the same act. -/
theorem shared_outward_exultation_does_not_identify_rational_joy_in_every_bearer :
    ∃ (leaps expansive glad : Bool → Prop), (leaps true ∧ expansive true ∧ glad true) ∧
      (leaps false ∧ ¬ glad false) ∧ ¬ (∀ p, leaps p → glad p) := by
  exact ⟨fun _ => True, fun p => p = true, fun p => p = true, ⟨trivial,rfl,rfl⟩,
    ⟨trivial, by decide⟩, fun all => Bool.noConfusion (all false trivial)⟩

/-- I-II.31.3 ad 1 explicitly takes up I-II.30.3 ad 2. Hold the
obtained good fixed while one repose includes reason's appraisal and
the other does not. A classifier using only the material good fails
on those two acts. -/
theorem the_material_good_alone_cannot_identify_which_of_two_delights_includes_rational_appraisal
    {A G : Type} (sensory rational : A) (object : A → G) (appraised : A → Prop)
    (same : object sensory = object rational) (merelySensory : ¬ appraised sensory)
    (withReason : appraised rational) :
    sensory ≠ rational ∧ ¬ ∃ rule : G → Prop, ∀ a, appraised a ↔ rule (object a) :=
  Aquinas.TheFoodDesiredAndTheReasonForDesiringIt.the_object_alone_does_not_determine_whether_an_appraisal_was_deliberative
    sensory rational object appraised same merelySensory withReason

end Aquinas.JoyAndTheLeapingOfTheFlock
