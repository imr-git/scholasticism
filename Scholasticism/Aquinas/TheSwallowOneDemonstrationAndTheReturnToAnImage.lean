import Scholasticism.Aquinas.MoralHabitCauses
import Scholasticism.Aquinas.IntellectualFaculty

namespace Aquinas.TheSwallowOneDemonstrationAndTheReturnToAnImage

/-- A single completed inference can secure one conclusion. The universal
premises, including the content of the minor, are held fixed across all
admissible cases. It is the dependence of assent on a demonstration, not
a particular number of repetitions, that is modeled here. -/
theorem one_demonstration_settles_a_conclusion_in_every_case_satisfying_its_premises
    {W X : Type} (major middle minor : W → X → Prop) (subject : X)
    (first : ∀ w x, middle w x → major w x) (second : ∀ w x, minor w x → middle w x)
    (granted : ∀ w, minor w subject) : ∀ w, major w subject :=
  fun w => first w subject (second w subject (granted w))

/-- Probable evidence can favor an opinion without rendering its contrary
impossible. Two possibilities agree on the occurrence of the sign and
disagree on the proposed conclusion. -/
theorem a_sign_compatible_with_opposite_outcomes_cannot_necessitate_assent :
    ∃ sign conclusion : Bool → Prop, sign true ∧ sign false ∧ conclusion true ∧ ¬ conclusion false ∧
      ¬ (∀ w, sign w → conclusion w) ∧ ¬ (∀ w, sign w → ¬ conclusion w) := by
  exact ⟨fun _ => True, fun w => w = true, True.intro, True.intro, rfl, Bool.noConfusion,
    fun h => Bool.noConfusion (h false True.intro), fun h => h true True.intro rfl⟩

/-- In a three-setting model one choice is compatible with either a usual
inclination (at least two settings) or its absence. Its intensity on that
single occasion does not determine the breadth of the disposition. -/
theorem one_choice_of_any_intensity_can_agree_while_the_usual_inclination_differs
    (intensity : Nat) : ∃ traceA traceB : Fin 3 → Nat,
      traceA 0 = intensity + 1 ∧ traceB 0 = intensity + 1 ∧
      (0 < traceA 1 ∧ 0 < traceA 2) ∧ (traceB 1 = 0 ∧ traceB 2 = 0) := by
  refine ⟨fun i => if i = 0 then intensity + 1 else 1, fun i => if i = 0 then intensity + 1 else 0, ?_⟩
  simp

/-- The scope condition in the earlier moral-virtue theorem is adequacy
over the customary range, not success in every exceptional circumstance.
One particular judgment can leave that habitual direction still open. -/
theorem an_unsettled_customary_range_blocks_acquisition_of_moral_virtue_by_that_one_choice
    {A : Type} (particular settledOrdinarily moralHabit : A → Prop) (act : A)
    (one : particular act) (unsettled : ∀ x, particular x → ¬ settledOrdinarily x)
    (habitual : ∀ x, moralHabit x → settledOrdinarily x) :
    particular act ∧ ¬ moralHabit act ∧ ¬ (∀ x, particular x → moralHabit x) := by
  have absent := MoralHabitCauses.one_act_does_not_form_moral_virtue particular settledOrdinarily moralHabit
    act one unsettled habitual
  exact ⟨one, absent, fun h => absent (h act one)⟩

/-- A swallow seen on one day is compatible with different accounts of
what follows. In the ethical application the lived duration, which the
premise about a good day omits, enters the description of happiness. -/
theorem one_good_day_cannot_identify_the_course_of_the_complete_life :
    ∃ lifeA lifeB : Nat → Prop, lifeA 0 ∧ lifeB 0 ∧ (∀ n, lifeA n) ∧ ¬ (∀ n, lifeB n) := by
  exact ⟨fun _ => True, fun n => n = 0, True.intro, rfl, fun _ => True.intro,
    fun h => Nat.noConfusion (h 1)⟩

/-- A model of overcoming resistance to a bodily change. The received
disposition can remain incomplete after a weak action and be completed
by a single sufficiently strong action in a different case. -/
theorem whether_one_application_removes_a_resistance_depends_on_its_relative_strength
    (resistance weak strong : Nat) (insufficient : weak < resistance) (sufficient : resistance ≤ strong) :
    0 < resistance - weak ∧ resistance - strong = 0 :=
  ⟨Nat.sub_pos_of_lt insufficient, Nat.sub_eq_zero_of_le sufficient⟩

/-- Firm assent in the possible intellect and the readiness of the human
sensory powers for recall are differently grounded. I.79.2 classifies
the acquisition of a truth as reception in its broad sense. -/
theorem acquiring_the_conclusion_in_one_reasoning_can_precede_its_firm_impression_in_memory
    {E F : Type} (pupil : E) (conclusion : F) (potential actual receives : E → F → Prop)
    (receptive : E → Prop) (retains : E → F → Prop) (before : potential pupil conclusion)
    (settled : actual pupil conclusion) (acquisition : ∀ p c, potential p c → actual p c → receives p c)
    (kind : ∀ p c, receives p c → receptive p) (notRehearsed : ¬ retains pupil conclusion) :
    receptive pupil ∧ actual pupil conclusion ∧ ¬ (∀ p c, actual p c → retains p c) := by
  have reception := Prima.learning_instantiates_reception_in_the_broad_sense
    E F pupil conclusion potential actual receives receptive before settled acquisition kind
  exact ⟨reception, settled, fun h => notRehearsed (h pupil conclusion settled)⟩

/-- In Aristotle's account of mnemonic exercise the image is deliberately
revisited as a likeness of something previously apprehended. Repetition of
the image as a present object alone lacks that retrospective condition. -/
theorem contemplation_of_an_image_as_past_and_as_present_can_have_different_memorial_effects
    {A : Type} (revisits asPast reinforces : A → Prop) (reminder bareImage : A)
    (repeated : revisits reminder ∧ revisits bareImage) (refersBack : asPast reminder)
    (bare : ¬ asPast bareImage) (mechanism : ∀ a, revisits a → (reinforces a ↔ asPast a)) :
    reinforces reminder ∧ ¬ reinforces bareImage ∧ ¬ (∀ a, revisits a → reinforces a) := by
  have r := (mechanism reminder repeated.1).mpr refersBack
  have b := fun (h : reinforces bareImage) => bare ((mechanism bareImage repeated.2).mp h)
  exact ⟨r, b, fun h => b (h bareImage repeated.2)⟩

/-- A final drop can complete a work that a first drop would not complete.
This is the analogy used in Aquinas's commentary on Lombard I.17. The
arithmetic only models preparation and the completion threshold. -/
theorem the_last_of_several_equal_steps_can_complete_a_change_the_first_would_leave_unfinished
    (needed : Nat) (several : 1 < needed) :
    ¬ needed ≤ 1 ∧ (needed - 1) < needed ∧ needed ≤ (needed - 1) + 1 := by
  omega

end Aquinas.TheSwallowOneDemonstrationAndTheReturnToAnImage

