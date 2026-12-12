import Scholasticism.Aquinas.MoralHabitSubjects
import Scholasticism.Aquinas.HumanSoul

namespace Aquinas.ThePupilWhoHasYetToLearnGrammar

/-- If possession of grammar were wholly determined by the intrinsic
disposition of a single common intellect, two persons with that intellect
could not differ with regard to possession of this science. -/
theorem knowing_grammar_and_needing_to_learn_it_cannot_be_distinguished_by_one_common_subject_alone
    {P I : Type} (subject : P → I) (grammar : P → Prop) (teacher pupil : P)
    (learned : grammar teacher) (beginner : ¬ grammar pupil)
    (one : subject teacher = subject pupil) :
    ¬ ∃ bears : I → Prop, ∀ person, grammar person ↔ bears (subject person) := by
  rintro ⟨bears, determined⟩
  have inTeacher := (determined teacher).mp learned
  exact beginner ((determined pupil).mpr (one ▸ inTeacher))

/-- The rival theory can preserve a difference in what is imaged by the
individuals while keeping the material intellect common. That consistency
alone leaves the proper subject of intellectual knowledge unsettled. -/
theorem the_same_receptive_subject_can_be_paired_with_distinct_images_in_different_thinkers :
    ∃ subject : Bool → Unit, ∃ image : Bool → Bool,
      subject true = subject false ∧ image true ≠ image false ∧
        (subject true, image true) ≠ (subject false, image false) := by
  exact ⟨fun _ => (), fun p => p, rfl, Bool.noConfusion, fun e => Bool.noConfusion (congrArg Prod.snd e)⟩

/-- I.76.2 requires the subject to ground this individual's act of considering.
With that premise, difference of acts has a consequence that difference of
images taken merely as objects does not by itself establish. -/
theorem personal_acts_grounded_in_their_proper_principles_exclude_a_numerically_identical_principle
    {P I A : Type} (teacher pupil : P) (intellect : P → I) (act : P → A) (operation : I → A)
    (difference : act teacher ≠ act pupil) (ground : ∀ p, act p = operation (intellect p)) :
    teacher ≠ pupil ∧ intellect teacher ≠ intellect pupil := by
  have separate := Prima.distinct_acts_of_thinking_exclude_one_intellect_for_all P I A teacher pupil
    intellect act operation difference ground
  exact ⟨fun e => difference (congrArg act e), separate⟩

/-- Aristotle distinguishes powers rational in themselves from powers able
to listen to reason. Assignment of intellectual understanding to the former
excludes identifying its proper seat with the latter alone. -/
theorem a_virtue_of_what_is_rational_in_itself_cannot_have_only_a_participatively_rational_subject
    {H P : Type} (seat : H → P) (intellectual : H → Prop) (inItself : P → Prop) (h : H) (sense : P)
    (knowledge : intellectual h) (classification : ∀ x, intellectual x → inItself (seat x))
    (onlyByParticipation : ¬ inItself sense) : seat h ≠ sense := by
  exact fun e => onlyByParticipation (e ▸ classification h knowledge)

/-- A beginner is in potency to acquire a science. A knower at rest has
already acquired it and can exercise it independently. A present act of
consideration is a further condition again. None of these descriptions
requires an alteration of the bodily constitution in the example. -/
theorem knowledge_at_rest_has_an_actual_perfection_and_still_has_potential_for_its_exercise :
    let learned := fun stage : Nat => 1 ≤ stage
    let active := fun stage : Nat => stage = 2
    ¬ learned 0 ∧ learned 1 ∧ ¬ active 1 ∧ learned 2 ∧ active 2 ∧
      ¬ (∀ s, learned s → active s) := by
  exact ⟨by decide, by decide, by decide, by decide, rfl, fun h => (by decide : 1 ≠ 2) (h 1 (by decide))⟩

/-- The sensitive power supplying a phantasm can be necessary for the
act under discussion. The principle exercising the act supplies its
habitual perfection with its principal subject. -/
theorem the_source_of_a_required_image_can_differ_from_the_principal_bearer_of_the_habit_of_science
    {P H A : Type} (faculty : A → P) (subject : H → P) (enables : H → A → Prop)
    (supplies : P → A → Prop) (intellect imagination : P) (knowledge : H) (thinking : A)
    (proper : faculty thinking = intellect) (skill : enables knowledge thinking)
    (perfection : ∀ h a, enables h a → subject h = faculty a)
    (image : supplies imagination thinking) (distinct : intellect ≠ imagination) :
    subject knowledge = intellect ∧ supplies imagination thinking ∧ subject knowledge ≠ imagination := by
  have seat := MoralHabitSubjects.scientific_habit_in_the_intellect
    faculty subject enables intellect knowledge thinking proper skill perfection
  exact ⟨seat, image, fun e => distinct (seat.symm.trans e)⟩

/-- On Aquinas's reading, the historical physiological comparison bears on
aptitude. Even if bodily conditions dispose two pupils equally for learning,
one may have received instruction in a science which the other still lacks. -/
theorem equal_bodily_aptitude_can_accompany_unequal_acquired_knowledge :
    ∃ apt knows : Bool → Prop, (∀ p, apt p) ∧ knows true ∧ ¬ knows false ∧
      ¬ (∀ a b, (apt a ↔ apt b) → (knows a ↔ knows b)) := by
  exact ⟨fun _ => True, fun p => p = true, fun _ => True.intro, rfl, Bool.noConfusion,
    fun h => Bool.noConfusion ((h true false Iff.rfl).mp rfl)⟩

/-- Possibility of receiving a new intelligible object is a different respect
from being able to receive a sensible form as matter. Knowing one science
while remaining teachable in another realizes the distinction. -/
theorem receiving_a_new_intelligible_does_not_logically_require_receiving_a_sensible_form_as_matter :
    ∃ presentlyKnown canLearn : Bool → Prop, ∃ materiallyReceptive : Prop,
      presentlyKnown true ∧ ¬ presentlyKnown false ∧ canLearn false ∧ ¬ materiallyReceptive ∧
        ¬ ((∃ o, canLearn o ∧ ¬ presentlyKnown o) → materiallyReceptive) := by
  refine ⟨fun o => o = true, fun _ => True, False, rfl, Bool.noConfusion, True.intro, id, ?_⟩
  exact fun h => h ⟨false, True.intro, Bool.noConfusion⟩

end Aquinas.ThePupilWhoHasYetToLearnGrammar
