import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.Simplicity
import Scholasticism.Aquinas.Genesis

namespace Aquinas.WhenAPowerNeedsASettledDisposition

/-- The claim is existential. The necessary concurrent principles must admit
different proportions in at least one actual subject. The argument need not
ascribe such a composition to every being. -/
theorem the_need_for_a_disposition_in_some_subjects_does_not_require_that_need_in_every_being
    {B : Type} (receives alternative proportions needs : B → Prop) (animal simple : B)
    (caseOfLife : receives animal ∧ alternative animal ∧ proportions animal)
    (sufficient : ∀ b, receives b → alternative b → proportions b → needs b)
    (firstRequired : ∀ b, needs b → receives b) (simpleAct : ¬ receives simple) :
    (∃ b, needs b) ∧ ¬ (∀ b, needs b) := by
  exact ⟨⟨animal, sufficient animal caseOfLife.1 caseOfLife.2.1 caseOfLife.2.2⟩,
    fun h => simpleAct (firstRequired simple (h simple))⟩

/-- A divine operation identical with the substance does not require an
accidental qualification received in a potential subject. Apply I.3.6 to what
would be needed if the first cause acquired a disposition. -/
theorem a_first_cause_without_receptive_potency_cannot_require_an_acquired_habit
    {E G : Type} (c : Prima.Composition E G) (qualifies : E → Prop)
    (isAccident : ∀ h, qualifies h → c.accident h)
    (receives : ∀ a, c.accident a → c.potential) (pure : ¬ c.potential) :
    ¬ (∃ h, qualifies h) := by
  have noAccident := Prima.no_inhering_accident c receives pure
  intro candidate
  obtain ⟨h, q⟩ := candidate
  exact noAccident h (isAccident h q)

/-- The celestial illustration explicitly supposes matter and form. For the
formal and operative applications respectively, the premises are lack of
another substantial form and lack of another naturally possible motion. -/
theorem the_celestial_example_depends_separately_on_the_range_of_forms_and_the_range_of_motions
    {B F M : Type} (sky element : B) (matter : B → F) (canReceiveAnother : F → Prop)
    (forForm forMotion : B → Prop) (canMove : B → M → Prop)
    (noOtherForm : ¬ canReceiveAnother (matter sky)) (mutableElement : canReceiveAnother (matter element))
    (formCondition : ∀ b, forForm b → canReceiveAnother (matter b))
    (motionCondition : ∀ b, forMotion b → ∃ x y, canMove b x ∧ canMove b y ∧ x ≠ y)
    (oneMotion : ∀ x y, canMove sky x → canMove sky y → x = y) :
    matter sky ≠ matter element ∧ ¬ forForm sky ∧ ¬ forMotion sky := by
  have different := Prima.different_potencies_in_the_two_kinds_of_body B F sky element matter canReceiveAnother noOtherForm mutableElement
  have fixed := MoralHabit.unique_determination_excludes_habitual_disposition canMove forMotion sky motionCondition oneMotion
  exact ⟨different, fun h => noOtherForm (formCondition sky h), fixed⟩

/-- Health and beauty use a relationship among constituents, while an elemental
quality in the example has one given mode. Equal totals can conceal different
proportions; this illustrative arithmetic makes no physiological claim. -/
theorem equal_totals_of_constituents_can_be_apportioned_in_a_fitting_or_an_unfitting_way :
    let total := fun s : Nat × Nat => s.1 + s.2
    let fits := fun s : Nat × Nat => s.1 = s.2
    total (2,2) = total (1,3) ∧ fits (2,2) ∧ ¬ fits (1,3) ∧
    ¬ (∀ x y, total x = total y → (fits x ↔ fits y)) := by
  exact ⟨rfl, rfl, by decide, fun h => (by decide : (1:Nat) ≠ 3) ((h (2,2) (1,3) rfl).mp rfl)⟩

/-- The form completes the subject as a thing of its kind. If it leaves several
ways of acting open, that completion does not determine the manner in which its
operation is carried out. Contrast the single operation of a natural power. -/
theorem a_completed_nature_can_leave_the_manner_of_its_operation_undetermined
    {B A : Type} (formed : B → Prop) (can : B → A → Prop) (natural chooser : B) (x y : A)
    (complete : formed chooser) (alternatives : can chooser x ∧ can chooser y ∧ x ≠ y)
    (single : ∀ a b, can natural a → can natural b → a = b) :
    formed chooser ∧ (∀ a b, can natural a → can natural b → a = b) ∧
    ¬ (∀ s, formed s → ∀ a b, can s a → can s b → a = b) := by
  exact ⟨complete, single, fun h => alternatives.2.2 (h chooser complete x y alternatives.1 alternatives.2.1)⟩

/-- A perfection can be necessary to attain the end without being necessary for
every action of the underlying power. Choosing badly remains possible. -/
theorem a_perfection_required_for_the_end_need_not_be_required_for_every_exercise
    {S : Type} (acts attains ordered : S → Prop) (failed : S)
    (required : ∀ s, attains s → ordered s) (attempt : acts failed ∧ ¬ ordered failed) :
    ¬ attains failed ∧ ¬ (∀ s, acts s → ordered s) := by
  exact ⟨fun h => attempt.2 (required failed h), fun h => attempt.2 (h failed attempt.1)⟩

/-- One power can reach contrary courses; virtue and vice orient it in
specifically different ways. It may remain idle under either habit. The later
article also allows one cognitive habit to consider opposed objects. -/
theorem one_inactive_faculty_can_admit_opposite_courses_without_identifying_the_habits_that_incline_it
    {H S A : Type} (species : H → S) (fits : S → Prop) (virtue vice : H)
    (eligible good : A → Prop) (right wrong : A) (acting : Prop)
    (v : fits (species virtue)) (f : ¬ fits (species vice))
    (r : eligible right ∧ good right) (w : eligible wrong ∧ ¬ good wrong) (idle : ¬ acting) :
    species virtue ≠ species vice ∧ right ≠ wrong ∧ (∃ a, eligible a ∧ good a) ∧
    (∃ a, eligible a ∧ ¬ good a) ∧ ¬ acting := by
  have different := MoralHabitDistinctions.virtue_and_vice_diverge_in_species species fits virtue vice v f
  exact ⟨different, fun same => w.2 (same ▸ r.2), ⟨right,r⟩, ⟨wrong,w⟩, idle⟩

/-- The Leonine main text says “if”; a conclusion derived under that hypothesis
does not, simply by containing it, assert the hypothesis. -/
theorem the_conditional_about_a_composite_heaven_can_hold_without_asserting_that_it_is_composite
    (composite fixedForm needsHabit : Prop)
    (supposition : composite → fixedForm) (fixed : fixedForm → ¬ needsHabit) :
    (composite → ¬ needsHabit) ∧ ¬ (∀ p q : Prop, (p → q) → p) := by
  exact ⟨fun h => fixed (supposition h), fun h => h False True (fun _ => trivial)⟩

end Aquinas.WhenAPowerNeedsASettledDisposition
