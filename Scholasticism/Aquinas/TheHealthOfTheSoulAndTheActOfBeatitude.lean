import Scholasticism.Aquinas.MoralVirtueSubjects
import Scholasticism.Aquinas.ExerciseAndContinuity
import Scholasticism.Aquinas.Knowledge

namespace Aquinas.TheHealthOfTheSoulAndTheActOfBeatitude

/-- A power sustaining the life of other animals fails the proposed test of
specificity. The formal principle is selected by the act proper to the rational faculty. -/
theorem a_shared_capacity_for_bodily_being_cannot_supply_the_specific_perfection_of_rational_action
    {H P : Type} (faculty : H → P) (rational acts sustainsBeing animal : P → Prop) (operative : H → Prop)
    (v : H) (specific : rational (faculty v)) (distinct : ∀ p, rational p → ¬ animal p)
    (shared : ∀ p, sustainsBeing p → animal p) (division : ∀ p, sustainsBeing p ∨ acts p)
    (perfection : ∀ h, acts (faculty h) → operative h) :
    operative v ∧ ¬ sustainsBeing (faculty v) := by
  have byForm : ∀ p, rational p → acts p := fun p hr =>
    (division p).resolve_left (fun mat => distinct p hr (shared p mat))
  exact ⟨MoralVirtue.human_virtue_is_operative faculty rational acts operative v specific byForm perfection,
    fun mat => distinct _ specific (shared _ mat)⟩

/-- Duration measures continued being. It leaves moral choice undetermined
even when two lives have the same finite span. An unbounded span and a
bounded span also witness the two natural cases mentioned in the objection. -/
theorem duration_of_being_does_not_determine_the_quality_of_an_exercise :
    let continues := fun lasting : Bool => fun t : Nat => lasting = true ∨ t < 2
    (∀ t, continues true t) ∧ (continues false 1 ∧ ¬ continues false 2) ∧
    (∃ a b : Bool × Bool, (∀ t, continues a.1 t ↔ continues b.1 t) ∧ a.2 ≠ b.2) := by
  exact ⟨fun _ => Or.inl rfl,⟨Or.inr (by decide),by decide⟩,
    ⟨(false,true),(false,false),fun _ => Iff.rfl,by decide⟩⟩

/-- Cicero's analogy allows the same due order to characterize both persons
or both bodies. It cannot transport every predicate through that likeness,
in particular the office of directing free judgment. -/
theorem sharing_the_character_of_due_order_does_not_exclude_the_souls_direction_of_choice :
    let ordered := fun _ : Bool => True
    let directsChoice := fun rational : Bool => rational = true
    (ordered false ∧ ordered true) ∧ (¬ directsChoice false ∧ directsChoice true) ∧
    ¬ (∀ a b, ordered a → ordered b → (directsChoice a ↔ directsChoice b)) := by
  exact ⟨⟨trivial,trivial⟩,⟨by decide,rfl⟩,
    fun transfer => (by decide : false ≠ true) ((transfer false true trivial trivial).2 rfl)⟩

/-- In the first reply two orders matter: appetite follows judgment and judgment
answers to its object. Agreement of the first two alone leaves error open. -/
theorem inward_agreement_reaches_a_due_external_object_only_with_a_right_judgment
    {X : Type} (desire judgment fitting : X) (follows : desire = judgment) :
    (desire = fitting ↔ judgment = fitting) ∧
    (∃ d j f : Bool, d = j ∧ d ≠ f ∧ j ≠ f) := by
  exact ⟨by rw [follows],⟨true,true,false,rfl,by decide,by decide⟩⟩

/-- A good faculty and its good work can be distinguished by performances:
sound sight permits true discrimination, whereas the same answer on one object
cannot establish that the whole discriminating power is reliable. -/
theorem the_good_work_of_sight_is_tested_across_objects_and_not_by_one_accurate_response :
    let sound := fun x : Bool => x
    let impaired := fun _ : Bool => true
    (∀ x, sound x = x) ∧ (impaired true = sound true) ∧
    (impaired false ≠ sound false) ∧ ¬ (∀ x, impaired x = x) := by
  exact ⟨fun _ => rfl,rfl,by decide,fun h => (by decide : true ≠ false) (h false)⟩

/-- God's understanding is one with divine substance. The created attainment
likened to that understanding is an exercise and can be explicitly distinct
from the divine reality. Identity in God licenses no numerical identity across subjects. -/
theorem likeness_in_the_act_of_beatitude_preserves_the_distinction_of_divine_and_created_actuality
    {E G : Type} (divineAct substance : E) (potency : E → E → Prop)
    (completion : divineAct ≠ substance → potency substance divineAct)
    (pure : ∀ x, ¬ potency substance x)
    (ready exercise potential ultimate : G → Prop) (g : G)
    (division : ready g ∨ exercise g) (idle : ∀ x, ready x → potential x)
    (happiness : ultimate g) (finished : ∀ x, ultimate x → ¬ potential x)
    (human : G → E) (distinct : human g ≠ substance) (resembles : E → E → Prop)
    (likeness : resembles (human g) substance) :
    exercise g ∧ ¬ ready g ∧ resembles (human g) divineAct ∧ human g ≠ divineAct := by
  have identical := Prima.the_divine_act_of_understanding_is_substance E divineAct substance potency completion pure
  obtain ⟨works,achieved⟩ := ExerciseAndContinuity.a_last_perfection_in_act_reaches_exercise_under_the_form_operation_division
    ready exercise potential ultimate g division idle happiness finished
  exact ⟨works,achieved,identical.symm ▸ likeness,identical.symm ▸ distinct⟩

/-- In the case later specified at I-II.56.4, the sensitive appetite serves
a rational act. Its failure to be disposed can impede the perfect deed
despite direction from reason. -/
theorem reason_can_direct_an_act_whose_perfection_is_blocked_by_an_undisposed_appetite
    {A P : Type} (perfect : A → Prop) (directs serves : P → A → Prop) (disposed : P → Prop)
    (a : A) (reason appetite : P) (r : directs reason a) (s : serves appetite a)
    (agent : ∀ x p, perfect x → directs p x → disposed p)
    (instrument : ∀ x p, perfect x → serves p x → disposed p)
    (resists : ¬ disposed appetite) : directs reason a ∧ ¬ perfect a := by
  refine ⟨r,fun finished => ?_⟩
  have order := MoralVirtueSubjects.sensitive_power_must_share_in_rational_order perfect directs serves
    disposed a reason appetite finished r s agent instrument
  exact resists order.2

end Aquinas.TheHealthOfTheSoulAndTheActOfBeatitude
