import Scholasticism.Aquinas.MoralDelightCauses
import Scholasticism.Aquinas.PassionsInChrist

namespace Aquinas.TheFiveLoavesAndTheJoyOfInquiry

/-- I-II.32.8 arg. 1, s.c., co., ad 1. A felt lack of understanding
can become an inquiry. Hope explains why ignorance in conjunction with
this inquiry sometimes pleases, without assigning pleasure to every lack. -/
theorem hope_can_make_the_inquirers_lack_of_an_explanation_an_occasion_of_joy
    {P : Type} (p : P) (observes knows asks hopes glad : P → Prop) (effect : observes p)
    (unknown : ¬ knows p) (wonder : ∀ x, observes x → ¬ knows x → asks x) (hope : hopes p)
    (expectation : ∀ x, asks x → hopes x → glad x) :
    (asks p ∧ glad p) ∧ ∃ (ignorant seeks expects delights : Bool → Prop),
      (ignorant false ∧ ¬ seeks false ∧ ¬ delights false) ∧
      (ignorant true ∧ seeks true ∧ expects true ∧ delights true) := by
  have joy := MoralDelightCauses.wonder_pleases_through_hope_of_understanding
    observes knows asks hopes glad p effect unknown wonder hope expectation
  exact ⟨⟨wonder p effect unknown,joy⟩,fun _ => True,fun x => x = true,fun x => x = true,
    fun x => x = true,⟨trivial,by decide,by decide⟩,⟨trivial,rfl,rfl,rfl⟩⟩

/-- I-II.32.8 co., ad 1. Discovery can revise a mistaken estimate
before the observer understands the explanatory cause. -/
theorem discovering_that_an_effect_differs_from_ones_estimate_need_not_uncover_its_cause :
    ∃ (foresees effectObserved recognizesDifference knowsCause : Bool → Prop),
      (¬ foresees true ∧ effectObserved true ∧ recognizesDifference true ∧ ¬ knowsCause true) ∧
      ¬ (∀ a, recognizesDifference a → knowsCause a) := by
  refine ⟨fun _ => False,fun a => a = true,fun a => a = true,fun _ => False,
    ⟨id,rfl,rfl,id⟩,?_⟩
  exact fun law => law true rfl

/-- I-II.32.8 arg. 2 and ad 2. Rest in an understood good and the
felt delight which accompanies a discovery admit different comparisons. -/
theorem contemplating_a_known_truth_can_afford_more_rest_while_discovery_is_more_keenly_felt :
    ∃ (rest desire felt : Bool → Nat),
      (rest false < rest true ∧ desire true < desire false ∧ felt true < felt false) ∧
      ¬ (∀ a b, rest a < rest b → felt a ≤ felt b) := by
  refine ⟨fun known => if known then 2 else 1,fun known => if known then 1 else 3,
    fun known => if known then 1 else 3,⟨by decide,by decide,by decide⟩,?_⟩
  exact fun all => (by decide : ¬ ((3 : Nat) ≤ 1)) (all false true (by decide))

/-- I-II.32.8 arg. 3, ad 3. Augustine on John 6 proposes a common
divine agent for the grain harvest and the feeding with five loaves.
Habituation can change attention while leaving the attribution fixed. -/
theorem augustines_grain_and_five_loaves_can_have_one_agent_and_differ_in_the_notice_they_receive :
    ∃ (source : Bool → Unit) (familiar arrestsAttention : Bool → Prop),
      source false = source true ∧ familiar false ∧ ¬ familiar true ∧
      ¬ arrestsAttention false ∧ arrestsAttention true ∧
      ¬ (∀ a b, source a = source b → (arrestsAttention a ↔ arrestsAttention b)) := by
  refine ⟨fun _ => (),fun a => a = false,fun a => a = true,rfl,rfl,by decide,by decide,rfl,?_⟩
  exact fun all => (by decide : false ≠ true) ((all false true rfl).2 rfl)

/-- I-II.32.8 co. The object imitated can be painful to see. Identifying
its representation nevertheless exercises a congenial rational operation. -/
theorem the_pleasure_of_recognizing_an_image_does_not_require_pleasure_in_seeing_the_original
    {O : Type} (original image : O) (pleasantToSee : O → Prop) (represents recognizes : O → O → Prop)
    (painful : ¬ pleasantToSee original) (likeness : represents image original)
    (matchObject : recognizes image original)
    (comparison : ∀ x y, represents x y → recognizes x y → pleasantToSee x) :
    (pleasantToSee image ∧ ¬ pleasantToSee original) ∧
      ¬ (∀ x y, represents x y → pleasantToSee x → pleasantToSee y) := by
  have joy := comparison image original likeness matchObject
  exact ⟨⟨joy,painful⟩,fun law => painful (law image original likeness joy)⟩

/-- I-II.32.8 co. Rescue after a great danger may be especially welcome
as an unexpected deliverance. The surviving person's pleasure does not license
the inference that the person enjoyed being in danger. -/
theorem the_delight_of_an_unexpected_escape_can_be_added_to_the_joy_of_recognizing_safety
    {E : Type} (e : E) (remembers escaped recognizes glad unexpected intensifies enjoyedDanger : E → Prop)
    (past : remembers e) (safe : escaped e) (surprise : unexpected e) (painful : ¬ enjoyedDanger e)
    (recall : ∀ x, remembers x → escaped x → recognizes x) (rest : ∀ x, recognizes x → glad x)
    (wonder : ∀ x, unexpected x → glad x → intensifies x) :
    glad e ∧ intensifies e ∧ ¬ (∀ x, intensifies x → enjoyedDanger x) := by
  have joy := MoralDelightCauses.remembered_sorrow_can_cause_present_delight
    remembers escaped recognizes glad e past safe recall rest
  exact ⟨joy,wonder e surprise joy,fun law => painful (law e (wonder e surprise joy))⟩

/-- I-II.32.8 ad 1 read with III.15.8. What is new in experience
need not be new to every mode of knowing. The formal comparison uses
the specific modality distinction from the treatment of Christ's wonder. -/
theorem a_new_experience_can_leave_every_item_of_infused_knowledge_without_a_new_acquisition :
    ∃ (acquired infused : Bool → Bool → Prop) (x : Bool),
      (acquired true x ∧ ¬ acquired false x) ∧ (∀ y, infused true y → infused false y) := by
  obtain ⟨acquired, infused, x, seen, before, noNew⟩ := PassionsInChrist.novelty_can_be_confined_to_experience
  refine ⟨acquired,infused,x,⟨seen,before⟩,?_⟩
  intro y later
  exact Classical.byContradiction (fun earlier => noNew ⟨y,later,earlier⟩)

end Aquinas.TheFiveLoavesAndTheJoyOfInquiry
