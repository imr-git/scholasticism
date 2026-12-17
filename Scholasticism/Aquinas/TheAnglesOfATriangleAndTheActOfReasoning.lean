import Scholasticism.Aquinas.MoralDelightEffects
import Scholasticism.Aquinas.TheFluteAndTheContraryRest
import Scholasticism.Aquinas.PerceivingTheGoodAlreadyPossessed

namespace Aquinas.TheAnglesOfATriangleAndTheActOfReasoning

/-- I-II.33.3 co. Delight in reasoning can engage attention and help
the exercise. This rules out the proposed universal impediment. -/
theorem enjoyment_of_a_proof_can_help_the_act_of_reasoning_through_attention
    {A : Type} (proofAct : A) (enjoys attends aided blocked : A → Prop) (joy : enjoys proofAct)
    (attention : ∀ a, enjoys a → attends a) (exercise : ∀ a, attends a → aided a)
    (success : ∀ a, aided a → ¬ blocked a) :
    (aided proofAct ∧ ¬ blocked proofAct) ∧ ¬ (∀ a, enjoys a → blocked a) := by
  have help := MoralDelightEffects.proper_pleasure_supports_reason_by_attention
    enjoys attends aided proofAct joy attention exercise
  exact ⟨⟨help,success proofAct help⟩,fun law => success proofAct help (law proofAct joy)⟩

/-- I-II.33.3 arg. 2, co., ad 2. Operations of different faculties
can draw on the same person's attention. Distraction can suspend
a geometrical argument even where its conclusion is still true. -/
theorem distraction_can_interrupt_a_geometrical_argument_while_its_angle_sum_still_follows
    {T : Type} (now : T) (enjoysMusic listening attentive followsArgument : T → Prop)
    (music : enjoysMusic now) (occupied : ∀ t, enjoysMusic t → listening t)
    (interferes : ∀ t, listening t → ¬ attentive t) (needs : ∀ t, followsArgument t → attentive t)
    (a b c exterior : Nat) (exteriorAngle : a + b = exterior) (straight : exterior + c = 180) :
    ¬ followsArgument now ∧ a + b + c = 180 := by
  have result := TheFluteAndTheContraryRest.a_welcome_competing_activity_can_exclude_the_attention_needed_for_an_argument
    now enjoysMusic listening attentive followsArgument music occupied interferes needs
  exact ⟨result.2.1,by rw [exteriorAngle,straight]⟩

/-- I-II.33.3 s.c., co. A pleasure disordered with respect to the end
of choice can distort a practical estimate. It need not falsify a
speculative judgment. The model keeps those two judgments distinct. -/
theorem the_loss_of_a_right_practical_estimate_need_not_reverse_assent_to_the_angle_sum :
    ∃ (pleasureOutOfOrder seesPracticalEnd assentsToGeometry : Bool → Prop),
      (∀ t, pleasureOutOfOrder t → ¬ seesPracticalEnd t) ∧
      (seesPracticalEnd false ∧ assentsToGeometry false) ∧
      (pleasureOutOfOrder true ∧ ¬ seesPracticalEnd true ∧ assentsToGeometry true) ∧
      ¬ (∀ t, ¬ seesPracticalEnd t → ¬ assentsToGeometry t) := by
  refine ⟨fun t => t = true,fun t => t = false,fun _ => True,?_,
    ⟨rfl,trivial⟩,⟨rfl,by decide,trivial⟩,?_⟩
  · intro t yes no
    exact Bool.noConfusion (yes.symm.trans no)
  · exact fun law => law true (by decide) trivial

/-- I-II.33.3 arg. 1, ad 1. Rest considered as satisfaction in an
attained object can coexist with bodily disturbance. Wisdom 8:16
supplies a different case, resting in wisdom itself. -/
theorem rest_of_appetite_in_a_good_need_not_imply_quiet_in_the_bodily_powers :
    ∃ (atRest bodilyQuiet reasonAided : Bool → Prop),
      (atRest false ∧ ¬ bodilyQuiet false ∧ ¬ reasonAided false) ∧
      (atRest true ∧ bodilyQuiet true ∧ reasonAided true) ∧
      ¬ (∀ t, atRest t → bodilyQuiet t) := by
  refine ⟨fun _ => True,fun t => t = true,fun t => t = true,
    ⟨trivial,by decide,by decide⟩,⟨trivial,rfl,rfl⟩,?_⟩
  exact fun law => (by decide : false ≠ true) (law false trivial)

/-- I-II.33.3 arg. 3 and ad 3. Cognition can give rise to pleasure.
A subsequent disturbance of a bodily organ can disable imagination,
on which an exercise of reasoning then depends. -/
theorem an_apprehension_can_cause_pleasure_which_later_interrupts_a_condition_of_reasoning
    {T : Type} (earlier later : T) (apprehends delights disturbed imagines reasons : T → Prop)
    (initial : apprehends earlier) (cognition : ∀ t, apprehends t → delights t)
    (effect : delights earlier → disturbed later) (bodily : ∀ t, disturbed t → ¬ imagines t)
    (requiresImages : ∀ t, reasons t → imagines t) :
    (delights earlier ∧ disturbed later ∧ ¬ reasons later) ∧
      ¬ (∀ t, disturbed t → reasons t) := by
  have pleasure := cognition earlier initial
  have change := effect pleasure
  have impeded := fun reason => bodily later change (requiresImages later reason)
  exact ⟨⟨pleasure,change,impeded⟩,fun law => impeded (law later change)⟩

/-- I-II.33.4 arg. 2, s.c., ad 2. An activity produces pleasure and
is completed by pleasure in different causal respects. No reverse
production of that same initial act is required. -/
theorem the_completion_delight_superadds_to_an_act_is_compatible_with_production_in_one_direction
    {A : Type} (activity joy : A) (produces completes soughtFor : A → A → Prop)
    (operation : produces activity joy) (rest : completes joy activity)
    (asym : ∀ x y, produces x y → ¬ produces y x) (independentMotive : ¬ soughtFor activity joy) :
    activity ≠ joy ∧ (completes joy activity ∧ ¬ produces joy activity) ∧
      ¬ (∀ x y, completes y x → soughtFor x y) := by
  have distinct := PerceivingTheGoodAlreadyPossessed.an_operation_can_cause_delight_and_be_perfected_by_it_without_identity_or_reversed_causation
    activity joy produces completes operation rest asym
  exact ⟨distinct.1,distinct.2,fun all => independentMotive (all activity joy rest)⟩

/-- I-II.33.4 co., ad 1. Attention and diligence explain indirect
perfection on the side of the agent. It is the agent who acts more
carefully, while the pleasure may accompany an already existing act. -/
theorem one_who_rejoices_in_an_activity_can_perform_it_carefully_without_delight_initiating_it
    {P A : Type} (p : P) (a : A) (enjoys attends diligent startsThroughDelight : P → A → Prop)
    (joy : enjoys p a) (attentive : ∀ x y, enjoys x y → attends x y)
    (execution : ∀ x y, attends x y → diligent x y) (prior : ¬ startsThroughDelight p a) :
    diligent p a ∧ ¬ (∀ x y, diligent x y → startsThroughDelight x y) := by
  have work := MoralDelightEffects.delight_indirectly_perfects_operation
    enjoys attends diligent p a joy attentive execution
  exact ⟨work,fun all => prior (all p a work)⟩

/-- I-II.33.4 arg. 1, ad 1. A bodily pleasure impeding a distinct
rational exercise can strengthen its own appetitive act. The two
judgments about its effect need not be contradictory. -/
theorem the_operation_strengthened_by_a_pleasure_can_differ_from_the_one_it_impedes
    {A : Type} (own other : A) (strengthened impeded : A → Prop)
    (gain : strengthened own) (hindrance : impeded other) (incompatible : ∀ a, strengthened a → ¬ impeded a) :
    own ≠ other ∧ strengthened own ∧ impeded other ∧ ¬ (∀ a, impeded a → strengthened a) := by
  refine ⟨fun eq => incompatible other (eq ▸ gain) hindrance,gain,hindrance,?_⟩
  exact fun law => incompatible other (law other hindrance) hindrance

/-- I-II.33.4 arg. 3 and ad 3. Acquire a skill, exercise it, and
welcome the exercise. The last can complete what is already exercised
without being either the productive skill or the purpose of acquiring it. -/
theorem a_completion_of_an_act_can_be_distinct_from_its_habit_and_the_end_for_which_it_was_chosen :
    ∃ (habit act relish purpose : Nat) (makesPossible completes chosenFor : Nat → Nat → Prop),
      (habit ≠ relish ∧ act ≠ relish ∧ purpose ≠ relish) ∧
      (makesPossible habit act ∧ completes relish act ∧ chosenFor act purpose) ∧
      (¬ makesPossible relish act ∧ ¬ chosenFor act relish) := by
  refine ⟨0,1,2,3,fun a b => a = 0 ∧ b = 1,fun a b => a = 2 ∧ b = 1,
    fun a b => a = 1 ∧ b = 3,by decide,by decide,by decide⟩

end Aquinas.TheAnglesOfATriangleAndTheActOfReasoning
