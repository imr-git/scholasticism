import Scholasticism.Aquinas.PaulsPartialKnowledgeJeromesInvitationAndTheHabitThatRemains

namespace Aquinas.Prima

/-- ST I. 89.6, arg. 1 Which kind of memory the objection requires. -/
theorem denying_recollection_as_a_sensory_operation_excludes_reconsideration_only_if_every_return_to_an_earlier_object_uses_sensation
    (Object : Type)
    (theoremObject : Object)
    (retained reconsiders recallsSensation : Object → Prop)
    (intellectual : retained theoremObject ∧ reconsiders theoremObject)
    (separation : ¬ recallsSensation theoremObject)
    : (reconsiders theoremObject ∧ ¬ recallsSensation theoremObject) ∧ ¬ (∀ x, retained x → reconsiders x → recallsSensation x) := by
  exact ⟨⟨intellectual.2,separation⟩,fun all => separation (all _ intellectual.1 intellectual.2)⟩

/-- ST I. 89.6, arg. 2 The strength of a species and the state of its user. -/
theorem an_unchanged_received_form_can_be_exercised_under_two_different_conditions_of_its_subject
    (State : Type)
    (joined apart : State)
    (strength : State → Nat)
    (needsImage : State → Prop)
    (same : strength joined = strength apart)
    (different : needsImage joined ∧ ¬ needsImage apart)
    : ¬ (∀ x y, strength x = strength y → (needsImage x ↔ needsImage y)) := by
  exact fun law => different.2 ((law _ _ same).mp different.1)

/-- ST I. 89.6, arg. 3 The learning act and the practiced act. -/
theorem similarity_of_the_acts_that_generate_and_follow_a_habit_does_not_by_itself_establish_identity_of_their_mode
    (Act Kind Mode : Type)
    (learning practiced : Act)
    (kindOf : Act → Kind)
    (manner : Act → Mode)
    (common : kindOf learning = kindOf practiced)
    (differs : manner learning ≠ manner practiced)
    : learning ≠ practiced ∧ ¬ (∀ x y, kindOf x = kindOf y → manner x = manner y) := by
  exact ⟨fun eq => differs (congrArg manner eq),fun all => differs (all _ _ common)⟩

/-- ST I. 89.6, s. c. Remember the goods you received. -/
theorem abrahams_instruction_to_remember_presupposes_access_to_a_good_received_during_life
    (Item : Type)
    (goods : Item)
    (formerlyReceived commanded accessible : Item → Prop)
    (record : formerlyReceived goods)
    (address : commanded goods)
    (force : ∀ x, commanded x → formerlyReceived x → accessible x)
    : (∃ x, formerlyReceived x ∧ accessible x) ∧ ¬ (∀ x, formerlyReceived x → ¬ accessible x) := by
  have h := force _ address record
  exact ⟨⟨_,record,h⟩,fun all => all _ record h⟩

/-- ST I. 89.6, co. The stone and the eye. -/
theorem two_acts_of_seeing_the_same_stone_can_share_their_object_and_differ_in_sharpness
    (Act Object : Type)
    (first second : Act)
    (stone : Object)
    (looksAt : Act → Object)
    (sharpness : Act → Nat)
    (same : looksAt first = stone ∧ looksAt second = stone)
    (different : sharpness first < sharpness second)
    : looksAt first = looksAt second ∧ first ≠ second ∧ ¬ (∀ x y, looksAt x = looksAt y → sharpness x = sharpness y) := by
  have common := same.1.trans same.2.symm
  exact ⟨common,fun eq => (Nat.lt_irrefl _) (eq ▸ different),fun law => (Nat.ne_of_lt different) (law _ _ common)⟩

/-- ST I. 89.6, co. The previous result on retention and the new conclusion on exercise. -/
theorem a_species_learned_during_life_can_ground_consideration_after_separation_under_a_mode_distinct_from_using_an_image
    (Species Mode : Type)
    (oldForm : Species)
    (oldMode newMode : Mode)
    (retained : Species → Prop)
    (accessible : Species → Mode → Prop)
    (needsImage : Mode → Prop)
    (continuity : retained oldForm)
    (newExercise : ∀ s, retained s → accessible s newMode)
    (embodied : needsImage oldMode)
    (separate : ¬ needsImage newMode)
    : (retained oldForm ∧ accessible oldForm newMode) ∧ oldMode ≠ newMode ∧ ¬ (∀ m, accessible oldForm m → needsImage m) := by
  have change := retained_species_support_knowledge_in_a_new_mode Species Mode oldForm oldMode newMode retained accessible needsImage continuity newExercise embodied separate
  exact ⟨⟨continuity,change.1⟩,change.2,fun all => separate (all _ change.1)⟩

/-- ST I. 89.6, ad 1 Two senses of memory. -/
theorem an_unconsidered_learned_form_can_supply_intellectual_memory_when_no_sensory_recollection_occurs
    (Item : Type)
    (species : Item)
    (learned retained attended : Item → Prop)
    (intellectualMemory sensoryRecollection : Prop)
    (acquired : learned species)
    (inactive : ¬ attended species)
    (stored : ∀ f, learned f → retained f)
    (usage : (∃ f, retained f ∧ ¬ attended f) → intellectualMemory)
    (separated : ¬ sensoryRecollection)
    : (intellectualMemory ∧ ¬ sensoryRecollection) ∧ ¬ (intellectualMemory → sensoryRecollection) := by
  have memory := intellectual_memory_as_retaining_an_unconsidered_species Item species learned retained attended intellectualMemory acquired inactive stored usage
  exact ⟨⟨memory,separated⟩,fun law => separated (law memory)⟩

/-- ST I. 89.6, ad 2 Where the difference of mode arises. -/
theorem different_states_of_one_knower_can_explain_a_change_in_mode_at_constant_representational_strength
    (State Mode : Type)
    (joined apart : State)
    (power : State → Nat)
    (operation dueToState : State → Mode)
    (stable : power joined = power apart)
    (modeRule : ∀ s, operation s = dueToState s)
    (change : dueToState joined ≠ dueToState apart)
    : operation joined ≠ operation apart ∧ ¬ (∃ f : Nat → Mode, ∀ s, f (power s) = operation s) := by
  have no : operation joined ≠ operation apart := fun eq => change ((modeRule _).symm.trans (eq.trans (modeRule _)))
  refine ⟨no,?_⟩
  rintro ⟨f,h⟩
  exact no ((h _).symm.trans ((congrArg f stable).trans (h _)))

/-- ST I. 89.6, ad 3 Practice in political justice. -/
theorem doing_a_just_thing_can_precede_the_delight_that_accompanies_acting_from_a_settled_habit_of_justice
    (Act : Type)
    (earlier later : Act)
    (justInKind delights : Act → Prop)
    (both : justInKind earlier ∧ justInKind later)
    (education : ¬ delights earlier ∧ delights later)
    : (justInKind earlier ∧ ¬ delights earlier) ∧ (justInKind later ∧ delights later) ∧ ¬ (∀ a, justInKind a → delights a) := by
  exact ⟨⟨both.1,education.1⟩,⟨both.2,education.2⟩,fun law => education.1 (law _ both.1)⟩

end Aquinas.Prima
