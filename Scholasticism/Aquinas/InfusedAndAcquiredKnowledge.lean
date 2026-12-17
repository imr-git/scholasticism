import Scholasticism.Aquinas.KnowledgeInChrist

namespace Aquinas.InfusedAndAcquiredKnowledge

/-- III.11.1. The receptive intellect is in potency both to objects of
    its natural light and to communicated revelation. Apply III.9.3 with
    the union of the two receptive ranges; neither premise about impressed
    forms identifies the divine essence with a created likeness. -/
theorem natural_and_revealed_objects_of_infused_knowledge {O F : Type}
    (natural revealed known : O → Prop) (impressed : F → Prop) (represents : F → O → Prop)
    (forms : ∀ x, natural x ∨ revealed x → ∃ f, impressed f ∧ represents f x)
    (actualizes : ∀ f x, impressed f → represents f x → known x) :
    (∀ x, natural x → known x) ∧ (∀ x, revealed x → known x) := by
  have answers := Aquinas.KnowledgeInChrist.an_impressed_form_actualizes_receptive_capacity
    (fun x => natural x ∨ revealed x) known impressed represents forms actualizes
  exact ⟨fun x h => answers x (Or.inl h), fun x h => answers x (Or.inr h)⟩

/-- III.11.1 ad 3. The scope of practical wisdom extends to particular
    circumstances of action under the premise of complete prudence. -/
theorem practical_direction_requires_knowledge_of_particulars {A C : Type}
    (action : A → Prop) (circumstance : A → C → Prop) (directs : A → Prop) (knows : C → Prop)
    (prudent : ∀ a, action a → directs a)
    (need : ∀ a c, directs a → circumstance a c → knows c) :
    ∀ c, (∃ a, action a ∧ circumstance a c) → knows c := by
  rintro c ⟨a,act,applies⟩
  exact need a c (prudent a act) applies

/-- III.11.2. Ability to understand without turning to an image does not
    preclude another genuine intellectual episode using an image. -/
theorem images_can_serve_without_being_needed_for_every_act :
    ∃ (understands withImage : Bool → Prop), understands true ∧ withImage true ∧
      understands false ∧ ¬ withImage false ∧ ¬ (∀ e, understands e → withImage e) :=
  ⟨fun _ => True,fun e => e = true,True.intro,rfl,True.intro,Bool.noConfusion,
    fun necessary => Bool.noConfusion (necessary false True.intro)⟩

/-- III.11.3, Matt. 17. In the dialogue the sons' exemption is elicited
    from the rule on the subjects of the tax. Deriving a conclusion in use
    need not be the way its speaker originally learned it. -/
theorem reasoning_from_the_subjects_of_a_tax {P : Type}
    (son outsider owes : P → Prop) (rule : ∀ p, owes p → outsider p)
    (distinct : ∀ p, son p → ¬ outsider p) : ∀ p, son p → ¬ owes p :=
  fun p child payment => distinct p child (rule p payment)

theorem inference_in_use_need_not_be_acquisition :
    ∃ (alreadyKnown deduced learned : Bool → Prop),
      alreadyKnown true ∧ deduced true ∧ ¬ learned true ∧
      (∀ p, learned p → ¬ alreadyKnown p) :=
  ⟨fun p => p = true,fun _ => True,fun p => p = false,rfl,True.intro,Bool.noConfusion,
    by rintro _ rfl; exact Bool.noConfusion⟩

/-- III.11.4. Excellence measured by source and the mode belonging to the
    recipient can rank human and angelic knowledge in opposite directions.
    The two comparisons alone imply no contradiction. -/
theorem degree_from_the_source_and_mode_of_the_receiver :
    ∃ (certainty range nativeMode : Bool → Nat),
      certainty false < certainty true ∧ range false < range true ∧ nativeMode true < nativeMode false :=
  ⟨fun human => if human then 1 else 0, fun human => if human then 1 else 0,
    fun human => if human then 0 else 1,by decide,by decide,by decide⟩

/-- III.11.5. A habit endures through an interval without exercise and
    allows actual exercise when wanted; both distinguish it from bare
    capacity and from unceasing actual attention. -/
theorem retained_habit_and_voluntary_use :
    ∃ (habit wills acts : Bool → Prop), (∀ t, habit t) ∧ (∀ t, acts t ↔ habit t ∧ wills t) ∧
      ¬ acts false ∧ acts true :=
  ⟨fun _ => True,fun t => t = true,fun t => t = true,fun _ => True.intro,
    fun _ => ⟨fun h => ⟨True.intro,h⟩,And.right⟩,Bool.noConfusion,rfl⟩

/-- III.11.6. Under the per-genus specification of a habit, any two objects
    with distinct formal genera require distinct habits, even when both
    habits are infused into a single knower. -/
theorem different_genera_require_distinct_habits {O H G : Type}
    (a b : O) (genus : O → G) (habit : O → H) (subjectOf : H → G)
    (classified : ∀ x, subjectOf (habit x) = genus x) (different : genus a ≠ genus b) :
    habit a ≠ habit b := fun same =>
  different ((classified a).symm.trans ((congrArg subjectOf same).trans (classified b)))

/-- III.12.1. Scope is relative to the agent intellect. Universal
    knowledge within this range can exclude the essence of a separate
    substance as known by this particular route. -/
theorem the_range_of_acquisition_can_be_proper :
    ∃ (natural acquired infused : Bool → Prop), (∀ o, acquired o ↔ natural o) ∧
      acquired false ∧ ¬ acquired true ∧ infused true :=
  ⟨fun o => o = false,fun o => o = false,fun _ => True,fun _ => Iff.rfl,rfl,Bool.noConfusion,True.intro⟩

/-- III.12.2. Proper increase in acquired knowledge requires a new object
    acquired by a new abstraction. A fixed infused repertoire can coexist
    with strict inclusion between the two acquired repertoires. -/
theorem later_abstraction_can_enlarge_the_acquired_habit :
    ∃ (acquired : Bool → Bool → Prop) (infused : Bool → Bool → Prop),
      (∀ o, acquired false o → acquired true o) ∧ (∃ o, acquired true o ∧ ¬ acquired false o) ∧
      (∀ o, infused false o ↔ infused true o) :=
  ⟨fun later o => later = true ∨ o = false,fun _ _ => True,
    fun _ _ => Or.inl rfl, ⟨true,Or.inl rfl,fun h => h.elim Bool.noConfusion Bool.noConfusion⟩,
    fun _ => Iff.rfl⟩

/-- III.12.3. Source and recipient must be indexed by kind of instruction.
    Asking a question need not be an act of dependence on a human teacher.
    The doctrinal premise concerns Christ's office as first teacher. -/
theorem the_first_teacher_and_his_questions {P : Type}
    (christ : P) (first asks : P → Prop) (learnsFrom : P → P → Prop)
    (office : first christ) (unmoved : ∀ p, first p → ∀ q, ¬ learnsFrom p q)
    (dialogue : asks christ) :
    asks christ ∧ ¬ (∀ p, asks p → ∃ q, learnsFrom p q) := by
  refine ⟨dialogue,?_⟩
  intro transfer
  obtain ⟨q, instruction⟩ := transfer christ dialogue
  exact unmoved christ office q instruction

/-- III.12.4. The two pertinent sources are experience and immediate
    divine infusion. An angel can minister to the person while neither
    source of this knowledge is mediated by an angelic instructor. -/
theorem ministration_does_not_entail_angelic_instruction {Episode : Type}
    (knowledge experience infused angelic : Episode → Prop)
    (ways : ∀ e, knowledge e → experience e ∨ infused e)
    (abstraction : ∀ e, experience e → ¬ angelic e) (immediate : ∀ e, infused e → ¬ angelic e) :
    ∀ e, knowledge e → ¬ angelic e := by
  intro e knows
  exact (ways e knows).elim (abstraction e) (immediate e)

end Aquinas.InfusedAndAcquiredKnowledge
