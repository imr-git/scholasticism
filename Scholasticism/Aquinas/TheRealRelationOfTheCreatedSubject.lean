import Scholasticism.Aquinas.AnEffectWithoutASubjectInTransition

namespace Aquinas.Prima

/-- ST I. 45.3, arg. 1 An active description of the creator. -/
theorem the_active_and_passive_uses_force_symmetry_only_if_a_temporal_feature_must_be_real_in_both_subjects
    (Kind : Type)
    (creator creature : Kind)
    (realNewFeature : Kind → Prop)
    (immutable : ¬ realNewFeature creator)
    (symmetry : realNewFeature creature → realNewFeature creator)
    : ¬ realNewFeature creature ∧ ¬ (realNewFeature creator ∨ realNewFeature creature) := by
  have no := fun h => immutable (symmetry h)
  exact ⟨no,fun either => either.elim immutable no⟩

/-- ST I. 45.3, arg. 2 Why treating creation as a third thing threatens a regress. -/
theorem a_new_creation_for_every_created_relation_generates_a_sequence_with_no_last_member
    (Kind : Type)
    (relationAt : Nat → Kind)
    (needsFurther : Kind → Prop)
    (reached : Nat → Prop)
    (step : ∀ n, reached n → needsFurther (relationAt n))
    (mediator : ∀ n, needsFurther (relationAt n) → reached (n+1))
    (start : reached 0)
    : (∀ n, reached n ∧ needsFurther (relationAt n)) ∧ ¬ (∃ n, reached n ∧ ¬ reached (n+1)) := by
  have chain := reifying_every_opposition_as_a_further_relation_precludes_a_last_level_of_mediation Kind relationAt needsFurther reached step mediator start
  exact ⟨fun n => ⟨chain.1 n,step n (chain.1 n)⟩,chain.2⟩

/-- ST I. 45.3, arg. 3 Which must come first. -/
theorem subject_and_terminus_cannot_have_opposite_priorities_in_the_same_order
    (Kind : Type)
    (creature creation : Kind)
    (precedes : Kind → Kind → Prop)
    (subject : precedes creature creation)
    (asymmetry : ∀ x y, precedes x y → ¬ precedes y x)
    : ¬ precedes creation creature ∧ ¬ (precedes creature creation ∧ precedes creation creature) := by
  have no := asymmetry _ _ subject
  exact ⟨no,fun pair => no pair.2⟩

/-- ST I. 45.3, s. c. An a fortiori argument from generation. -/
theorem the_greater_scope_of_producing_a_whole_substance_supports_the_contrary_only_under_a_preservation_premise
    (Kind : Type)
    (generation creation : Kind)
    (scope : Kind → Nat)
    (realInProduct : Kind → Prop)
    (generationFact : realInProduct generation)
    (greater : scope generation < scope creation)
    (preservation : ∀ a b, realInProduct a → scope a < scope b → realInProduct b)
    : (realInProduct generation ∧ realInProduct creation) ∧ generation ≠ creation := ⟨⟨generationFact,preservation _ _ generationFact greater⟩,fun e => (Nat.ne_of_lt greater) (congrArg scope e)⟩

/-- ST I. 45.3, co. What creation adds in the creature. -/
theorem removing_the_change_while_retaining_the_creatures_reference_to_its_source_leaves_real_dependence
    (Kind Person : Type)
    (creation : Kind)
    (creature god : Person)
    (change dependence requiresSubject : Kind → Prop)
    (realRelation : Person → Person → Prop)
    (alternative : change creation ∨ dependence creation)
    (motion : ∀ x, change x → requiresSubject x)
    (total : ¬ requiresSubject creation)
    (ground : dependence creation → realRelation creature god)
    : (realRelation creature god ∧ dependence creation) ∧ ¬ change creation := by
  have reduction := creation_as_a_real_relation_in_the_creature Kind creation change dependence requiresSubject alternative motion total
  exact ⟨⟨ground reduction.1,reduction.1⟩,reduction.2⟩

/-- ST I. 45.3, ad 1 The different subjects of the two relations. -/
theorem the_real_dependence_of_the_creature_makes_the_creator_title_true_without_a_divine_accident
    (Person : Type)
    (creature god : Person)
    (depends namedRelativeTo : Person → Person → Prop)
    (acquiredAccident : Person → Prop)
    (created : depends creature god)
    (conversion : ∀ x y, depends x y → namedRelativeTo y x)
    (unchanged : ¬ acquiredAccident god)
    : (depends creature god ∧ namedRelativeTo god creature) ∧ ¬ (∀ x y, namedRelativeTo x y → acquiredAccident x) := by
  have title := a_real_relation_in_the_creature_can_ground_the_converse_description_of_god Person creature god depends namedRelativeTo acquiredAccident created conversion unchanged
  exact ⟨⟨created,title.1⟩,fun universal => title.2 (universal _ _ title.1)⟩

/-- ST I. 45.3, ad 2 No intermediate creation is required. -/
theorem a_relation_can_refer_to_its_object_through_its_own_directedness
    (Kind Person : Type)
    (dependence : Kind)
    (god : Person)
    (refers : Kind → Person → Prop)
    (requiresFurtherFor : Kind → Person → Prop)
    (byOwnAccount : Kind → Person → Prop)
    (personal : byOwnAccount dependence god)
    (content : ∀ r p, byOwnAccount r p → refers r p)
    (direct : ∀ r p, byOwnAccount r p → ¬ requiresFurtherFor r p)
    : (refers dependence god ∧ ¬ requiresFurtherFor dependence god) ∧ ¬ (∀ r p, refers r p → requiresFurtherFor r p) := by
  have relation := content _ _ personal
  have no := direct _ _ personal
  exact ⟨⟨relation,no⟩,fun other => no (other _ _ relation)⟩

/-- ST I. 45.3, ad 3 Priority of the subject and priority of the object. -/
theorem the_creature_can_be_subject_of_dependence_and_terminus_of_production_under_different_orders
    (Kind : Type)
    (subject relation source : Kind)
    (supports priorInCausation priorInInherence : Kind → Kind → Prop)
    (subjectData : supports subject relation)
    (inherence : ∀ s r, supports s r → priorInInherence s r)
    (strict : ∀ x y, priorInInherence x y → ¬ priorInInherence y x)
    (origin : priorInCausation source subject)
    : (priorInInherence subject relation ∧ priorInCausation source subject) ∧ ¬ priorInInherence relation subject := by
  have support := inherence _ _ subjectData
  exact ⟨⟨support,origin⟩,strict _ _ support⟩

/-- ST I. 45.3, ad 3 Why a persisting creature need not continually begin. -/
theorem persistent_dependence_after_an_initial_gift_does_not_repeat_its_beginning
    (Kind : Type)
    (initial later : Kind)
    (depends begins newlyCreated : Kind → Prop)
    (stages : (depends initial ∧ begins initial) ∧ (depends later ∧ ¬ begins later))
    (usage : ∀ t, newlyCreated t ↔ depends t ∧ begins t)
    : (newlyCreated initial ∧ depends later ∧ ¬ newlyCreated later) ∧ ¬ (∀ t, depends t → newlyCreated t) := by
  have no := fun n => stages.2.2 ((usage _).1 n).2
  exact ⟨⟨(usage _).2 stages.1,stages.2.1,no⟩,fun repeatGift => no (repeatGift _ stages.2.1)⟩

end Aquinas.Prima
