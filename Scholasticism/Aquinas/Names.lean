import Scholasticism.Aquinas.Vision

namespace Aquinas.Prima

/-- ST I.13.1. Naming through an imperfect concept. -/
theorem a_name_reaches_its_object_through_a_concept
    (E F G : Type)
    (god : E)
    (sign : G → F)
    (refers : F → E → Prop)
    (comprehends : F → E → Prop)
    (ourName : G → Prop)
    (concept : ∃ n, ourName n ∧ refers (sign n) god)
    (limitation : ∀ n, ourName n → ¬ comprehends (sign n) god)
    : ∃ n, ourName n ∧ refers (sign n) god ∧ ¬ comprehends (sign n) god := by
  obtain ⟨n, ours, signifies⟩ := concept
  exact ⟨n, ours, signifies, limitation n ours⟩

/-- ST I.13.2. What absolute affirmative names signify. -/
theorem absolute_names_reach_the_divine_substance
    (E F G : Type)
    (god : E)
    (nameOf : G → F)
    (pure : F → Prop)
    (positive : G → Prop)
    (creatureInstances eminentIn signifiesIn : F → E → Prop)
    (meaning : ∀ n, positive n → pure (nameOf n))
    (creatures : ∀ f, pure f → ∃ x, creatureInstances f x)
    (preexistence : ∀ f x, pure f → creatureInstances f x → eminentIn f god)
    (reference : ∀ f, eminentIn f god → signifiesIn f god)
    : ∀ n, positive n → signifiesIn (nameOf n) god := by
  intro n h
  have pureMeaning := meaning n h
  obtain ⟨x, hx⟩ := creatures (nameOf n) pureMeaning
  exact reference (nameOf n) (preexistence (nameOf n) x pureMeaning hx)

/-- ST I.13.3. Perfection signified and mode of signifying. -/
theorem perfection_and_mode_of_signifying
    (E F : Type)
    (god : E)
    (simpleName fromCreature : F → Prop)
    (thingFits modeFits : F → E → Prop)
    (perfection : ∀ n, simpleName n → thingFits n god)
    (origin : ∀ n, simpleName n → fromCreature n)
    (restriction : ∀ n, fromCreature n → ¬ modeFits n god)
    : ∀ n, simpleName n → thingFits n god ∧ ¬ modeFits n god := fun n h => ⟨perfection n h, restriction n (origin n h)⟩

/-- ST I.13.4. Divine names can differ in sense. -/
theorem one_referent_diverse_conceptions
    (E F G : Type)
    (god : E)
    (a b : G)
    (referent : G → E)
    (sense : G → F)
    (synonymous : G → G → Prop)
    (first : referent a = god)
    (second : referent b = god)
    (distinction : sense a ≠ sense b)
    (synonymy : ∀ n m, synonymous n m → sense n = sense m)
    : referent a = referent b ∧ ¬ synonymous a b := ⟨first.trans second.symm, fun same => distinction (synonymy a b same)⟩

/-- ST I.13.5. Analogy through order to a cause. -/
theorem analogy_has_a_common_ground_and_different_senses
    (E F : Type)
    (creator creature : E)
    (divineSense createdSense : F)
    (effectOf : E → E → Prop)
    (orderedTo : F → F → Prop)
    (adequate : E → E → Prop)
    (origin : effectOf creature creator)
    (order : ∀ c a, effectOf c a → orderedTo createdSense divineSense)
    (inequality : ¬ adequate creature creator)
    (same : divineSense = createdSense → adequate creature creator)
    : orderedTo createdSense divineSense ∧ divineSense ≠ createdSense := ⟨order creature creator origin, fun eq => inequality (same eq)⟩

/-- ST I.13.6. Priority in reality and in naming. -/
theorem opposed_priorities_of_reality_and_naming
    (E F : Type)
    (god creature : E)
    (properName : F → Prop)
    (flowsFrom learnedFrom priorInReality priorInNaming : E → E → F → Prop)
    (source : ∀ n, properName n → flowsFrom creature god n)
    (experience : ∀ n, properName n → learnedFrom god creature n)
    (ontic : ∀ x y n, flowsFrom x y n → priorInReality y x n)
    (linguistic : ∀ x y n, learnedFrom x y n → priorInNaming y x n)
    : ∀ n, properName n → priorInReality god creature n ∧ priorInNaming creature god n := fun n h => ⟨ontic creature god n (source n h), linguistic god creature n (experience n h)⟩

/-- ST I.13.7. Temporal relative names. -/
theorem temporal_predication_from_a_changed_correlative
    (T : Type)
    (earlier later : T)
    (creatureRelated titleApplies : T → Prop)
    (divineState : T → T)
    (before : ¬ creatureRelated earlier)
    (after : creatureRelated later)
    (attribution : ∀ t, titleApplies t ↔ creatureRelated t)
    (immutability : divineState earlier = divineState later)
    : ¬ titleApplies earlier ∧ titleApplies later ∧ divineState earlier = divineState later := ⟨fun h => before ((attribution earlier).mp h), (attribution later).mpr after, immutability⟩

/-- ST I.13.8. The name God and universal providence. -/
theorem a_name_from_providence_can_name_the_nature
    (E F G : Type)
    (god : E)
    (divineName : G)
    (providence : F)
    (sourceOf : G → F)
    (bearer : F → E)
    (intended : G → E)
    (derivation : sourceOf divineName = providence)
    (activity : bearer providence = god)
    (denotesNature : intended divineName = bearer (sourceOf divineName))
    : sourceOf divineName = providence ∧ intended divineName = god := ⟨derivation, denotesNature.trans ((congrArg bearer derivation).trans activity)⟩

/-- ST I.13.9. Communicating a name by likeness. -/
theorem participated_title_without_identity_of_nature
    (E : Type)
    (god : E)
    (ownsNature sharesLikeness receivesTitle : E → Prop)
    (unique : ∀ x, ownsNature x → x = god)
    (participation : ∀ x, sharesLikeness x → receivesTitle x)
    : ∀ x, x ≠ god → sharesLikeness x → receivesTitle x ∧ ¬ ownsNature x := fun x d h => ⟨participation x h, fun nature => d (unique x nature)⟩

/-- ST I.13.10. God by nature, participation and opinion. -/
theorem participation_and_opinion_refer_to_the_primary_sense
    (F : Type)
    (primary participated supposed : F)
    (containsSense : F → F → Prop)
    (likeness belief : F → F → Prop)
    (participation : likeness participated primary)
    (estimation : belief supposed primary)
    (exemplarity : ∀ a b, likeness a b → containsSense a b)
    (intentionality : ∀ a b, belief a b → containsSense a b)
    (unlike : participated ≠ primary)
    (mistaken : supposed ≠ primary)
    : (containsSense participated primary ∧ participated ≠ primary) ∧ (containsSense supposed primary ∧ supposed ≠ primary) := ⟨⟨exemplarity participated primary participation, unlike⟩, ⟨intentionality supposed primary estimation, mistaken⟩⟩

/-- ST I.13.11. The name He Who Is. -/
theorem he_who_is_names_essence_under_existence
    (E F : Type)
    (god : E)
    (name : F)
    (signifies : F → E)
    (essence existence : E → E)
    (restricts presentTense : F → Prop)
    (meaning : signifies name = existence god)
    (identity : existence god = essence god)
    (universality : ¬ restricts name)
    (tense : presentTense name)
    : signifies name = essence god ∧ ¬ restricts name ∧ presentTense name := ⟨meaning.trans identity, universality, tense⟩

/-- ST I.13.12. Truth of affirmative theological propositions. -/
theorem true_affirmation_of_one_simple_reality
    (E F G : Type)
    (god : E)
    (subject predicate : G)
    (reference : G → E)
    (aspect : G → F)
    (trueOf : G → G → Prop)
    (subjectRef : reference subject = god)
    (predicateRef : reference predicate = god)
    (distinct : aspect subject ≠ aspect predicate)
    (composition : ∀ s p, reference s = reference p → aspect s ≠ aspect p → trueOf p s)
    : trueOf predicate subject ∧ aspect subject ≠ aspect predicate := ⟨composition subject predicate (subjectRef.trans predicateRef.symm) distinct, distinct⟩

end Aquinas.Prima
