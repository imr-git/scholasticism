import Scholasticism.Aquinas.Names

namespace Aquinas.Prima

/-- ST I.14.1. Cognition and immateriality. -/
theorem immateriality_and_cognitive_reach
    (E F : Type)
    (god : E)
    (knows : E → F → Prop)
    (atLeastAsImmaterial : E → E → Prop)
    (supreme : ∀ x, atLeastAsImmaterial god x)
    (ordering : ∀ a b f, atLeastAsImmaterial a b → knows b f → knows a f)
    : ∀ x f, knows x f → knows god f := fun x f h => ordering god x f (supreme x) h

/-- ST I.14.2. The first intellect knows through itself. -/
theorem self_understanding_through_its_own_form
    (E F : Type)
    (god : E)
    (intellect species : F)
    (intellectuallyPresent : F → E → Prop)
    (understandsThrough : E → F → Prop)
    (actuality : intellectuallyPresent species god)
    (pureAct : species = intellect)
    (operation : ∀ x f, intellectuallyPresent f x → understandsThrough x f)
    : intellectuallyPresent intellect god ∧ understandsThrough god intellect := by
  have presence : intellectuallyPresent intellect god := pureAct ▸ actuality
  exact ⟨presence, operation god intellect presence⟩

/-- ST I.14.3. Comprehension through adequacy to the object. -/
theorem self_comprehension_through_equal_actuality
    (E F : Type)
    (god : E)
    (cognitivePower actuality intelligibility : E → F)
    (knowledge : cognitivePower god = actuality god)
    (object : intelligibility god = actuality god)
    : cognitivePower god = intelligibility god := knowledge.trans object.symm

/-- ST I.14.4. Understanding as the divine substance. -/
theorem the_divine_act_of_understanding_is_substance
    (E : Type)
    (intellectAct substance : E)
    (potentialTo : E → E → Prop)
    (completion : intellectAct ≠ substance → potentialTo substance intellectAct)
    (pure : ∀ f, ¬ potentialTo substance f)
    : intellectAct = substance := Classical.byContradiction (fun separate => pure intellectAct (completion separate))

/-- ST I.14.5. Other things known in their cause. -/
theorem knowledge_of_power_includes_its_effects
    (E : Type)
    (god : E)
    (perfectlyKnown powerKnown : E → Prop)
    (effectOf knownIn : E → E → Prop)
    (self : perfectlyKnown god)
    (access : ∀ x, perfectlyKnown x → powerKnown x)
    (range : ∀ a x, powerKnown a → effectOf x a → knownIn x a)
    : ∀ x, effectOf x god → knownIn x god := fun x h => range god x (access god self) h

/-- ST I.14.6. Proper knowledge of things in their differences. -/
theorem proper_knowledge_of_particular_modes
    (E F : Type)
    (creature : E → Prop)
    (mode : E → F)
    (attainable knownMode : F → Prop)
    (knowsDistinctly : E → Prop)
    (participation : ∀ x, creature x → attainable (mode x))
    (selfKnowledge : ∀ m, attainable m → knownMode m)
    (properObject : ∀ x, knownMode (mode x) → knowsDistinctly x)
    : ∀ x, creature x → knowsDistinctly x := fun x h => properObject x (selfKnowledge (mode x) (participation x h))

/-- ST I.14.7. Knowing in a cause and reasoning from it. -/
theorem immediate_knowledge_excludes_discourse
    (E : Type)
    (effect knownInCause previouslyUnknown : E → Prop)
    (inferred : E → Prop)
    (immediate : ∀ x, effect x → knownInCause x)
    (present : ∀ x, knownInCause x → ¬ previouslyUnknown x)
    (learning : ∀ x, inferred x → previouslyUnknown x)
    : ∀ x, effect x → ¬ inferred x := fun x h disc => present x (immediate x h) (learning x disc)

/-- ST I.14.8. Knowledge joined to will as cause. -/
theorem productive_knowledge_requires_determination_by_will
    (E F : Type)
    (effect : E → Prop)
    (plan : E → F)
    (produces chosen : F → E → Prop)
    (knownForm : F → Prop)
    (art : ∀ x, effect x → knownForm (plan x))
    (decision : ∀ x, effect x → chosen (plan x) x)
    (execution : ∀ f x, knownForm f → chosen f x → produces f x)
    : ∀ x, effect x → ∃ f, knownForm f ∧ chosen f x ∧ produces f x := fun x h => ⟨plan x, art x h, decision x h, execution (plan x) x (art x h) (decision x h)⟩

/-- ST I.14.9. Two ways of knowing what is absent now. -/
theorem vision_and_simple_intelligence
    (E T : Type)
    (actualAt : E → T → Prop)
    (possible seen conceived : E → Prop)
    (vision : ∀ x t, actualAt x t → seen x)
    (possibility : ∀ x, possible x → conceived x)
    (presentToGaze : ∀ x, seen x → ∃ t, actualAt x t)
    : (∀ x t, actualAt x t → seen x) ∧ (∀ x, possible x → (∀ t, ¬ actualAt x t) → conceived x ∧ ¬ seen x) := by
  refine ⟨vision, ?_⟩
  intro x h absent
  refine ⟨possibility x h, ?_⟩
  intro sight
  obtain ⟨t, actual⟩ := presentToGaze x sight
  exact absent t actual

/-- ST I.14.10. Knowledge of evil through its corresponding good. -/
theorem evil_known_as_a_privation
    (E F : Type)
    (privationOf knownThrough : E → F → Prop)
    (goodKnown : F → Prop)
    (evil : E → Prop)
    (lack : ∀ x, evil x → ∃ g, goodKnown g ∧ privationOf x g)
    (contrast : ∀ x g, goodKnown g → privationOf x g → knownThrough x g)
    : ∀ x, evil x → ∃ g, goodKnown g ∧ knownThrough x g := by
  intro x hx
  obtain ⟨g, good, deprived⟩ := lack x hx
  exact ⟨g, good, contrast x g good deprived⟩

/-- ST I.14.11. Knowledge extends to individuals. -/
theorem knowledge_of_singulars_through_individuating_principles
    (E F : Type)
    (singular : E → Prop)
    (matter form : E → F)
    (produces knows : F → Prop)
    (knowsIndividual : E → Prop)
    (causality : ∀ x, singular x → produces (matter x) ∧ produces (form x))
    (intelligence : ∀ f, produces f → knows f)
    (individuation : ∀ x, knows (matter x) → knows (form x) → knowsIndividual x)
    : ∀ x, singular x → knowsIndividual x := fun x h => individuation x (intelligence (matter x) (causality x h).1) (intelligence (form x) (causality x h).2)

/-- ST I.14.12. An unbounded range of distinct possibles. -/
theorem no_finite_bound_to_distinct_known_possibles
    (E : Type)
    (itemAt : Nat → E)
    (possible known : E → Prop)
    (available : ∀ n, possible (itemAt n))
    (knowledge : ∀ x, possible x → known x)
    (distinct : ∀ n m, n < m → itemAt n ≠ itemAt m)
    : ∀ n, ∃ m, n < m ∧ known (itemAt m) ∧ itemAt n ≠ itemAt m := fun n => ⟨n + 1, Nat.lt_succ_self n, knowledge (itemAt (n+1)) (available (n+1)), distinct n (n+1) (Nat.lt_succ_self n)⟩

/-- ST I.14.13. Future contingents under two descriptions. -/
theorem future_contingent_known_in_its_presence
    (E T : Type)
    (actualAt eternallyPresent knownAsPresent : E → T → Prop)
    (contingentInCause : E → Prop)
    (eternity : ∀ x t, actualAt x t → eternallyPresent x t)
    (infallibility : ∀ x t, eternallyPresent x t → knownAsPresent x t)
    : ∀ x t, contingentInCause x → actualAt x t → contingentInCause x ∧ knownAsPresent x t := fun x t contingent actual => ⟨contingent, infallibility x t (eternity x t actual)⟩

/-- ST I.14.14. Propositions known without composition in God. -/
theorem knowledge_of_all_formable_propositions
    (E F : Type)
    (possibleStatement : E → Prop)
    (canForm : F → E → Prop)
    (inCreaturePower known : E → Prop)
    (formability : ∀ p, possibleStatement p → ∃ a, canForm a p)
    (power : ∀ a p, canForm a p → inCreaturePower p)
    (range : ∀ p, inCreaturePower p → known p)
    : ∀ p, possibleStatement p → known p := by
  intro p hp
  obtain ⟨a, forms⟩ := formability p hp
  exact range p (power a p forms)

/-- ST I.14.15. Invariance of divine knowledge. -/
theorem immutability_of_divine_knowledge
    (E : Type)
    (knowledge essence : E)
    (varies : E → Prop)
    (identity : knowledge = essence)
    (simplicity : ¬ varies essence)
    : ¬ varies knowledge := fun different => simplicity (identity ▸ different)

/-- ST I.14.16. Speculative and practical respects of knowledge. -/
theorem practical_knowledge_depends_on_a_productive_end
    (E : Type)
    (producible produced practicalAsToEnd purelySpeculative : E → Prop)
    (restriction : ∀ x, practicalAsToEnd x ↔ produced x)
    (beyondArt : ∀ x, ¬ producible x → purelySpeculative x)
    (effect : ∀ x, produced x → producible x)
    : (∀ x, producible x → ¬ produced x → ¬ practicalAsToEnd x) ∧ (∀ x, ¬ producible x → purelySpeculative x ∧ ¬ practicalAsToEnd x) := ⟨fun x _ h p => h ((restriction x).mp p), fun x h => ⟨beyondArt x h, fun p => h (effect x ((restriction x).mp p))⟩⟩

end Aquinas.Prima
