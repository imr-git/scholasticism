import Scholasticism.Aquinas.MoralDelight

namespace Aquinas.HoneyHonourAndThePleasureOfUnderstanding

/-- I–II.31.5 co. A completed act can itself be both a perfection
of the knower and an object of awareness. No difference in external
objects is needed for the two enjoyments Aquinas distinguishes. -/
theorem the_same_object_can_be_seen_and_understood_with_different_delight_in_the_acts
    {A G : Type} (sees understands : A) (object : A → G)
    (morePerfect betterKnown moreEnjoyed : A → A → Prop)
    (same : object sees = object understands)
    (perfection : morePerfect understands sees) (reflection : betterKnown understands sees)
    (measure : ∀ x y, morePerfect x y → betterKnown x y → moreEnjoyed x y)
    (strict : ∀ x, ¬ moreEnjoyed x x) :
    (∃ a, morePerfect a sees ∧ moreEnjoyed a sees) ∧
    (object sees = object understands ∧ sees ≠ understands) := by
  have witness := Aquinas.MoralDelight.intellectual_delight_in_its_own_operation
    morePerfect betterKnown moreEnjoyed understands sees perfection reflection measure
  exact ⟨witness, same, fun eq => strict _ (eq ▸ measure _ _ perfection reflection)⟩

/-- I–II.31.5 co. Augustine, On the Trinity XIV.14.19. The two
forced choices compare retaining the mind, eyesight and possessions.
These comparisons of what is dearer give no scale of bodily stimulation. -/
theorem retaining_understanding_outranks_retaining_wealth_through_the_intermediate_choice_of_sight
    {G : Type} (mind sight wealth : G) (prefers : G → G → Prop)
    (eyesBeforeRiches : prefers sight wealth) (mindBeforeEyes : prefers mind sight)
    (transitive : ∀ x y z, prefers x y → prefers y z → prefers x z)
    (strict : ∀ x, ¬ prefers x x) :
    prefers mind wealth ∧ mind ≠ sight ∧ sight ≠ wealth := by
  exact ⟨transitive _ _ _ mindBeforeEyes eyesBeforeRiches,
    fun eq => strict _ (eq ▸ mindBeforeEyes), fun eq => strict _ (eq ▸ eyesBeforeRiches)⟩

/-- I–II.31.5 co. The good, the recipient, and the union supply
independent reasons. The union is compared in intimacy, completeness
and firmness. The conditional states the comparison rule explicitly. -/
theorem the_three_reasons_for_a_better_union_supply_the_third_part_of_the_unqualified_comparison
    {A : Type} (spiritual bodily : A)
    (good recipient depth completion stability union delight : A → A → Prop)
    (betterGood : good spiritual bodily) (betterPower : recipient spiritual bodily)
    (essence : depth spiritual bodily) (whole : completion spiritual bodily)
    (lasting : stability spiritual bodily)
    (unionRule : ∀ a b, depth a b → completion a b → stability a b → union a b)
    (delightRule : ∀ a b, good a b → recipient a b → union a b → delight a b) :
    union spiritual bodily ∧ delight spiritual bodily := by
  have u := unionRule _ _ essence whole lasting
  exact ⟨u, delightRule _ _ betterGood betterPower u⟩

/-- I–II.31.5 arg. 1, co., ad 1. Access can restrict choice even
though an agent who can attain both prefers contemplation. The
three agents are a finite countermodel, not empirical frequencies. -/
theorem two_of_three_choosing_relief_does_not_set_the_order_of_unrestricted_preference :
    ∃ (canContemplate choosesRelief : Fin 3 → Prop) (worth : Bool → Nat),
      (∀ p, choosesRelief p ↔ ¬ canContemplate p) ∧
      choosesRelief 0 ∧ choosesRelief 1 ∧ ¬ choosesRelief 2 ∧ worth false < worth true := by
  refine ⟨fun p => p = 2, fun p => p ≠ 2, fun k => if k then 2 else 1, ?_⟩
  decide

/-- I–II.31.5 arg. 2, co., ad 2. A bodily pleasure may have the
greater sensible effect, with rankings reversed by the other measure.
An intellectual joy can also overflow into sense. -/
theorem a_greater_bodily_effect_is_compatible_with_less_intrinsic_worth_and_with_spiritual_overflow :
    ∃ effect worth : Bool → Nat, 0 < effect true ∧ effect true < effect false ∧ worth false < worth true := by
  exact ⟨fun k => if k then 1 else 2, fun k => if k then 2 else 1, by decide⟩

/-- I–II.31.5 arg. 3, ad 3. Regulation depends on a power's relation
to the rule of reason. An activity governed by that rule may require
restraint even though a more excellent activity conforms in itself. -/
theorem needing_the_bridle_of_reason_does_not_rank_a_pleasure_above_its_rule :
    ∃ (regulated conforming mustRestrain : Bool → Prop) (worth : Bool → Nat),
      (∀ a, mustRestrain a ↔ regulated a ∧ ¬ conforming a) ∧
      mustRestrain false ∧ conforming true ∧ ¬ mustRestrain true ∧ worth false < worth true := by
  refine ⟨fun k => k = false, fun k => k = true, fun k => k = false,
    fun k => if k then 2 else 1, ?_⟩
  decide

/-- I–II.31.5 s.c., co. The psalmist's preference for the divine
word over honey and the choice of honour over pleasure are witnesses
against universal bodily priority. Neither establishes uniform access. -/
theorem the_psalm_and_the_choice_of_honour_supply_counterexamples_to_universal_bodily_priority
    {G : Type} (word honey honour pleasure : G) (spiritual bodily : G → Prop)
    (preferred : G → G → Prop) (wordKind : spiritual word) (honourKind : spiritual honour)
    (honeyKind : bodily honey) (pleasureKind : bodily pleasure)
    (psalm : preferred word honey) (choice : preferred honour pleasure)
    (strict : ∀ a b, preferred a b → ¬ preferred b a) :
    (∃ g, spiritual g ∧ bodily honey ∧ preferred g honey) ∧
      (∃ g, spiritual g ∧ bodily pleasure ∧ preferred g pleasure) ∧
      ¬ (∀ b s, bodily b → spiritual s → preferred b s) :=
  ⟨⟨word, wordKind, honeyKind, psalm⟩, ⟨honour, honourKind, pleasureKind, choice⟩,
    fun bodilyFirst => strict _ _ psalm (bodilyFirst _ _ honeyKind wordKind)⟩

end Aquinas.HoneyHonourAndThePleasureOfUnderstanding
