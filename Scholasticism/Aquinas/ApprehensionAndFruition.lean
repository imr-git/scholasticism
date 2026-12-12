import Scholasticism.Aquinas.SenseAndBeatitude

namespace Aquinas.ApprehensionAndFruition

/-- I-II.3.4 arg. 1 and ad 1. Peace removes an obstacle before
    attainment and follows as repose once the end is possessed. The
    first role alone cannot identify peace with possession. -/
theorem peace_can_precede_attainment_as_freedom_from_obstacles_and_follow_it_as_repose {S : Type}
    (openWay attained rests : S → Prop) (before after : S)
    (cleared : openWay before) (stillSeeking : ¬ attained before)
    (possessed : attained after) (quiet : ∀ s, attained s → rests s) :
    (∃ s, openWay s ∧ ¬ attained s) ∧ rests after ∧ ¬ (∀ s, openWay s → attained s) :=
  ⟨⟨before, cleared, stillSeeking⟩, quiet _ possessed, fun all => stillSeeking (all _ cleared)⟩

/-- I-II.3.4 arg. 2 and ad 2. Vision presupposes the visible, as
    elicited willing presupposes an appetible object. Logical priority
    under the object description prevents identification with first object. -/
theorem the_first_object_of_a_power_cannot_be_its_elicited_act_under_the_order_of_objects {G : Type}
    (endGood : G) (elicited : G → Prop) (prior : G → G → Prop)
    (object : ∀ a, elicited a → ∃ x, prior x a) (first : ¬ ∃ x, prior x endGood) :
    ¬ elicited endGood := fun act => first (object _ act)

/-- I-II.3.4 arg. 3 and ad 3. The first mover in execution can have
    an apprehended end before its motion and a fruition after arrival.
    The commander analogy does not identify all three positions. -/
theorem appetitive_initiative_is_compatible_with_prior_apprehension_and_subsequent_fruition {E : Type}
    (apprehension desire acquisition joy : E) (before : E → E → Prop)
    (known : before apprehension desire) (pursuit : before desire acquisition) (rest : before acquisition joy)
    (trans : ∀ x y z, before x y → before y z → before x z) (strict : ∀ x, ¬ before x x) :
    before apprehension acquisition ∧ before desire joy ∧ acquisition ≠ joy :=
  ⟨trans _ _ _ known pursuit, trans _ _ _ pursuit rest, fun eq => strict joy (eq ▸ rest)⟩

/-- I-II.3.4 arg. 4 and ad 4. The order of moving and the order
    of attaining have different criteria. An object genuinely loved
    must already be known, even when love excels as mover. -/
theorem loves_priority_in_moving_and_knowledges_priority_in_attaining_can_coexist {P G : Type}
    (p : P) (god : G) (loves knows : P → G → Prop) (movesMore : Prop)
    (charity : loves p god) (augustine : ∀ x g, loves x g → knows x g) (eminence : movesMore) :
    movesMore ∧ knows p god ∧ ¬ (loves p god ∧ ¬ knows p god) :=
  ⟨eminence, augustine _ _ charity, fun h => h.2 (augustine _ _ h.1)⟩

/-- I-II.3.4 arg. 5 and ad 5. A rightly ordered will can tend to a
    good that is still absent. This separates disposition or approach
    from Augustine's requirement of having what one wills. -/
theorem a_rightly_willed_but_absent_good_distinguishes_approach_from_attainment {P G : Type}
    (p : P) (wanted : G) (wills possesses : P → G → Prop) (right happy : P → Prop)
    (ordered : right p) (inclination : wills p wanted) (absent : ¬ possesses p wanted)
    (fulfillment : ∀ x g, happy x → wills x g → possesses x g) :
    right p ∧ ¬ happy p ∧ ¬ (∀ x, right x → happy x) := by
  have incomplete := fun h => absent (fulfillment _ _ h inclination)
  exact ⟨ordered, incomplete, fun sufficient => incomplete (sufficient _ ordered)⟩

/-- I-II.3.4 s.c. John 17 gives cognition its role in the eternal
    life named as end by Romans 6. The identification with the last
    end and the intellectual character of knowing are explicit premises. -/
theorem johns_account_of_life_and_the_identification_of_the_end_require_intellectual_knowledge {P : Type}
    (eternal knows attained intellectual : P → Prop) (p : P)
    (life : ∀ x, attained x → eternal x) (john : ∀ x, eternal x → knows x)
    (faculty : ∀ x, knows x → intellectual x) (endReached : attained p) :
    knows p ∧ intellectual p :=
  ⟨john _ (life _ endReached), faculty _ (john _ (life _ endReached))⟩

/-- I-II.3.4 co. Wanting money while it is absent refutes the
    sufficiency of wanting it for possessing it. The apprehending
    act brings it into one's possession, and joy follows. -/
theorem the_example_of_money_supplies_a_counterexample_to_acquisition_by_desire_alone {S : Type}
    (start finish : S) (desires holds rejoices : S → Prop)
    (wish : desires start) (lack : ¬ holds start) (grasp : holds finish)
    (delight : rejoices finish) (presupposes : ∀ s, rejoices s → holds s) :
    ¬ (∀ s, desires s → holds s) ∧ ¬ rejoices start ∧ holds finish ∧ rejoices finish :=
  ⟨fun all => lack (all _ wish), fun h => lack (presupposes _ h), grasp, delight⟩

/-- I-II.3.4 co. Desire fails to bring its absent object into presence.
    Delight presupposes presence. The prior distinction of joy and
    possession keeps the consequent as a genuine perfection of will. -/
theorem intellectual_acquisition_and_consequent_joy_have_distinct_formal_roles {A : Type}
    (act joy : A) (intellectual desire delight brings presupposes : A → Prop)
    (follows : A → A → Prop) (division : intellectual act ∨ desire act ∨ delight act)
    (absent : ∀ x, desire x → ¬ brings x) (enjoyment : ∀ x, delight x → presupposes x)
    (prior : ∀ x, presupposes x → ¬ brings x) (attains : brings act)
    (result : follows joy act) (asymmetry : ∀ x y, follows x y → ¬ follows y x) :
    intellectual act ∧ joy ≠ act :=
  ⟨Aquinas.MoralAttainment.attainment_precedes_delight intellectual desire delight brings presupposes
     act division absent enjoyment prior attains,
   Aquinas.MoralCandidates.delight_follows_possession follows joy act result asymmetry⟩

/-- I-II.3.4 arg. 4 and ad 4. Two strict rankings of the same
    operations exhibit why superiority in moving, ascribed to charity,
    is insufficient to infer superiority in acquisition. -/
theorem the_same_two_operations_can_have_opposite_ranks_in_moving_and_attaining :
    ∃ love knowledge : Bool, ∃ movesFirst attainsFirst : Bool → Bool → Prop,
      movesFirst love knowledge ∧ attainsFirst knowledge love ∧
      (∀ x y, movesFirst x y → ¬ movesFirst y x) ∧
      (∀ x y, attainsFirst x y → ¬ attainsFirst y x) ∧ ¬ attainsFirst love knowledge := by
  refine ⟨true, false, fun x y => x = true ∧ y = false, fun x y => x = false ∧ y = true,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, by decide⟩
  · intro x y h rev
    exact Bool.noConfusion (h.1.symm.trans rev.2)
  · intro x y h rev
    exact Bool.noConfusion (h.1.symm.trans rev.2)

/-- I-II.3.4 ad 5. Alteration is classed under the quality at which
    it terminates. Analogously an inclination may be counted among goods
    that make one happy without being the final possession of its good. -/
theorem classification_from_a_terminus_can_include_an_inclination_short_of_possession {A G : Type}
    (movement : A) (good : G) (tends : A → G → Prop) (held : G → Prop)
    (reckoned : A → Prop) (perfective : G → Prop) (aim : tends movement good)
    (worthy : perfective good) (absent : ¬ held good)
    (fromTerm : ∀ a g, tends a g → perfective g → reckoned a) :
    reckoned movement ∧ ¬ (∀ a g, reckoned a → tends a g → held g) := by
  have counts := fromTerm _ _ aim worthy
  exact ⟨counts, fun all => absent (all _ _ counts aim)⟩

end Aquinas.ApprehensionAndFruition
