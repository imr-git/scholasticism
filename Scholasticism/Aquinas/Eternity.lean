import Scholasticism.Aquinas.Infinity

namespace Aquinas.Prima

/-- ST I.9.1. Immutability of pure act. -/
theorem pure_act_excludes_every_change
    (F : Type)
    (changes unrealized : F → Prop)
    (transition : ∀ f, changes f → unrealized f)
    (pure : ∀ f, ¬ unrealized f)
    : ¬ ∃ f, changes f := by
  intro alteration
  obtain ⟨f, h⟩ := alteration
  exact pure f (transition f h)

/-- ST I.9.2. Mutability through the power of another. -/
theorem creature_mutable_by_anothers_power
    (E : Type)
    (god : E)
    (created depends canBeWithdrawn : E → Prop)
    (division : ∀ x, x ≠ god → created x)
    (conservation : ∀ x, created x → depends x)
    (freedom : ∀ x, depends x → canBeWithdrawn x)
    (first : ¬ canBeWithdrawn god)
    : ∀ x, (¬ canBeWithdrawn x) ↔ x = god := by
  intro x
  constructor
  · intro h
    exact Classical.byContradiction (fun d => h (freedom x (conservation x (division x d))))
  · intro h
    exact h ▸ first

/-- ST I.10.1. Boundlessness and simultaneous possession. -/
theorem eternity_without_boundary_or_succession
    (E : Type)
    (enduring immutable begins ends successive : E → Prop)
    (beginChange : ∀ x, begins x → ¬ immutable x)
    (endChange : ∀ x, ends x → ¬ immutable x)
    (sequence : ∀ x, enduring x → successive x → ¬ immutable x)
    : ∀ x, enduring x → immutable x → (¬ begins x ∧ ¬ ends x) ∧ ¬ successive x := fun x life fixed => ⟨⟨fun h => beginChange x h fixed, fun h => endChange x h fixed⟩, fun h => sequence x life h fixed⟩

/-- ST I.10.2. God is his own eternity. -/
theorem divine_duration_is_its_own_eternity
    (E : Type)
    (god : E)
    (being duration : E → E)
    (fixed eternal : E → Prop)
    (unchanging : fixed god)
    (measure : ∀ x, fixed x → eternal x)
    (ownBeing : god = being god)
    (uniform : ∀ x, fixed x → being x = duration x)
    : eternal god ∧ god = duration god := ⟨measure god unchanging, ownBeing.trans (uniform god unchanging)⟩

/-- ST I.10.3. Eternity by essence and by participation. -/
theorem proper_eternity_and_participation
    (E : Type)
    (god : E)
    (properlyEternal entirelyImmutable fixedInSomeRespect participates : E → Prop)
    (criterion : ∀ x, properlyEternal x → entirelyImmutable x)
    (unique : ∀ x, entirelyImmutable x → x = god)
    (share : ∀ x, fixedInSomeRespect x → participates x)
    : (∀ x, properlyEternal x → x = god) ∧ (∀ x, fixedInSomeRespect x → participates x) := ⟨fun x h => unique x (criterion x h), share⟩

/-- ST I.10.4. Succession distinguishes time from eternity. -/
theorem succession_distinguishes_time_from_eternity
    (E : Type)
    (time eternity : E)
    (successive : E → Prop)
    (parts : successive time)
    (simultaneous : ¬ successive eternity)
    : time ≠ eternity := fun eq => simultaneous (eq ▸ parts)

/-- ST I.10.5. Aeviternity as an intermediate measure. -/
theorem aevum_between_time_and_eternity
    (E : Type)
    (time aevum eternity : E)
    (internal attendant : E → Prop)
    (temporal : internal time)
    (stable : ¬ internal aevum)
    (angelicActs : attendant aevum)
    (eternallyFixed : ¬ attendant eternity)
    : time ≠ aevum ∧ aevum ≠ eternity := ⟨fun same => stable (same ▸ temporal), fun same => eternallyFixed (same ▸ angelicActs)⟩

/-- ST I.10.6. One measure for aeviternal things. -/
theorem one_measure_of_aeviternal_beings
    (E : Type)
    (aeviternal first : E → Prop)
    (measuredBy : E → E → Prop)
    (hierarchy : ∃ f, first f)
    (unit : ∀ a b, first a → first b → a = b)
    (standard : ∀ f x, first f → aeviternal x → measuredBy x f)
    : ∃ f, (∀ x, aeviternal x → measuredBy x f) ∧ (∀ g, first g → g = f) := by
  obtain ⟨f, hf⟩ := hierarchy
  exact ⟨f, fun x h => standard f x hf h, fun g hg => unit g f hg hf⟩

/-- ST I.11.1. The one as undivided being. -/
theorem each_being_is_undivided
    (E : Type)
    (being simple composite united divided : E → Prop)
    (division : ∀ x, being x → simple x ∨ composite x)
    (simplicity : ∀ x, simple x → ¬ divided x)
    (whole : ∀ x, being x → composite x → united x)
    (union : ∀ x, united x → ¬ divided x)
    : ∀ x, being x → being x ∧ ¬ divided x := by
  intro x h
  refine ⟨h, ?_⟩
  cases division x h with
  | inl hs => exact simplicity x hs
  | inr hc => exact union x (whole x h hc)

/-- ST I.11.2. Two oppositions between one and many. -/
theorem unity_opposed_to_division
    (E : Type)
    (one many : E)
    (divided : E → Prop)
    (measures : E → E → Prop)
    (countedWith : E → E → Prop)
    (indivision : ¬ divided one)
    (plurality : divided many)
    (enumeration : countedWith many one)
    (measure : ∀ x u, countedWith x u → measures u x)
    : one ≠ many ∧ measures one many := ⟨fun eq => indivision (eq.symm ▸ plurality), measure many one enumeration⟩

/-- ST I.11.3. Uniqueness through fullness of perfection. -/
theorem uniqueness_by_fullness_of_perfection
    (E F : Type)
    (divine : E → Prop)
    (possesses : E → F → Prop)
    (fullness : ∀ x f, divine x → possesses x f)
    (distinguish : ∀ x y, divine x → divine y → x ≠ y → ∃ f, (possesses x f ∧ ¬ possesses y f) ∨ (possesses y f ∧ ¬ possesses x f))
    : ∀ x y, divine x → divine y → x = y := by
  intro x y hx hy
  apply Classical.byContradiction
  intro diff
  obtain ⟨f, difference⟩ := distinguish x y hx hy diff
  cases difference with
  | inl left => exact left.2 (fullness y f hy)
  | inr right => exact right.2 (fullness x f hx)

/-- ST I.11.4. Supreme unity. -/
theorem simplicity_and_unrestricted_act_ground_supreme_unity
    (E : Type)
    (god : E)
    (subsistent contracted actuallyDivided potentiallyDivisible : E → Prop)
    (ownAct : subsistent god)
    (restriction : ∀ x, contracted x → ¬ subsistent x)
    (simple : ¬ potentiallyDivisible god)
    (divisibility : ∀ x, actuallyDivided x → potentiallyDivisible x)
    : ¬ contracted god ∧ ¬ actuallyDivided god ∧ ¬ potentiallyDivisible god := ⟨fun h => restriction god h ownAct, fun h => simple (divisibility god h), simple⟩

end Aquinas.Prima
