import Scholasticism.Aquinas.TheSevenOfficesAndTheWisdomThatDirectsFear

namespace Aquinas.TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds

def giftAt (i : Fin 8) : Option MoralGifts.Gift :=
  match i.val with
  | 0 => some .fear
  | 1 => some .piety
  | 2 => some .knowledge
  | 3 => some .fortitude
  | 4 => some .counsel
  | 5 => some .understanding
  | 6 => some .wisdom
  | _ => none

def kingdomAt (i : Fin 8) : Prop := i = 0 ∨ i = 7

/-- I-II.68.6 ad 2. Jeremiah removes the need to exhort a neighbor to know the Lord by saying that all know him. The universal quantifier over persons leaves room for an object other than God that someone does not know. -/
theorem jeremiahs_common_knowledge_of_god_does_not_state_universal_knowledge_of_every_object
    : ∃ (knows : Bool → Bool → Prop) (lord other : Bool),
      (∀ p, knows p lord) ∧ lord ≠ other ∧ (∃ p, ¬ knows p other) ∧ ¬ (∀ p o, knows p o) := by
  refine ⟨fun _ o => o = true, true, false, fun _ => rfl, Bool.noConfusion, ⟨false, Bool.noConfusion⟩, ?_⟩
  exact fun all => Bool.noConfusion (all false false)

/-- I-II.68.7 s.c. Augustine distinguishes the seven correspondences and Matthew’s eighth beatitude returning to the kingdom. Equality of promised reward at two positions does not identify the positions or assign an eighth gift. -/
theorem the_kingdom_promised_at_both_ends_of_the_beatitudes_does_not_assign_an_eighth_gift
    : (∀ i : Fin 8, (giftAt i).isSome = true ↔ i.val < 7) ∧
      giftAt 0 = some .fear ∧ giftAt 6 = some .wisdom ∧ giftAt 7 = none ∧
      (kingdomAt 0 ∧ kingdomAt 7) ∧
      ¬ (∀ i j : Fin 8, kingdomAt i → kingdomAt j → giftAt i = giftAt j) := by
  refine ⟨by decide, rfl, rfl, rfl, ⟨Or.inl rfl, Or.inr rfl⟩, ?_⟩
  intro same
  exact Option.noConfusion (same 0 7 (Or.inl rfl) (Or.inr rfl))

/-- I-II.68.8 co. and ad 2, from I-II.68.4 ad 3. The three theological roots are required for following divine motion. If charity is absent, prior preparation under reason cannot by itself serve as the sufficient condition for an exercise under that motion. -/
theorem a_power_ready_for_divine_motion_cannot_supply_its_own_missing_principle_of_union
    {P : Type} (follows united faith hope charity prepared : P → Prop) (p : P)
    (contact : ∀ x, follows x → united x)
    (roots : ∀ x, united x → faith x ∧ hope x ∧ charity x)
    (ready : prepared p) (missing : ¬ charity p) :
    (prepared p ∧ ¬ follows p) ∧ ¬ (∀ x, prepared x → follows x) := by
  have dependency := TheSevenOfficesAndTheWisdomThatDirectsFear.the_union_presupposed_by_divine_motion_has_an_asymmetric_role
    follows united faith hope charity contact roots
  have excluded : ¬ follows p := fun h => missing (dependency.1 p h).2.2
  exact ⟨⟨ready, excluded⟩, fun rule => excluded (rule p ready)⟩

end Aquinas.TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds
