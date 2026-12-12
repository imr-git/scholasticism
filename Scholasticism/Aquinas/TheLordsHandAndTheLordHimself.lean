import Scholasticism.Aquinas.ConcretePredication

namespace Aquinas.TheLordsHandAndTheLordHimself

/-- III.16.3 co., s.c. A servant can receive a title from the Lord.
The eternal subject qualified by the demonstrative is himself Lord,
which excludes a title held merely by participation. -/
theorem the_servant_and_the_lord_cannot_both_be_identified_by_a_merely_borrowed_title
    {P : Type} (man son servant : P) (lord borrowed : P → Prop)
    (same : man = son) (essential : lord son) (limited : ∀ p, borrowed p → ¬ lord p)
    (participation : borrowed servant) :
    (lord man ∧ ¬ borrowed man) ∧ servant ≠ man ∧ ¬ (∀ p, lord p → borrowed p) := by
  have who := Aquinas.ConcretePredication.essential_lordship_excludes_a_merely_participated_title
    man son lord borrowed same essential limited
  exact ⟨who, fun h => who.2 (h ▸ participation), fun all => who.2 (all man who.1)⟩

/-- III.16.3 arg. 1, ad 1. Earlier use is consistent with subsequent
editorial withdrawal and a possible qualified defense. A defensible
reading does not suffice for the author's final recommendation. -/
theorem augustines_earlier_usage_and_later_withdrawal_can_admit_a_qualified_defense (earlierRecommendation : Bool) :
    let usedInEarlierWork := True
    let recommends := fun stage : Bool => stage = false ∧ earlierRecommendation = true
    let defensibleWhenQualified := True
    usedInEarlierWork ∧ ¬ recommends true ∧ defensibleWhenQualified ∧
    ¬ (defensibleWhenQualified → recommends true) := by cases earlierRecommendation <;> decide

/-- III.16.3 arg. 2, ad 2. Assuming a nature is a directed relation.
The order in which the subject already subsisted in its divine nature
and came to subsist in humanity excludes the converse assumption. -/
theorem assuming_humanity_does_not_reverse_into_a_created_hypostasis_assuming_deity
    {P N : Type} (son : P) (human divine : N) (has : P → N → Bool → Prop) (assumes : P → N → Prop)
    (eternal : ∀ t, has son divine t) (newHuman : assumes son human)
    (change : ∀ p n, assumes p n → ¬ has p n false ∧ has p n true) :
    (has son divine false ∧ ¬ has son human false ∧ has son human true) ∧
    ¬ assumes son divine ∧ divine ≠ human := by
  have h := change son human newHuman
  exact ⟨⟨eternal false, h⟩, fun converse => (change son divine converse).1 (eternal false),
    fun same => h.1 (same ▸ eternal false)⟩

/-- III.16.3 arg. 3, ad 3. Compare a divine person, the Lord's hand
and the Lord's Passion. Identical derivational morphology does not force
the resulting adjectives to have the same idiom of predication. -/
inductive Referent where | word | hand | passion deriving DecidableEq
def isLord : Referent → Bool | .word => true | _ => false
def calledDominicum : Referent → Bool | .word => false | _ => true

theorem a_divine_person_and_the_lords_hand_exhibit_distinct_uses_of_derived_adjectives
    (calledDivine : Referent → Bool) (divineWord : calledDivine .word = true) :
    (isLord .word = true ∧ calledDivine .word = true ∧ calledDominicum .word = false) ∧
    (calledDominicum .hand = true ∧ calledDominicum .passion = true) ∧
    ¬ (∀ p, calledDominicum p = true → isLord p = true) := by
  refine ⟨⟨rfl, divineWord, rfl⟩, by decide, ?_⟩
  intro all
  have impossible := all .hand rfl
  contradiction

end Aquinas.TheLordsHandAndTheLordHimself
