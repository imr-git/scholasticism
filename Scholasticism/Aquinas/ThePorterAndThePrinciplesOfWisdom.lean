import Scholasticism.Aquinas.MoralVirtueComparisons

namespace Aquinas.ThePorterAndThePrinciplesOfWisdom

/-- I-II.66.5 arg. 1 and ad 1. Civic prudence arranges study, and wisdom
judges its own subject. The two offices can concern the same study while
giving contrary directions of authority. -/
theorem directing_access_to_a_study_does_not_settle_its_judgments :
    ∃ (directsAccess judgesObject : Bool → Bool → Prop),
      directsAccess false true ∧ judgesObject true false ∧ ¬ judgesObject false true :=
  ⟨fun a b => a = false ∧ b = true,fun a b => a = true ∧ b = false,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

/-- I-II.66.5 co. The order of causes supplies a distinct comparative
judgment in each subordinate field. Highest-cause knowledge is universal
in scope through resolution to causes, not by taking each field's place. -/
theorem the_highest_cause_supplies_a_rule_of_judgment_in_every_subordinate_field
    {H C : Type} (objectOf : H → C) (higher : C → C → Prop)
    (judges : H → H → Prop) (subordinate : H → Prop) (wisdom : H)
    (highest : ∀ h, subordinate h → higher (objectOf wisdom) (objectOf h))
    (causal : ∀ a b, higher (objectOf a) (objectOf b) → judges a b) :
    ∀ h, subordinate h → judges wisdom h := by
  intro h field
  exact MoralVirtueComparisons.wisdom_judges_by_the_highest_cause
    objectOf higher judges wisdom h (highest h field) causal

/-- I-II.66.5 arg. 2 and ad 2. A way of attaining the end and present
participation in its object are distinct. Imperfect contemplation allows a
beginning of beatitude without fulfilling the stated condition of perfection. -/
theorem present_wisdom_can_begin_the_end_while_prudence_directs_the_means
    {A : Type} (takesEnd participates complete fullHappiness ordersMeans : A → Prop)
    (contemplation prudence : A) (endKnown : takesEnd contemplation)
    (begins : ∀ a, takesEnd a → participates a)
    (requires : ∀ a, fullHappiness a → complete a) (wayfarer : ¬ complete contemplation)
    (guides : ordersMeans prudence) :
    (participates contemplation ∧ ¬ fullHappiness contemplation) ∧ ordersMeans prudence :=
  ⟨⟨begins _ endKnown,fun h => wayfarer (requires _ h)⟩,guides⟩

/-- I-II.66.5 arg. 3 and ad 3. The priority of a nobler object and the
priority of certainty within an equal subject matter are different comparisons.
The numbers only witness the order and do not measure divine excellence. -/
def knowledgePreferred (higherObject certainty : Nat) (otherObject otherCertainty : Nat) : Prop :=
  otherObject < higherObject ∨ (otherObject = higherObject ∧ otherCertainty < certainty)

theorem higher_subjects_and_equal_subjects_require_two_distinct_comparisons :
    (∀ subject more less, knowledgePreferred subject more subject less ↔ less < more) ∧
    (∀ high low less more, low < high → knowledgePreferred high less low more) ∧
    (knowledgePreferred 2 1 1 3 ∧ ¬ knowledgePreferred 1 3 2 1) := by
  constructor
  · intro subject more less
    simp [knowledgePreferred]
  · exact ⟨fun _ _ _ _ h => Or.inl h, by simp [knowledgePreferred]⟩

/-- I-II.66.5 arg. 4 and ad 4. The proposition about a whole and a proper
part illustrates a first principle whose terms give the intellect its
starting point. Here wholes are finite sizes with a nonempty remainder. -/
theorem a_positive_remainder_exhibits_the_principle_that_the_whole_exceeds_its_proper_part
    (part remainder : Nat) (proper : 0 < remainder) :
    part < part + remainder ∧ ¬ (part + remainder ≤ part) := by
  have exceeds : part + 0 < part + remainder := Nat.add_lt_add_left proper part
  simp only [Nat.add_zero] at exceeds
  exact ⟨exceeds,Nat.not_le_of_lt exceeds⟩

/-- I-II.66.5 s.c., co., ad 4. Wisdom can use principles intellectually
grasped without demonstration and defend them from a denier by clarifying the
terms under which they are understood. No demonstration from an earlier
premise is required by the defense. -/
theorem grasp_of_terms_allows_wisdom_to_defend_a_principle_it_also_uses
    {C T P : Type} (highest : C) (termInDomainOfEffect : C → T → Prop)
    (understands : T → Prop) (termOf : P → T → Prop) (uses defends : P → Prop)
    (principle : P) (usesFirst : uses principle)
    (commonBeing : ∀ t, termOf principle t → termInDomainOfEffect highest t)
    (wisdom : ∀ t, termInDomainOfEffect highest t → understands t)
    (answerDenial : ∀ p, (∀ t, termOf p t → understands t) → defends p) :
    uses principle ∧ defends principle :=
  ⟨usesFirst,answerDenial principle (fun t ht => wisdom t (commonBeing t ht))⟩

/-- I-II.66.5 ad 1. The comparison is about the object proper to each
habit. The scale represents only the order of the objects. -/
theorem ranking_prudence_above_wisdom_would_make_its_human_object_at_least_as_high_as_every_object
    {O H : Type} (rank : O → Nat) (object : H → O) (above : H → H → Prop)
    (prudence wisdom : H) (human : O)
    (practical : object prudence = human) (highest : ∀ x, rank x ≤ rank (object wisdom))
    (byObject : ∀ a b, above a b → rank (object b) ≤ rank (object a)) :
    (above prudence wisdom → ∀ x, rank x ≤ rank human) ∧
    ((∃ x, rank human < rank x) → ¬ above prudence wisdom) := by
  have necessary (h : above prudence wisdom) (x : O) : rank x ≤ rank human :=
    practical ▸ Nat.le_trans (highest x) (byObject _ _ h)
  exact ⟨necessary, fun ⟨x, higher⟩ h => Nat.not_le_of_lt higher (necessary h x)⟩

end Aquinas.ThePorterAndThePrinciplesOfWisdom
