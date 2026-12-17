import Scholasticism.Aquinas.Processions

namespace Aquinas.Prima

/-- ST I.29.1. A name for rational individuals. -/
theorem person_as_rational_individual_substance
    (E : Type)
    (hypostasis rational governsActs person : E → Prop)
    (agency : ∀ x, rational x → governsActs x)
    (dignity : ∀ x, hypostasis x → rational x → governsActs x → person x)
    : ∀ x, hypostasis x → rational x → person x ∧ governsActs x := fun x h r => ⟨dignity x h r (agency x r), agency x r⟩

/-- ST I.29.2. Substance, subsistence, hypostasis and person. -/
theorem person_adds_rationality_to_hypostasis
    (E : Type)
    (person hypostasis rational subsists : E → Prop)
    (definition : ∀ x, person x ↔ hypostasis x ∧ rational x)
    (substantial : ∀ x, hypostasis x → subsists x)
    : ∀ x, person x → subsists x ∧ hypostasis x ∧ rational x := fun x p => ⟨substantial x ((definition x).mp p).1, (definition x).mp p⟩

/-- ST I.29.3. Divine predication of person. -/
theorem person_applies_eminently_to_divine_subsistence
    (E : Type)
    (god : E)
    (independent intellectual perfectMode personal : E → Prop)
    (subsistence : independent god)
    (intellect : intellectual god)
    (eminence : ∀ x, independent x → intellectual x → perfectMode x)
    (attribution : ∀ x, perfectMode x → personal x)
    : perfectMode god ∧ personal god := by
  have mode := eminence god subsistence intellect
  exact ⟨mode, attribution god mode⟩

/-- ST I.29.4. A subsistent relation. -/
theorem divine_person_signifies_subsisting_relation
    (E F : Type)
    (personal subsistent : E → Prop)
    (constitutes : F → E → Prop)
    (relational : F → Prop)
    (supposit : ∀ p, personal p → subsistent p)
    (individuation : ∀ p, personal p → ∃ r, constitutes r p)
    (origin : ∀ r p, constitutes r p → relational r)
    : ∀ p, personal p → subsistent p ∧ ∃ r, relational r ∧ constitutes r p := by
  intro p h
  obtain ⟨r, d⟩ := individuation p h
  exact ⟨supposit p h, ⟨r, origin r p d, d⟩⟩

/-- ST I.30.1. A plurality of persons. -/
theorem plurality_of_subsisting_relations
    (E : Type)
    (father son : E)
    (opposes : E → E → Prop)
    (subsistentRelation personal : E → Prop)
    (opposition : opposes father son)
    (irrefl : ∀ p, ¬ opposes p p)
    (paternity : subsistentRelation father)
    (filiation : subsistentRelation son)
    (criterion : ∀ p, subsistentRelation p → personal p)
    : ∃ p q, personal p ∧ personal q ∧ p ≠ q := ⟨father, son, criterion father paternity, criterion son filiation, fun same => irrefl son (same ▸ opposition)⟩

/-- ST I.30.2. Why four relations yield three persons. -/
theorem three_persons_from_the_opposed_origins
    (E : Type)
    (father son spirit : E)
    (personal paternity filiation spirates proceeds : E → Prop)
    (partition : ∀ x, personal x → paternity x ∨ filiation x ∨ spirates x ∨ proceeds x)
    (first : ∀ x, paternity x → x = father)
    (second : ∀ x, filiation x → x = son)
    (common : ∀ x, spirates x → x = father ∨ x = son)
    (term : ∀ x, proceeds x → x = spirit)
    (persons : personal father ∧ personal son ∧ personal spirit)
    (opposed : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    : (personal father ∧ personal son ∧ personal spirit) ∧ (father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) ∧ (∀ x, personal x → x = father ∨ x = son ∨ x = spirit) := by
  refine ⟨persons, opposed, ?_⟩
  intro x h
  rcases partition x h with p | f | s | o
  · exact Or.inl (first x p)
  · exact Or.inr (Or.inl (second x f))
  · rcases common x s with l | r
    · exact Or.inl l
    · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr (term x o))

/-- ST I.30.3. Number without a quantitative accident. -/
theorem numerical_plurality_of_undivided_subjects
    (E : Type)
    (a b : E)
    (personal divided : E → Prop)
    (first : personal a)
    (second : personal b)
    (distinct : a ≠ b)
    (simplicity : ∀ p, personal p → ¬ divided p)
    : ∃ p q, p ≠ q ∧ ¬ divided p ∧ ¬ divided q := ⟨a, b, distinct, simplicity a first, simplicity b second⟩

/-- ST I.30.4. The common account of person. -/
theorem one_account_common_to_distinct_persons
    (E F : Type)
    (father son spirit : E)
    (divineEssence : F)
    (nature : E → F)
    (subsists : E → Prop)
    (sameNature : nature father = divineEssence ∧ nature son = divineEssence ∧ nature spirit = divineEssence)
    (hypostases : subsists father ∧ subsists son ∧ subsists spirit)
    : ∀ p, p = father ∨ p = son ∨ p = spirit → subsists p ∧ nature p = divineEssence := by
  intro p h
  rcases h with h | h | h
  · exact h ▸ ⟨hypostases.1, sameNature.1⟩
  · exact h ▸ ⟨hypostases.2.1, sameNature.2.1⟩
  · exact h ▸ ⟨hypostases.2.2, sameNature.2.2⟩

/-- ST I.31.1. The determinate signification of Trinity. -/
theorem trinity_adds_a_determinate_number_to_plurality
    (E : Type)
    (father son spirit : E)
    (person : E → Prop)
    (inhabitants : person father ∧ person son ∧ person spirit)
    (different : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    (exhausted : ∀ p, person p → p = father ∨ p = son ∨ p = spirit)
    : (∃ a b, person a ∧ person b ∧ a ≠ b) ∧ (∀ p, person p → p ≠ father → p ≠ son → p = spirit) := by
  refine ⟨⟨father, son, inhabitants.1, inhabitants.2.1, different.1⟩, ?_⟩
  intro p h nf ns
  rcases exhausted p h with f | s | t
  · exact (nf f).elim
  · exact (ns s).elim
  · exact t

/-- ST I.31.2. Another who, with no other nature. -/
theorem another_person_with_the_same_nature
    (E F : Type)
    (son father : E)
    (nature : E → F)
    (opposes : E → E → Prop)
    (origin : opposes son father)
    (distinction : ∀ x, ¬ opposes x x)
    (consubstantial : nature son = nature father)
    : son ≠ father ∧ ¬ nature son ≠ nature father := ⟨fun eq => distinction father (eq ▸ origin), fun split => split consubstantial⟩

/-- ST I.31.3. Exclusive predication of an essential name. -/
theorem alone_can_exclude_nondivine_subjects
    (E : Type)
    (god : E)
    (divine eternal : E → Prop)
    (uniqueness : ∀ x, eternal x → divine x)
    (eternity : eternal god)
    : eternal god ∧ (∀ x, ¬ divine x → ¬ eternal x) := ⟨eternity, fun x outside holds => outside (uniqueness x holds)⟩

/-- ST I.31.4. An exclusive term attached to a personal subject. -/
theorem father_alone_excludes_the_divine_son
    (E : Type)
    (son father : E)
    (divine : E → Prop)
    (consubstantial : divine son)
    (filial : son ≠ father)
    : ¬ (∀ x, divine x → x = father) := fun exclusion => filial (exclusion son consubstantial)

/-- ST I.32.1. Why the persons require revelation. -/
theorem natural_knowledge_reaches_common_causality
    (E : Type)
    (byEffects properToPerson shared : E → Prop)
    (route : ∀ t, byEffects t → shared t)
    (distinction : ∀ t, properToPerson t → ¬ shared t)
    : ∀ t, properToPerson t → ¬ byEffects t := fun t property inference => distinction t property (route t inference)

/-- ST I.32.2. Several notions may disclose one person. -/
theorem distinct_notions_of_a_single_person
    (E F : Type)
    (father : E)
    (begetting spirating : F)
    (knownBy : E → F → Prop)
    (termOf : F → E)
    (son spirit : E)
    (generates : knownBy father begetting)
    (breathes : knownBy father spirating)
    (filial : termOf begetting = son)
    (spiritual : termOf spirating = spirit)
    (different : son ≠ spirit)
    : knownBy father begetting ∧ knownBy father spirating ∧ begetting ≠ spirating := ⟨generates, breathes, fun id => different (filial.symm.trans ((congrArg termOf id).trans spiritual))⟩

/-- ST I.32.3. Distinguishing the five notions. -/
theorem notions_shared_and_person_constituting
    (E F : Type)
    (father son : E)
    (spiration paternity : F)
    (belongs : F → E → Prop)
    (proper : F → Prop)
    (shared : belongs spiration father ∧ belongs spiration son)
    (different : father ≠ son)
    (exclusivity : ∀ n, proper n ↔ (∀ x y, belongs n x → belongs n y → x = y))
    (paternal : ∀ x, belongs paternity x → x = father)
    : ¬ proper spiration ∧ proper paternity := by
  constructor
  · intro single
    exact different (((exclusivity spiration).mp single) father son shared.1 shared.2)
  · apply (exclusivity paternity).mpr
    intro x y hx hy
    exact (paternal x hx).trans (paternal y hy).symm

/-- ST I.32.4. Disagreement about the notions. -/
theorem recognized_consequences_for_revealed_faith
    (E : Type)
    (holds received : E → Prop)
    (acceptsConsequence against : E → E → Prop)
    (commitment : ∀ p q, holds p → acceptsConsequence p q → holds q)
    : ∀ p q, holds p → acceptsConsequence p q → (∃ d, received d ∧ against q d) → ∃ d, holds q ∧ received d ∧ against q d := by
  intro p q opinion recognizes contradicts
  obtain ⟨d, revealed, opposes⟩ := contradicts
  exact ⟨d, commitment p q opinion recognizes, revealed, opposes⟩

end Aquinas.Prima
