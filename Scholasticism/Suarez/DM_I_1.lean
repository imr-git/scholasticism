/-! Suárez, Disputationes metaphysicae I.1, especially §§2–7 and 21–26. -/

namespace Suarez

/-- The six opinions reviewed in I.1 and Suárez's answer in §26. -/
inductive Proposal where
  | includingBeingsOfReason
  | includingMereAggregates
  | godAlone
  | immaterialSubstance
  | categorizedBeing
  | substance
  | realBeing

/-- A topic is considered under a description. In particular, a mere aggregate
    is taken precisely as a heap, as specified in I.1 §5. -/
structure SubjectMatter (Topic : Type u) where
  direct : Topic → Prop
  realBeing : Topic → Prop
  beingOfReason : Topic → Prop
  mereAggregate : Topic → Prop
  substance : Topic → Prop
  immaterial : Topic → Prop
  inCategory : Topic → Prop
  god : Topic

variable {Topic : Type u}

@[simp] abbrev SubjectMatter.inScope (s : SubjectMatter Topic) := s.direct
@[simp] abbrev SubjectMatter.isThoughtConstruct (s : SubjectMatter Topic) := s.beingOfReason

def SubjectMatter.covers (s : SubjectMatter Topic) : Proposal → Topic → Prop
  | .includingBeingsOfReason, x => (s.realBeing x ∨ s.mereAggregate x) ∨ s.isThoughtConstruct x
  | .includingMereAggregates, x => s.realBeing x ∨ s.mereAggregate x
  | .godAlone, x => x = s.god
  | .immaterialSubstance, x => s.substance x ∧ s.immaterial x
  | .categorizedBeing, x => s.inCategory x
  | .substance, x => s.substance x
  | .realBeing, x => s.realBeing x

/-- Extensional adequacy with respect to what metaphysics treats directly. -/
def Adequate (direct proposed : Topic → Prop) : Prop :=
  ∀ x, proposed x ↔ direct x

/-- The cases used to test the rival proposals. A particular feature supplies
    a topic in scope that is outside the class of substances (§§23–25). -/
structure ScopeTests (s : SubjectMatter Topic) : Prop where
  god_direct : s.inScope s.god
  god_substance : s.substance s.god
  god_outside_categories : ¬ s.inCategory s.god
  real_accident : ∃ x, s.inScope x ∧ ¬ s.substance x
  mere_aggregate : ∃ x, s.mereAggregate x ∧ ¬ s.inScope x

/-- The additional example of an excluded object of thought belongs to Suárez's presentation.
    The excluded aggregate already refutes both of the two broadest proposals. -/
structure ScopeEvidence (s : SubjectMatter Topic) : Prop where
  god_direct : s.inScope s.god
  god_substance : s.substance s.god
  god_outside_categories : ¬ s.inCategory s.god
  real_accident : ∃ x, s.inScope x ∧ ¬ s.substance x
  being_of_reason : ∃ x, s.isThoughtConstruct x ∧ ¬ s.inScope x
  mere_aggregate : ∃ x, s.mereAggregate x ∧ ¬ s.inScope x

def ScopeEvidence.toScopeTests {s : SubjectMatter Topic} (e : ScopeEvidence s) : ScopeTests s :=
  ⟨e.god_direct, e.god_substance, e.god_outside_categories, e.real_accident, e.mere_aggregate⟩

instance {s : SubjectMatter Topic} : Coe (ScopeEvidence s) (ScopeTests s) :=
  ⟨ScopeEvidence.toScopeTests⟩

variable {s : SubjectMatter Topic}

theorem only_real_being_of_tests (e : ScopeTests s) (p : Proposal)
    (h : Adequate s.inScope (s.covers p)) : p = .realBeing := by
  obtain ⟨feature, direct, outsideSubstance⟩ := e.real_accident
  cases p with
  | includingBeingsOfReason =>
    obtain ⟨x, heap, outside⟩ := e.mere_aggregate
    exact (outside ((h x).mp (Or.inl (Or.inr heap)))).elim
  | includingMereAggregates =>
    obtain ⟨x, aggregate, outside⟩ := e.mere_aggregate
    exact (outside ((h x).mp (Or.inr aggregate))).elim
  | godAlone =>
    have eqGod : feature = s.god := (h feature).mpr direct
    exact (outsideSubstance (eqGod ▸ e.god_substance)).elim
  | immaterialSubstance =>
    exact (outsideSubstance ((h feature).mpr direct).1).elim
  | categorizedBeing =>
    exact (e.god_outside_categories ((h s.god).mpr e.god_direct)).elim
  | substance =>
    exact (outsideSubstance ((h feature).mpr direct)).elim
  | realBeing => rfl

theorem only_real_being (e : ScopeEvidence s) (p : Proposal)
    (h : Adequate s.inScope (s.covers p)) : p = .realBeing :=
  only_real_being_of_tests e.toScopeTests p h

/-- I.1 §26, with the premise that some proposal in the catalogue is adequate. -/
theorem real_being_adequate_of_tests (e : ScopeTests s)
    (catalogue : ∃ p, Adequate s.inScope (s.covers p)) :
    Adequate s.inScope s.realBeing := by
  obtain ⟨p, hp⟩ := catalogue
  cases only_real_being_of_tests e p hp
  exact hp

theorem real_being_adequate (e : ScopeEvidence s)
    (catalogue : ∃ p, Adequate s.inScope (s.covers p)) :
    Adequate s.inScope s.realBeing := real_being_adequate_of_tests e.toScopeTests catalogue

end Suarez
