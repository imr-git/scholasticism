/-! Disputation XXXIII.

“Substance” can refer to an individual such as Socrates or to a kind such as human. Suárez asks what
exists in its own right and what can be predicated of an individual as a whole.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXIII

/-- DM XXXIII.1, §§3–10, 13–20, 23–27. -/
theorem two_respects_of_substantial_completeness {α : Type u}
    (GenusOrSpecies DesignatesAWholeIndividual DenotesAWholeInPredication SpecificDifference
      DesignatesOnlyAConstituent
      : α → Prop)
    (k d : α)
    (kind_term : GenusOrSpecies k)
    (kinds_designate_wholes : ∀ x, GenusOrSpecies x → DesignatesAWholeIndividual x)
    (whole_criterion : ∀ x, DesignatesAWholeIndividual x → DenotesAWholeInPredication x)
    (differentiating_feature : SpecificDifference d)
    (difference_is_partial : ∀ x, SpecificDifference x → DesignatesOnlyAConstituent x)
    (partiality_excludes_completeness : ∀ x, DesignatesOnlyAConstituent x → ¬ DenotesAWholeInPredication x) :
    DenotesAWholeInPredication k ∧ ¬ DenotesAWholeInPredication d := by
  exact ⟨whole_criterion k (kinds_designate_wholes k kind_term), partiality_excludes_completeness d (difference_is_partial d differentiating_feature)⟩

/-- DM XXXIII.1, §§6–15. -/
theorem completeness_of_nature_and_of_supposit {α : Type u}
    (CompleteAsANature NeedsAWayOfSubsisting AlreadyCompleteAsIndividualSubject : α → Prop)
    (n : α)
    (nature_complete : CompleteAsANature n)
    (still_needs_subsistence : NeedsAWayOfSubsisting n)
    (subsistence_condition : ∀ x, NeedsAWayOfSubsisting x → ¬ AlreadyCompleteAsIndividualSubject x) :
    ¬ (∀ x, CompleteAsANature x → AlreadyCompleteAsIndividualSubject x) := by
  exact fun all => subsistence_condition n still_needs_subsistence (all n nature_complete)

/-- DM XXXIII.2, §§11–20, 24–27. -/
theorem priority_of_singular_substances {α : Type u}
    (ImmediatelySubsists Singular SecondSubstance ActuallyRealized : α → Prop)
    (Instantiates : α → α → Prop)
    (k : α)
    (individuals_subsist : ∀ x, ImmediatelySubsists x → Singular x)
    (kinds_are_general : ∀ x, SecondSubstance x → ¬ Singular x)
    (substantial_kind : SecondSubstance k)
    (realization_requires_instance : ∀ x, SecondSubstance x → ActuallyRealized x → (∃ i, Singular i ∧ Instantiates i x)) :
    (¬ ImmediatelySubsists k) ∧ (ActuallyRealized k → (∃ i, Singular i ∧ Instantiates i k)) := by
  exact ⟨fun h => kinds_are_general k substantial_kind (individuals_subsist k h), realization_requires_instance k substantial_kind⟩

end Suarez.DMXXXIII
