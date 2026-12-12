/-! Disputation XXXIV.

What makes a nature the nature of an individual subject, and what makes that subject a person? The
Incarnation supplies Suárez with a theological test case for separating individuality, existence,
and personal subsistence.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXIV

/-- DM XXXIV.1, §§3–14. -/
theorem created_first_substance_and_person {α : Type u}
    (PrimaryCreatedSubstance SingularSubsistent Incommunicable IndividualSubsistingSubject Person
      Intellectual
      : α → Prop)
    (x : α)
    (individual_subsistence : PrimaryCreatedSubstance x ↔ SingularSubsistent x)
    (subject_cannot_be_shared : SingularSubsistent x → Incommunicable x)
    (complete_subject_criterion : IndividualSubsistingSubject x ↔ SingularSubsistent x ∧ Incommunicable x)
    (person_criterion : Person x ↔ IndividualSubsistingSubject x ∧ Intellectual x) :
    (PrimaryCreatedSubstance x ↔ IndividualSubsistingSubject x) ∧ (Person x ↔ PrimaryCreatedSubstance x ∧ Intellectual x) := by
  have equiv : PrimaryCreatedSubstance x ↔ IndividualSubsistingSubject x :=
    ⟨fun h => complete_subject_criterion.mpr ⟨individual_subsistence.mp h, subject_cannot_be_shared (individual_subsistence.mp h)⟩, fun h => individual_subsistence.mpr (complete_subject_criterion.mp h).1⟩
  exact ⟨equiv, ⟨fun h => ⟨equiv.mpr (person_criterion.mp h).1, (person_criterion.mp h).2⟩,
    fun h => person_criterion.mpr ⟨equiv.mp h.1, h.2⟩⟩⟩

/-- The four hypotheses in the pointwise argument of DM XXXIV.1. -/
inductive PersonhoodClause where
  | individualSubsistence
  | incommunicability
  | completeSubject
  | person
  deriving DecidableEq

def PersonhoodClause.holds {α : Type u} (clause : PersonhoodClause)
    (primary singular incommunicable subject person intellectual : α → Prop) (x : α) : Prop :=
  match clause with
  | .individualSubsistence => primary x ↔ singular x
  | .incommunicability => singular x → incommunicable x
  | .completeSubject => subject x ↔ singular x ∧ incommunicable x
  | .person => person x ↔ subject x ∧ intellectual x

/-- Each omission admits a one-object model satisfying the other three hypotheses in which
    the conjunction proved by `created_first_substance_and_person` is false. -/
theorem personhood_clauses_irredundant (omitted : PersonhoodClause) :
    ∃ primary singular incommunicable subject person intellectual : Unit → Prop,
      (∀ clause, clause.holds primary singular incommunicable subject person intellectual () ↔
        clause ≠ omitted) ∧
      ¬ ((primary () ↔ subject ()) ∧ (person () ↔ primary () ∧ intellectual ())) := by
  let primary : Unit → Prop := fun _ =>
    omitted = .individualSubsistence ∨ omitted = .incommunicability
  let singular : Unit → Prop := fun _ => omitted = .incommunicability
  let subject : Unit → Prop := fun _ => omitted = .completeSubject
  let person : Unit → Prop := fun _ => omitted = .person
  let empty : Unit → Prop := fun _ => False
  refine ⟨primary, singular, empty, subject, person, empty, ?_, ?_⟩
  · intro clause
    cases clause <;> cases omitted <;> simp [PersonhoodClause.holds, primary, singular, subject, person, empty]
  · cases omitted <;> simp [primary, subject, person, empty]

/-- DM XXXIV.2, §§5, 11–20. -/
theorem subsistence_adds_a_positive_determination {α : Type u}
    (NatureAt OwnSubsistenceAt ConstitutesSubsistenceOfNature : α → α → Prop)
    (PositiveConstitutingFeature : α → Prop)
    (n m w : α)
    (nature_present : NatureAt n w)
    (own_subsistence_absent : ¬ OwnSubsistenceAt m w)
    (identity_requires_coexistence : m = n → (NatureAt n w → OwnSubsistenceAt m w))
    (constitutes_subjecthood : ConstitutesSubsistenceOfNature m n)
    (positive_contribution : ∀ x y, ConstitutesSubsistenceOfNature x y → PositiveConstitutingFeature x) :
    m ≠ n ∧ PositiveConstitutingFeature m := by
  exact ⟨fun eq => own_subsistence_absent (identity_requires_coexistence eq nature_present), positive_contribution m n constitutes_subjecthood⟩

/-- DM XXXIV.3, §§6–10, 14–22. -/
theorem individuality_and_accidents_do_not_supply_personality {α : Type u}
    (SpiritualIndividual : α → Prop)
    (IndividuatedAt PersonallySustainedByAnotherAt HasOwnPersonalSubsistenceAt NonessentialFeatureOf
      PresupposesIndividualSubject ConstitutesIndividualSubject
      : α → α → Prop)
    (n w : α)
    (spiritual_nature : SpiritualIndividual n)
    (individual_identity : IndividuatedAt n w)
    (subsistence_in_another : PersonallySustainedByAnotherAt n w)
    (assumption_excludes_own_personhood : ∀ x v, PersonallySustainedByAnotherAt x v → ¬ HasOwnPersonalSubsistenceAt x v)
    (accident_requires_subject : ∀ a x, NonessentialFeatureOf a x → PresupposesIndividualSubject a x)
    (prior_subject_cannot_be_constituted : ∀ a x, PresupposesIndividualSubject a x → ¬ ConstitutesIndividualSubject a x) :
    (SpiritualIndividual n ∧ IndividuatedAt n w ∧ ¬ HasOwnPersonalSubsistenceAt n w) ∧ (∀ a, NonessentialFeatureOf a n → ¬ ConstitutesIndividualSubject a n) := by
  exact ⟨⟨spiritual_nature,individual_identity,assumption_excludes_own_personhood n w subsistence_in_another⟩, fun a ha => prior_subject_cannot_be_constituted a n (accident_requires_subject a n ha)⟩

/-- DM XXXIV.4, §§23–28, 32–40. -/
theorem subsistence_as_a_mode_of_existing {α : Type u}
    (PresentIn : α → α → Prop)
    (SubsistsInAnotherSubjectAt : α → α → α → Prop)
    (n m : α)
    (nature_can_remain : ∃ v, PresentIn n v ∧ ¬ PresentIn m v)
    (mode_requires_nature : ∀ v, PresentIn m v → PresentIn n v)
    (own_subsistence_excludes_external_bearer : ∀ v, PresentIn m v → (¬ (∃ s, SubsistsInAnotherSubjectAt n s v))) :
    m ≠ n ∧ (∀ v, PresentIn m v → PresentIn n v ∧ ¬ (∃ s, SubsistsInAnotherSubjectAt n s v)) := by
  obtain ⟨v, hn, hm⟩ := nature_can_remain
  exact ⟨fun eq => hm (eq ▸ hn), fun w hw => ⟨mode_requires_nature w hw, own_subsistence_excludes_external_bearer w hw⟩⟩

/-- DM XXXIV.5, §§6–9, 22–35, 50, 60–62. -/
theorem partial_subsistence_and_incommunicability {α : Type u}
    (IntegralPartOfSubsistence IntegralPartOfNature CompletesTheSubsistenceOf : α → α → Prop)
    (CompleteCreatedSubjecthood InheresInAnotherSubject : α → Prop)
    (s m p : α)
    (subsistence_follows_physical_parts : ∀ x y, IntegralPartOfSubsistence y x →
      (∃ n, IntegralPartOfNature n x ∧ CompletesTheSubsistenceOf y n))
    (spirit_lacks_parts : ∀ y, ¬ IntegralPartOfNature y s)
    (material_part : IntegralPartOfNature p m)
    (partial_subsistence : ∀ y, IntegralPartOfNature y m → (∃ z, IntegralPartOfSubsistence z m))
    (complete_subject_independent : ∀ x, CompleteCreatedSubjecthood x → ¬ InheresInAnotherSubject x) :
    (¬ (∃ z, IntegralPartOfSubsistence z s)) ∧ (∃ z, IntegralPartOfSubsistence z m) ∧ (CompleteCreatedSubjecthood m → ¬ InheresInAnotherSubject m) := by
  exact ⟨fun ⟨z,hz⟩ => (subsistence_follows_physical_parts s z hz).elim (fun n hn => spirit_lacks_parts n hn.1), partial_subsistence p material_part, complete_subject_independent m⟩

/-- DM XXXIV.5, §§22–35, 45–50. -/
theorem partial_modes_and_the_human_soul {α : Type u}
    (HasPartialSubsistence SubsistenceExcludesGivingFormToBody CanSubsistApart : α → Prop)
    (InformsBody BodilyFormDependsOnMatter : α → α → Prop)
    (s f m b : α)
    (partial_subsistence : HasPartialSubsistence s)
    (union_with_body : InformsBody s b)
    (exclusion_test : ∀ x y, SubsistenceExcludesGivingFormToBody x → HasPartialSubsistence x → ¬ InformsBody x y)
    (bodily_form_depends : BodilyFormDependsOnMatter f m)
    (dependence_excludes_separate_subsistence : ∀ x y, BodilyFormDependsOnMatter x y → ¬ CanSubsistApart x) :
    (¬ SubsistenceExcludesGivingFormToBody s) ∧ ¬ CanSubsistApart f := by
  exact ⟨fun excludes => exclusion_test s b excludes partial_subsistence union_with_body, dependence_excludes_separate_subsistence f m bodily_form_depends⟩

/-- DM XXXIV.6, §§2, 9–10, 20–23, 27–33. -/
theorem natural_result_and_divine_suspension {α : Type u}
    (CompleteNatureAt HasNoPreventingConditionAt SubsistenceAt CausedByGodAt : α → α → Prop)
    (NaturallyResultsFromAt DependsOnNatureAt : α → α → α → Prop)
    (n m : α)
    (unimpeded_result : ∀ w, CompleteNatureAt n w → HasNoPreventingConditionAt n w → NaturallyResultsFromAt m n w)
    (result_is_subsistence : ∀ w, NaturallyResultsFromAt m n w → SubsistenceAt m w)
    (origin_and_dependence : ∀ w, SubsistenceAt m w → DependsOnNatureAt m n w ∧ CausedByGodAt m w) :
    ∀ w, CompleteNatureAt n w → HasNoPreventingConditionAt n w → SubsistenceAt m w ∧ DependsOnNatureAt m n w ∧ CausedByGodAt m w := by
  intro w complete openWay
  have result := result_is_subsistence w (unimpeded_result w complete openWay)
  exact ⟨result, origin_and_dependence w result⟩

/-- DM XXXIV.6, §§27–33. -/
theorem the_two_efficiencies_have_different_principles {α : Type u}
    (DirectlyResultsFromNature : α → α → Prop)
    (a b n : α)
    (subsistence_arises_from_nature : DirectlyResultsFromNature b n)
    (nature_has_other_source : ¬ DirectlyResultsFromNature a n) :
    a ≠ b := by
  exact fun eq => nature_has_other_source (eq ▸ subsistence_arises_from_nature)

/-- DM XXXIV.6, §§25–30. -/
theorem no_complete_nature_without_any_termination {α : Type u}
    (CompleteNatureAt OwnSubsistenceAt : α → α → Prop)
    (SustainedByAt : α → α → α → Prop)
    (n w : α)
    (complete_nature : CompleteNatureAt n w)
    (alternatives : ∀ x t, CompleteNatureAt x t → OwnSubsistenceAt x t ∨ (∃ s, SustainedByAt x s t))
    (no_external_bearer : ¬ (∃ s, SustainedByAt n s w)) :
    OwnSubsistenceAt n w := by
  exact (alternatives n w complete_nature).elim id (fun h => (no_external_bearer h).elim)

/-- DM XXXIV.7, §§6–14, 17–22. -/
theorem the_supposit_acts_through_its_nature {α : Type u}
    (ActsThroughNature : α → α → α → Prop)
    (AttributedTo DirectSourceOfActivity : α → α → Prop)
    (HasPowerToProduceEffects : α → Prop)
    (s n m e : α)
    (subject_acts_through_nature : ActsThroughNature s n e)
    (attribution_and_source : ∀ x y z, ActsThroughNature x y z → AttributedTo z x ∧ DirectSourceOfActivity y z)
    (direct_source_requires_power : ∀ x, DirectSourceOfActivity x e → HasPowerToProduceEffects x)
    (mode_lacks_power : ¬ HasPowerToProduceEffects m) :
    (AttributedTo e s ∧ DirectSourceOfActivity n e) ∧ ¬ DirectSourceOfActivity m e := by
  exact ⟨attribution_and_source s n e subject_acts_through_nature, fun h => mode_lacks_power (direct_source_requires_power m h)⟩

/-- DM XXXIV.8, §§3–7, 9–14. -/
theorem concrete_and_abstract_in_second_substances {α : Type u}
    (AppliesToConcreteIndividual : α → α → Prop)
    (SignifiesAnUnspecifiedIndividual DesignatesOnlyTheNature ClassifiesWholeSubstances : α → Prop)
    (c a p : α)
    (concrete_predication : AppliesToConcreteIndividual c p)
    (concrete_term_includes_subject : ∀ t x, AppliesToConcreteIndividual t x → SignifiesAnUnspecifiedIndividual t)
    (abstract_term : DesignatesOnlyTheNature a)
    (abstraction_excludes_subject : ∀ t, DesignatesOnlyTheNature t → ¬ SignifiesAnUnspecifiedIndividual t)
    (classification_of_concrete_term : ∀ t x, AppliesToConcreteIndividual t x → ClassifiesWholeSubstances t) :
    c ≠ a ∧ ClassifiesWholeSubstances c := by
  exact ⟨fun eq => abstraction_excludes_subject a abstract_term (eq ▸ concrete_term_includes_subject c p concrete_predication), classification_of_concrete_term c p concrete_predication⟩

end Suarez.DMXXXIV
