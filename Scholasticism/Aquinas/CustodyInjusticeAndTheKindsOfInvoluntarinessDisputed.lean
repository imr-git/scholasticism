import Scholasticism.Aquinas.CreationStewardshipAndCommonUseDisputed

namespace Aquinas.CustodyInjusticeAndTheKindsOfInvoluntarinessDisputed

/-- II-II.66.3, arg. 1. The objection reads Isaiah 3 on the open profession of sin. It infers exclusion from the definition only by treating the feature in this case as an incidental mitigation. -/
theorem the_appeal_to_isaiah_supposes_that_a_mitigating_circumstance_cannot_supply_a_specific_difference
    {F : Type}
    (merelyMitigating definesKind : F → Prop)
    (feature : F)
    (concession : merelyMitigating feature)
    (difference : ∀ f, merelyMitigating f → ¬ definesKind f) :
    ¬ definesKind feature := difference feature concession

/-- II-II.66.3, arg. 2. Ambrose compares withholding while able and in abundance with taking property. The objection uses the comparison to challenge a definition limited to acquisition. -/
theorem ambroses_comparison_gives_refusal_of_surplus_to_the_needy_a_comparable_moral_weight
    {A : Type}
    (weight : A → Nat)
    (acquisition retention : A)
    (ambrose : weight acquisition ≤ weight retention)
    (realWrong : 0 < weight acquisition) :
    0 < weight retention := Nat.lt_of_lt_of_le realWrong ambrose

/-- II-II.66.3, arg. 3. The objection treats the depositors’ title as decisive while Aquinas later distinguishes custody. Its counterexample concerns an item one owns while another holds it. -/
theorem title_of_the_depositor_supplies_the_objections_counterexample_to_an_undifferentiated_alienness
    {P G : Type}
    (holds title : P → G → Prop)
    (depositor custodian : P)
    (deposit : G)
    (ownership : title depositor deposit)
    (custody : holds custodian deposit)
    (distinctPersons : depositor ≠ custodian) :
    ∃ p q g, p ≠ q ∧ title p g ∧ holds q g := ⟨depositor, custodian, deposit, distinctPersons, ownership, custody⟩

/-- II-II.66.3, s. c.. The contrary cites Isidore’s derivation of fur from furvum. The proof records the lexical association through his gloss as attributed evidence. -/
theorem isidores_etymological_gloss_is_an_authority_for_a_linguistic_association
    {W : Type}
    (glosses associates : W → W → Prop)
    (word gloss : W)
    (isidore : glosses word gloss)
    (reading : ∀ x y, glosses x y → associates x y) :
    associates word gloss := reading word gloss isidore

/-- II-II.66.3, ad 1. Aquinas distinguishes a circumstance incident to an already specified wrong from a feature that partly constitutes the wrong’s species. The distinction is relative to the act being classified. -/
theorem a_feature_can_be_incidental_to_one_kind_of_wrong_and_part_of_anothers_definition
    {K F : Type}
    (constituent : K → F → Prop)
    (one another : K)
    (feature : F)
    (specificDifference : constituent one feature)
    (accidental : ¬ constituent another feature) :
    one ≠ another := fun h => accidental (h ▸ specificDifference)

/-- II-II.66.3, ad 2. Under either wrongful acquisition or wrongful retention the beneficiary is deprived of an owed good. The equivalence is limited to this description of harm. -/
theorem unjust_retention_and_unjust_acquisition_deprive_the_creditor_of_the_same_due
    {A G : Type}
    (denies : A → G → Prop)
    (harmful : A → Prop)
    (acquisition retention : A)
    (owed : G)
    (first : denies acquisition owed)
    (second : denies retention owed)
    (damage : ∀ a, denies a owed → harmful a) :
    harmful acquisition ∧ harmful retention := ⟨damage acquisition first, damage retention second⟩

/-- II-II.66.3, ad 3. The reply distinguishes ownership without qualification from the custodian’s charge, and from mere detention. Permission to hold a deposit does not identify the custodian with its rightful owner. -/
theorem a_depositors_ownership_and_a_custodians_charge_are_different_relations_to_the_same_good
    {P G : Type}
    (custodianOf ownerOf : G → P)
    (depositor keeper : P)
    (item : G)
    (title : ownerOf item = depositor)
    (custody : custodianOf item = keeper)
    (distinction : depositor ≠ keeper) :
    ownerOf item ≠ custodianOf item := fun h => distinction (title.symm.trans (h.trans custody))

/-- II-II.66.4, arg. 1. The objection relies on other wrongs whose species does not change with publicity. A distinction in injuries to justice can coexist with that observation. -/
theorem an_observation_about_other_kinds_of_wrongs_cannot_alone_classify_offenses_against_justice
    {K : Type}
    (unaffectedByPublicity : K → Prop)
    (otherKind injustice : K)
    (observation : unaffectedByPublicity otherKind)
    (exceptionCase : ¬ unaffectedByPublicity injustice) :
    unaffectedByPublicity otherKind ∧ ¬ (∀ k, unaffectedByPublicity k) := ⟨observation, fun h => exceptionCase (h injustice)⟩

/-- II-II.66.4, arg. 2. The objector uses common acquisition as the end of both wrongs. The proof explicitly supplies the supposition that the selected end determines species. -/
theorem a_shared_end_yields_a_shared_species_only_under_an_additional_classification_premise
    {A E K : Type}
    (remote : A → E)
    (species : A → K)
    (one other : A)
    (goal : remote one = remote other)
    (sufficiency : ∀ a b, remote a = remote b → species a = species b) :
    species one = species other := sufficiency one other goal

/-- II-II.66.4, arg. 3. The objection makes an analogy with the taking of a woman. In the case discussed the wrong is suffered by a particular person, whose consent is distinct from the knowledge of an observer. -/
theorem an_observers_awareness_does_not_settle_whether_the_affected_person_has_consented
    {P A : Type}
    (informed consents : P → A → Prop)
    (observer injured : P)
    (event : A)
    (observerUnaware : ¬ informed observer event)
    (absenceOfConsent : ¬ consents injured event) :
    ¬ (∀ p a, ¬ informed p a → consents injured a) := fun h => absenceOfConsent (h observer event observerUnaware)

/-- II-II.66.4, s. c.. The contrary invokes Aristotle’s Ethics V to distinguish the wrongs. The article’s earlier argument applies the distinction between grounds of involuntariness. -/
theorem aristotles_distinction_between_ignorance_and_compulsion_separates_the_two_moral_descriptions
    {A G : Type}
    (reasonForInvoluntary : A → G)
    (theft robbery : A)
    (ignorance compulsion : G)
    (one : reasonForInvoluntary theft = ignorance)
    (other : reasonForInvoluntary robbery = compulsion)
    (distinctGrounds : ignorance ≠ compulsion) :
    theft ≠ robbery := Aquinas.JusticeAndPossession.ignorance_and_compulsion_are_different_grounds_of_involuntariness reasonForInvoluntary theft robbery ignorance compulsion one other distinctGrounds

/-- II-II.66.4, ad 1. Aquinas restricts the classification principle to a wrong whose character of injustice depends on the affected person’s involuntariness. -/
theorem where_involuntariness_specifies_the_injury_a_difference_in_its_ground_can_distinguish_moral_species
    {A G K : Type}
    (ground : A → G)
    (species : A → K)
    (one other : A)
    (contrast : ground one ≠ ground other)
    (moralDependence : ∀ a b, species a = species b → ground a = ground b) :
    species one ≠ species other := fun h => contrast (moralDependence one other h)

/-- II-II.66.4, ad 2. A common remote end and distinct proximate ends. -/
theorem agreement_on_a_remote_end_leaves_the_proximate_ends_underdetermined :
    ∃ x y : Unit × Bool, x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x ≠ y := by
  refine ⟨((), false), ((), true), rfl, ?_, ?_⟩ <;> decide

/-- II-II.66.4, ad 3. The reply insists on the woman’s own standpoint. A third party’s lack of knowledge leaves her own lack of consent undisturbed. -/
theorem a_third_partys_ignorance_does_not_cancel_the_injury_suffered_by_the_person_affected
    {P A : Type}
    (aware consents : P → A → Prop)
    (woman observer : P)
    (event : A)
    (personalAwareness : aware woman event)
    (withoutConsent : ¬ consents woman event)
    (observerUnaware : ¬ aware observer event) :
    aware woman event ∧ ¬ consents woman event ∧ woman ≠ observer := ⟨personalAwareness, withoutConsent, fun h => observerUnaware (h ▸ personalAwareness)⟩

end Aquinas.CustodyInjusticeAndTheKindsOfInvoluntarinessDisputed
