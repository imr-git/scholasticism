import Scholasticism.Aquinas.RestitutionInstrumentalCausesAndTheBorrowersConsentDisputed
import Scholasticism.Aquinas.JusticeInActAndOmission

namespace Aquinas.EstablishingEqualityAndCrossingANegativePreceptDisputed

/-- II-II.79.1, arg. 1. The objection notes that every virtue does good and avoids evil. This scope alone cannot identify the special virtue of justice. -/
theorem the_objection_from_all_virtues_targets_good_and_evil_before_the_due_to_a_neighbor_is_specified
    {V : Type}
    (doesGood justice : V → Prop)
    (otherVirtue : V)
    (virtue : doesGood otherVirtue)
    (distinction : ¬ justice otherVirtue) :
    ¬ (∀ v, doesGood v → justice v) := fun h => distinction (h otherVirtue virtue)

/-- II-II.79.1, arg. 2. The objector reads the gloss as assigning merit only to doing good. Its inference against avoidance depends on treating the avoidance under discussion as a purely negative condition. -/
theorem the_psalm_gloss_objection_assumes_avoidance_is_only_the_absence_of_an_outward_wrong
    {A : Type}
    (absenceOnly merits partOfVirtue : A → Prop)
    (avoidance : A)
    (reading : absenceOnly avoidance)
    (pureNegation : ∀ a, absenceOnly a → ¬ merits a)
    (criterion : ∀ a, partOfVirtue a → merits a) :
    ¬ partOfVirtue avoidance := fun h => pureNegation avoidance reading (criterion avoidance h)

/-- II-II.79.1, arg. 3. The objection notes that doing the good entails avoiding its contrary. Inclusion does not by itself prove identity when an instance can meet one condition without meeting the other. -/
theorem the_objection_from_inclusion_needs_two_distinguishable_functions_to_be_mutually_exclusive
    {A : Type}
    (givesDue avoidsFurtherInjury : A → Prop)
    (inactiveCase : A)
    (implication : ∀ a, givesDue a → avoidsFurtherInjury a)
    (restrained : avoidsFurtherInjury inactiveCase)
    (outstandingDebt : ¬ givesDue inactiveCase) :
    (∀ a, givesDue a → avoidsFurtherInjury a) ∧ ¬ (∀ a, avoidsFurtherInjury a → givesDue a) := ⟨implication, fun h => outstandingDebt (h inactiveCase restrained)⟩

/-- II-II.79.1, s. c.. The contrary cites Augustine’s Correction and Grace. Satisfying the cited account requires the positive and negative dimensions together. -/
theorem augustines_twofold_description_assigns_both_positive_and_negative_requirements_to_legal_justice
    {A : Type}
    (legalJustice givesDue avoidsInjury : A → Prop)
    (act : A)
    (justice : legalJustice act)
    (augustine : ∀ a, legalJustice a → givesDue a ∧ avoidsInjury a) :
    givesDue act ∧ avoidsInjury act := augustine act justice

/-- II-II.79.1, ad 1. Aquinas distinguishes giving the due from refraining from subsequent injury. The earlier state-indexed account proves equality across repair and preservation. -/
theorem establishing_an_equality_and_preserving_it_apply_at_different_points_in_a_just_relation
    {S : Type}
    (repaired preserved balanced : S → Prop)
    (presentState nextState : S)
    (restoration : repaired presentState)
    (equality : ∀ s, repaired s → balanced s)
    (care : preserved nextState)
    (continuity : balanced presentState → preserved nextState → balanced nextState) :
    balanced presentState ∧ balanced nextState := Aquinas.JusticeInActAndOmission.establishing_and_preserving_an_equality_are_complementary_offices repaired preserved balanced presentState nextState restoration equality care continuity

/-- II-II.79.1, ad 2. The reply distinguishes a willing refusal of injury, especially under pressure, from the absence of an act in someone never confronted with the choice. -/
theorem the_willed_rejection_of_a_wrong_and_bare_nonoccurrence_are_not_equivalent
    {A : Type}
    (noInjury repudiatesWrong : A → Prop)
    (indifferent resistance : A)
    (absence : noInjury indifferent)
    (noChoice : ¬ repudiatesWrong indifferent)
    (virtuousRefusal : repudiatesWrong resistance) :
    (∃ a, repudiatesWrong a) ∧ ¬ (∀ a, noInjury a → repudiatesWrong a) := ⟨⟨resistance, virtuousRefusal⟩, fun h => noChoice (h indifferent absence)⟩

/-- II-II.79.1, ad 3. Aquinas treats avoidance as a material condition of the fuller giving of what is due. A necessary condition need not suffice for that completion. -/
theorem a_necessary_condition_of_the_complete_act_can_be_distinguished_from_what_completes_it
    {A : Type}
    (completeAct avoidsWrong : A → Prop)
    (incompleteCase : A)
    (necessary : ∀ a, completeAct a → avoidsWrong a)
    (conditionPresent : avoidsWrong incompleteCase)
    (incompletion : ¬ completeAct incompleteCase) :
    (∀ a, completeAct a → avoidsWrong a) ∧ ¬ (∀ a, avoidsWrong a → completeAct a) := ⟨necessary, fun h => incompletion (h incompleteCase conditionPresent)⟩

/-- II-II.79.2, arg. 1. The objection reads Ambrose’s definition of sin as transgression of divine law. A strict species cannot exhaust its genus where another species also has an instance. -/
theorem ambroses_general_definition_uses_transgression_at_the_level_of_a_common_description
    {A : Type}
    (sin strictTransgression : A → Prop)
    (otherCase : A)
    (withinGenus : sin otherCase)
    (absentDifference : ¬ strictTransgression otherCase) :
    ¬ (∀ a, sin a → strictTransgression a) := fun h => absentDifference (h otherCase withinGenus)

/-- II-II.79.2, arg. 2. The objector contrasts violating nature or custom with Augustine’s definition in terms of divine law. Exceeding the genus requires a case that actually lies outside it. -/
theorem the_objection_about_custom_needs_an_example_of_a_binding_custom_outside_the_relevant_scope_of_law
    {A : Type}
    (violatesCustom violatesDivineLaw : A → Prop)
    (allegedCase : A)
    (custom : violatesCustom allegedCase)
    (external : ¬ violatesDivineLaw allegedCase) :
    ¬ (∀ a, violatesCustom a → violatesDivineLaw a) := fun h => external (h allegedCase custom)

/-- II-II.79.2, arg. 3. The objection lists the capital vices and acts of heart, word and deed. Sharing a description as transgression would not alone identify one of these material classes with another. -/
theorem one_formal_description_can_apply_across_several_otherwise_distinct_material_classes
    {A K : Type}
    (materialKind : A → K)
    (crossesLimit : A → Prop)
    (one other : A)
    (first : crossesLimit one)
    (second : crossesLimit other)
    (materials : materialKind one ≠ materialKind other) :
    ∃ x y, crossesLimit x ∧ crossesLimit y ∧ materialKind x ≠ materialKind y := ⟨one, other, first, second, materials⟩

/-- II-II.79.2, s. c.. The contrary reasons from opposition to the special aspect of justice concerned with the precept. Classifying by this respect gives a determinate description. -/
theorem the_contrary_identifies_a_special_respect_of_opposition_to_justice
    {A : Type}
    (contemptOfPrecept contraryToLegalJustice : A → Prop)
    (act : A)
    (formalReason : contemptOfPrecept act)
    (opposition : ∀ a, contemptOfPrecept a → contraryToLegalJustice a) :
    contraryToLegalJustice act := opposition act formalReason

/-- II-II.79.2, ad 1. Aquinas reads Ambrose materially in relation to legal injustice. That general description can extend to a case without the narrower formal aspect. -/
theorem a_material_description_common_to_sins_and_a_formal_description_of_a_particular_wrong_can_differ_in_extension
    {A : Type}
    (underGeneralDescription underSpecialDescription : A → Prop)
    (act : A)
    (general : underGeneralDescription act)
    (differentObject : ¬ underSpecialDescription act) :
    ¬ (∀ a, underGeneralDescription a → underSpecialDescription a) := fun h => differentObject (h act general)

/-- II-II.79.2, ad 2. The reply refers to inclinations under natural law and cites Augustine on the practice of God’s people. If a fitting custom has preceptive force, its violation does not fall outside that normative field. -/
theorem a_binding_honest_custom_can_bear_the_force_of_a_precept_within_aquinass_account
    {C : Type}
    (honestBindingCustom forceOfPrecept withinNormativeField : C → Prop)
    (custom : C)
    (practice : honestBindingCustom custom)
    (augustine : ∀ c, honestBindingCustom c → forceOfPrecept c)
    (inclusion : ∀ c, forceOfPrecept c → withinNormativeField c) :
    withinNormativeField custom := inclusion custom (augustine custom practice)

/-- II-II.79.2, ad 3. The reply maintains the distinction of proper omission and transgression even though the material description of many faults can mention a violated precept. -/
theorem the_neglect_of_a_positive_duty_can_be_distinguished_from_a_breach_under_a_negative_precept
    {A : Type}
    (crossesNegativeLimit transgression : A → Prop)
    (omission : A)
    (withinBounds : ¬ crossesNegativeLimit omission)
    (limit : ∀ a, transgression a → crossesNegativeLimit a) :
    ¬ transgression omission := Aquinas.JusticeInActAndOmission.transgression_of_a_prohibition_requires_crossing_a_set_limit crossesNegativeLimit transgression omission withinBounds limit

end Aquinas.EstablishingEqualityAndCrossingANegativePreceptDisputed
