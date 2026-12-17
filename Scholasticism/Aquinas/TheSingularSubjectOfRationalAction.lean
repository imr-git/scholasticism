import Scholasticism.Lombard.Incarnation
import Scholasticism.Aquinas.FourDirectionsOfTheTwoPersonalOrigins

import Scholasticism.Lombard.HypostasisAndNatureArguments

namespace Aquinas.Prima

/-- ST I. 29.1, arg. 1 Can a singular be defined. -/
theorem a_definition_of_this_singular_would_be_excluded_if_person_functioned_as_a_proper_name
    (Kind : Type)
    (personTerm : Kind)
    (singlesOut definable : Kind → Prop)
    (interpretation : singlesOut personTerm)
    (limit : ∀ n, singlesOut n → ¬ definable n)
    : ¬ definable personTerm := limit _ interpretation

/-- ST I. 29.1, arg. 2 A dilemma from the categories of substance. -/
theorem the_individual_qualifier_is_redundant_in_one_restricted_sense_of_substance_and_empty_in_the_other
    (Kind : Type)
    (primary secondary individual : Kind → Prop)
    (first : ∀ x, primary x → individual x)
    (second : ∀ x, secondary x → ¬ individual x)
    : (∀ x, (primary x ∧ individual x) ↔ primary x) ∧ ¬ (∃ x, secondary x ∧ individual x) := ⟨fun x => ⟨And.left,fun h => ⟨h,first x h⟩⟩,fun ⟨x,s,i⟩ => second x s i⟩

/-- ST I. 29.1, arg. 3 Species of animal as a proposed definition of man. -/
theorem a_rule_excluding_logical_intentions_from_real_definitions_would_disqualify_individual
    (Kind : Type)
    (species individual person : Kind)
    (intention realDefinition : Kind → Prop)
    (permitted : Kind → Kind → Prop)
    (status : intention species ∧ intention individual)
    (target : realDefinition person)
    (ban : ∀ d t, realDefinition d → intention t → ¬ permitted t d)
    : ¬ permitted species person ∧ ¬ permitted individual person := ⟨ban _ _ target status.1,ban _ _ target status.2⟩

/-- ST I. 29.1, arg. 4 Persons outside the class of physically mobile things. -/
theorem a_person_without_an_intrinsic_principle_of_physical_motion_is_a_counterexample_to_the_narrow_definition
    (Kind : Type)
    (subject : Kind)
    (personal internallyMobile natureInDefinition : Kind → Prop)
    (witness : personal subject ∧ ¬ internallyMobile subject)
    (physicalSense : ∀ x, natureInDefinition x → internallyMobile x)
    : ¬ natureInDefinition subject ∧ ¬ (∀ x, personal x → natureInDefinition x) := by
  have n := fun h => witness.2 (physicalSense _ h)
  exact ⟨n,fun r => n (r _ witness.1)⟩

/-- ST I. 29.1, arg. 5 A proposed counterexample from the separated soul. -/
theorem a_separated_soul_refutes_the_definition_if_individual_means_only_numerically_single
    (Kind : Type)
    (soul : Kind)
    (single substantial rational person : Kind → Prop)
    (soulCase : single soul ∧ substantial soul ∧ rational soul)
    (incomplete : ¬ person soul)
    : ¬ (∀ x, single x → substantial x → rational x → person x) := fun d => incomplete (d _ soulCase.1 soulCase.2.1 soulCase.2.2)

/-- ST I. 29.1, co. How this whiteness is individuated. -/
theorem individual_whitenesses_in_two_subjects_are_distinguished_through_their_subjects
    (Kind : Type)
    (firstWhite secondWhite firstBody secondBody : Kind)
    (subject quality : Kind → Kind)
    (bearers : subject firstWhite = firstBody ∧ subject secondWhite = secondBody)
    (bodies : firstBody ≠ secondBody)
    (alike : quality firstWhite = quality secondWhite)
    : firstWhite ≠ secondWhite ∧ ¬ (∀ a b, quality a = quality b → a = b) := by
  have n : firstWhite ≠ secondWhite := fun e => bodies (bearers.1.symm.trans ((congrArg subject e).trans bearers.2))
  exact ⟨n,fun h => n (h _ _ alike)⟩

/-- ST I. 29.1, co. The individual which acts. -/
theorem the_rational_hypostasis_is_the_agent_to_whom_an_act_under_its_own_government_can_be_ascribed
    (Person Kind : Type)
    (subject : Person)
    (act : Kind)
    (hypostasis rational governsActs person : Person → Prop)
    (governs performs : Person → Kind → Prop)
    (particular : hypostasis subject ∧ rational subject)
    (agency : ∀ p, rational p → governsActs p)
    (dignity : ∀ p, hypostasis p → rational p → governsActs p → person p)
    (action : governs subject act)
    (attribution : ∀ p a, governs p a → performs p a)
    : (person subject ∧ governsActs subject) ∧ (∃ p, person p ∧ performs p act) := by
  have h := person_as_rational_individual_substance Person hypostasis rational governsActs person agency dignity subject particular.1 particular.2
  exact ⟨h,⟨subject,h.1,attribution _ _ action⟩⟩

/-- ST I. 29.1, ad 1 Defining what singulars as such have in common. -/
theorem one_common_account_of_singular_subsistence_can_hold_of_two_different_individuals
    (Kind : Type)
    (thisHuman thisHorse : Kind)
    (saidOf inSubject : Kind → Prop)
    (distinct : thisHuman ≠ thisHorse)
    (human : ¬ saidOf thisHuman ∧ ¬ inSubject thisHuman)
    (horse : ¬ saidOf thisHorse ∧ ¬ inSubject thisHorse)
    : ¬ (∀ a b, (¬ saidOf a ∧ ¬ inSubject a) → (¬ saidOf b ∧ ¬ inSubject b) → a = b) := fun unique => distinct (unique _ _ human horse)

/-- ST I. 29.1, ad 2 The reported Christological interpretation. -/
theorem the_human_nature_assumed_by_the_word_does_not_supply_a_prior_independent_human_person
    (Person : Type)
    (assumedAsPrior subsistedApart : Person → Prop)
    (assumedHumanity : Prop)
    (natureTaken : assumedHumanity)
    (personReading : ∀ p, assumedAsPrior p → subsistedApart p)
    (simultaneity : ∀ p, ¬ subsistedApart p)
    : assumedHumanity ∧ ¬ (assumedHumanity → (∃ p, assumedAsPrior p)) := by
  have h := Lombard.assumption_excludes_an_antecedent_independent_person assumedAsPrior subsistedApart assumedHumanity natureTaken personReading simultaneity
  exact ⟨h.1,fun r => h.2 (r h.1)⟩

/-- ST I. 29.1, ad 2 Aquinas’s preferred reading of the qualifier. -/
theorem restricting_substance_by_individual_picks_out_primary_substance_from_the_common_division
    (Kind : Type)
    (substance primary secondary individual : Kind → Prop)
    (division : ∀ x, substance x ↔ primary x ∨ secondary x)
    (first : ∀ x, primary x → individual x)
    (second : ∀ x, secondary x → ¬ individual x)
    : ∀ x, (substance x ∧ individual x) ↔ primary x := by
  intro x
  constructor
  · rintro ⟨s,i⟩
    exact ((division x).mp s).elim id (fun q => (second x q i).elim)
  · intro p
    exact ⟨(division x).mpr (Or.inl p),first x p⟩

/-- ST I. 29.1, ad 3 Hot and dry as signs in the example of fire. -/
theorem a_proper_effect_can_make_an_unnamed_substantial_difference_recognizable
    (Kind : Type)
    (simpleBody fiery hot dry : Kind → Prop)
    (effects : ∀ x, fiery x → hot x ∧ dry x)
    (properWithin : ∀ x, simpleBody x → hot x → dry x → fiery x)
    : ∀ x, simpleBody x → (fiery x ↔ hot x ∧ dry x) := fun x s => ⟨effects x,fun p => properWithin x s p.1 p.2⟩

/-- ST I. 29.1, ad 4 The extension of the word nature. -/
theorem nature_in_the_sense_of_specific_form_applies_beyond_the_moveable_things_of_physics
    (Kind : Type)
    (subject : Kind)
    (hasSpecificForm essentialNature mobile : Kind → Prop)
    (specific : hasSpecificForm subject)
    (formToEssence : ∀ x, hasSpecificForm x → essentialNature x)
    (immobile : ¬ mobile subject)
    : essentialNature subject ∧ ¬ (∀ x, essentialNature x → mobile x) := ⟨formToEssence _ specific,fun h => immobile (h _ (formToEssence _ specific))⟩

/-- ST I. 29.1, ad 5 A soul and a hand as proper parts. -/
theorem present_separation_does_not_remove_the_souls_natural_aptitude_for_union_as_a_part
    (Kind : Type)
    (soul : Kind)
    (separated rational substantial fittedForUnion properPart complete person : Kind → Prop)
    (caseSoul : separated soul ∧ rational soul ∧ substantial soul ∧ fittedForUnion soul)
    (partStatus : ∀ x, fittedForUnion x → properPart x)
    (completeness : ∀ x, properPart x → ¬ complete x)
    (requiresWhole : ∀ x, person x → complete x)
    : (separated soul ∧ rational soul ∧ substantial soul) ∧ (properPart soul ∧ ¬ person soul) := by
  have p := partStatus _ caseSoul.2.2.2
  exact ⟨⟨caseSoul.1,caseSoul.2.1,caseSoul.2.2.1⟩,p,fun h => completeness _ p (requiresWhole _ h)⟩

/-- ST I. 29.1, ad 5 A disagreement about the separated soul. -/
theorem lombard_and_aquinas_apply_different_conditions_for_calling_a_separated_soul_a_person
    (Kind : Type)
    (soul christSoul : Kind)
    (rational substantial apart joined master fit part whole doctor : Kind → Prop)
    (rationality : rational soul ∧ rational christSoul)
    (alone : apart soul)
    (assumedSoul : joined christSoul)
    (exclusive : ∀ x, joined x → ¬ apart x)
    (lombard : ∀ x, rational x → (master x ↔ apart x))
    (nature : substantial soul ∧ fit soul)
    (remainder : ∀ x, fit x → part x)
    (partLaw : ∀ x, part x → ¬ whole x)
    (personLaw : ∀ x, doctor x → whole x)
    : (master soul ∧ ¬ doctor soul) ∧ ¬ master christSoul ∧ ¬ (∀ x, master x ↔ doctor x) := by
  have first := Lombard.the_separated_soul_existing_on_its_own_and_christs_soul_personally_united_to_the_word_have_different_verdicts_in_lombards_account soul christSoul rational apart joined master rationality alone assumedSoul exclusive lombard
  have second := present_separation_does_not_remove_the_souls_natural_aptitude_for_union_as_a_part Kind soul apart rational substantial fit part whole doctor ⟨alone,rationality.1,nature⟩ remainder partLaw personLaw
  exact ⟨⟨first.1.1,second.2.2⟩,first.1.2,fun all => second.2.2 ((all _).mp first.1.1)⟩

end Aquinas.Prima
