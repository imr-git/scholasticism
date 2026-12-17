import Scholasticism.Aquinas.WhatCreatedEffectsCanEstablishAboutDivinePersons

namespace Aquinas.Prima

/-- ST I. 32.2, arg. 1 Must the abstract word itself occur in Scripture. -/
theorem the_strict_verbal_rule_would_preclude_notions_as_it_previously_precluded_person
    (Kind : Type)
    (notion concreteName : Kind)
    (expressed permitted : Kind → Prop)
    (abstractAbsence : ¬ expressed notion)
    (ruleOfNames : ∀ n, permitted n → expressed n)
    (concretePresence : expressed concreteName)
    : ¬ permitted notion ∧ notion ≠ concreteName := ⟨a_word_absent_as_a_divine_title_would_be_forbidden_by_a_strictly_verbal_reading_of_dionysius Kind notion expressed permitted abstractAbsence ruleOfNames,fun e => abstractAbsence (e ▸ concretePresence)⟩

/-- ST I. 32.2, arg. 2 Do abstract properties create or generate. -/
theorem the_dilemma_against_notions_requires_acts_to_be_predicable_of_every_essential_or_personal_term
    (Kind : Type)
    (paternity : Kind)
    (admitted essential personal creates begets : Kind → Prop)
    (division : ∀ x, admitted x → essential x ∨ personal x)
    (byEssence : ∀ x, essential x → creates x)
    (byPerson : ∀ x, personal x → begets x)
    (exclusions : ¬ creates paternity ∧ ¬ begets paternity)
    : (¬ essential paternity ∧ ¬ personal paternity) ∧ ¬ admitted paternity := by
  have e : ¬ essential paternity := fun t => exclusions.1 (byEssence _ t)
  have p : ¬ personal paternity := fun t => exclusions.2 (byPerson _ t)
  exact ⟨⟨e,p⟩,fun h => (division _ h).elim e p⟩

/-- ST I. 32.2, arg. 3 Who knows a simple subject directly. -/
theorem simplicity_excludes_abstract_means_of_knowing_only_if_every_simple_subject_is_known_through_itself_by_the_observer
    (Kind : Type)
    (father : Kind)
    (simple knownDirectly needsNotion : Kind → Prop)
    (subject : simple father)
    (transparency : ∀ x, simple x → knownDirectly x)
    (excludes : ∀ x, knownDirectly x → ¬ needsNotion x)
    : knownDirectly father ∧ ¬ needsNotion father := ⟨transparency _ subject,excludes _ (transparency _ subject)⟩

/-- ST I. 32.2, s. c. How Damascene recognizes hypostases. -/
theorem the_three_damascene_properties_allow_personal_identification_when_each_has_its_proper_bearer
    (Kind : Type)
    (father son spirit : Kind)
    (paternal filial processional : Kind → Prop)
    (properFather : ∀ p, paternal p → p = father)
    (properSon : ∀ p, filial p → p = son)
    (properSpirit : ∀ p, processional p → p = spirit)
    (distinct : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    : (¬ (∃ p, paternal p ∧ filial p)) ∧ (¬ (∃ p, paternal p ∧ processional p)) ∧ ¬ (∃ p, filial p ∧ processional p) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨p,x,y⟩; exact distinct.1 ((properFather _ x).symm.trans (properSon _ y))
  · rintro ⟨p,x,y⟩; exact distinct.2.1 ((properFather _ x).symm.trans (properSpirit _ y))
  · rintro ⟨p,x,y⟩; exact distinct.2.2 ((properSon _ x).symm.trans (properSpirit _ y))

/-- ST I. 32.2, co. Who, what, and by what. -/
theorem a_formally_abstract_name_can_share_a_referent_with_a_concrete_name_without_answering_the_same_question
    (Kind Person : Type)
    (fatherhood fatherName : Kind)
    (father : Person)
    (denotes : Kind → Person)
    (marksForm marksSubsistent : Kind → Prop)
    (modes : marksForm fatherhood ∧ marksSubsistent fatherName)
    (reference : denotes fatherhood = father ∧ denotes fatherName = father)
    (contrast : ¬ marksForm fatherName)
    : (denotes fatherhood = denotes fatherName ∧ marksForm fatherhood ∧ marksSubsistent fatherName) ∧ ¬ (∀ x y, denotes x = denotes y → (marksForm x ↔ marksForm y)) := by
  have h := the_abstract_and_the_concrete_can_mark_different_features_of_one_referent Kind Person fatherhood fatherName father denotes marksForm marksSubsistent modes reference
  exact ⟨h,fun r => contrast ((r _ _ h.1).mp h.2.1)⟩

/-- ST I. 32.2, co. A single Father in two relations. -/
theorem distinct_correlative_termini_require_two_notions_in_the_father_while_the_subject_is_one
    (Person Kind : Type)
    (father son spirit : Person)
    (begetting spirating : Kind)
    (knownBy : Person → Kind → Prop)
    (termOf : Kind → Person)
    (first : knownBy father begetting)
    (second : knownBy father spirating)
    (child : termOf begetting = son)
    (proceeding : termOf spirating = spirit)
    (distinct : son ≠ spirit)
    : (∃ n m, knownBy father n ∧ knownBy father m ∧ n ≠ m) ∧ ¬ (∀ n m, knownBy father n → knownBy father m → n = m) := by
  have h := distinct_notions_of_a_single_person Person Kind father begetting spirating knownBy termOf son spirit first second child proceeding distinct
  exact ⟨⟨begetting,spirating,h⟩,fun r => h.2.2 (r _ _ first second)⟩

/-- ST I. 32.2, co. The grounds of being a principle. -/
theorem the_common_spiration_and_the_private_paternity_supply_different_grounds_for_the_same_subject_to_be_principle
    (Person Kind : Type)
    (father son spirit : Person)
    (paternity filiation spiration : Kind)
    (bears : Person → Kind → Prop)
    (ground : Person → Person → Kind)
    (privateNames : ¬ bears son paternity ∧ ¬ bears father filiation)
    (shared : bears father spiration ∧ bears son spiration)
    (generation : ground father son = paternity)
    (procession : ground father spirit = spiration ∧ ground son spirit = spiration)
    : (ground father son ≠ ground father spirit ∧ ground father spirit = ground son spirit) ∧ ¬ (∀ p q, ground father p = ground father q) := by
  have h := Lombard.generation_and_common_spiration_distinguish_two_relative_grounds_of_being_a_principle father son spirit paternity filiation spiration bears ground privateNames shared generation procession
  exact ⟨⟨h.1,h.2.1⟩,fun r => h.1 (r _ _)⟩

/-- ST I. 32.2, co. Why the comparison with creatures fails. -/
theorem specific_diversity_of_the_correlatives_cannot_be_explained_by_one_specific_inverse_relation
    (Kind : Type)
    (filiation procession createdA createdB : Kind)
    (opposite : Kind → Kind)
    (creatureRelation personalRelation : Kind → Prop)
    (correlation : ∀ r s, opposite r = opposite s → r = s)
    (distinction : filiation ≠ procession)
    (externalCases : creatureRelation createdA ∧ creatureRelation createdB)
    (kinds : ∀ r, creatureRelation r → ¬ personalRelation r)
    (internalCase : personalRelation filiation)
    : opposite filiation ≠ opposite procession ∧ ¬ creatureRelation filiation ∧ (∃ r, creatureRelation r ∧ ¬ personalRelation r) := by
  exact ⟨fun e => distinction (correlation _ _ e),fun t => kinds _ t internalCase,⟨createdA,externalCases.1,kinds _ externalCases.1⟩⟩

/-- ST I. 32.2, ad 1 How Scripture supplies the property. -/
theorem the_content_of_an_abstract_property_can_be_understood_from_an_attested_concrete_name
    (Kind : Type)
    (fatherName paternity : Kind)
    (occurs grounded : Kind → Prop)
    (impliesContent : Kind → Kind → Prop)
    (text : occurs fatherName ∧ ¬ occurs paternity)
    (meaning : impliesContent fatherName paternity)
    (warrant : ∀ t c, occurs t → impliesContent t c → grounded c)
    : grounded paternity ∧ ¬ (∀ c, grounded c → occurs c) := by
  have g := warrant _ _ text.1 meaning
  exact ⟨g,fun r => text.2 (r _ g)⟩

/-- ST I. 32.2, ad 2 Which predicates suit the abstract name. -/
theorem real_identity_of_the_referent_does_not_transfer_every_act_to_an_abstract_personal_property
    (Kind Person : Type)
    (property bearer : Kind)
    (denotes : Kind → Person)
    (eternal saysGenerates : Kind → Prop)
    (reference : denotes property = denotes bearer)
    (modes : eternal property ∧ saysGenerates bearer ∧ ¬ saysGenerates property)
    : (eternal property ∧ denotes property = denotes bearer) ∧ ¬ (∀ x y, denotes x = denotes y → saysGenerates x → saysGenerates y) := ⟨⟨modes.1,reference⟩,fun t => modes.2.2 (t _ _ reference.symm modes.2.1)⟩

/-- ST I. 32.2, ad 3 Why a distinction of accounts preserves simplicity. -/
theorem two_abstract_accounts_of_the_same_simple_subject_do_not_entail_two_constitutive_parts
    (Person Kind : Type)
    (father : Person)
    (paternity spiration : Kind)
    (applies : Kind → Person → Prop)
    (hasParts : Person → Prop)
    (relations : applies paternity father ∧ applies spiration father ∧ paternity ≠ spiration)
    (simplicity : ¬ hasParts father)
    : (∃ a b, applies a father ∧ applies b father ∧ a ≠ b) ∧ ¬ (∀ x a b, applies a x → applies b x → a ≠ b → hasParts x) := ⟨⟨paternity,spiration,relations⟩,fun t => simplicity (t _ _ _ relations.1 relations.2.1 relations.2.2)⟩

end Aquinas.Prima
