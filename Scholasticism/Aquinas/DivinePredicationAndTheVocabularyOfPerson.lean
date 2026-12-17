import Scholasticism.Aquinas.AWhatAndAThisInTheCategoryOfSubstance

namespace Aquinas.Prima

/-- ST I. 29.3, arg. 1 The scriptural rule for divine names. -/
theorem a_word_absent_as_a_divine_title_would_be_forbidden_by_a_strictly_verbal_reading_of_dionysius
    (Kind : Type)
    (personName : Kind)
    (attested permitted : Kind → Prop)
    (absence : ¬ attested personName)
    (verbalRule : ∀ n, permitted n → attested n)
    : ¬ permitted personName := fun h => absence (verbalRule _ h)

/-- ST I. 29.3, arg. 2 The mask as the proposed measure of meaning. -/
theorem the_theatrical_origin_of_a_word_would_force_metaphor_only_if_literal_use_required_the_features_of_the_mask
    (Kind : Type)
    (god : Kind)
    (wearsMask hasPhysicalFace properlyNamed figurativelyNamed : Kind → Prop)
    (physical : ¬ wearsMask god ∧ ¬ hasPhysicalFace god)
    (rootMeaning : ∀ x, properlyNamed x → wearsMask x ∨ hasPhysicalFace x)
    (division : properlyNamed god ∨ figurativelyNamed god)
    : ¬ properlyNamed god ∧ figurativelyNamed god := by
  have n : ¬ properlyNamed god := fun h => (rootMeaning _ h).elim physical.1 physical.2
  exact ⟨n,division.resolve_left n⟩

/-- ST I. 29.3, arg. 3 The subject of accidents. -/
theorem every_person_would_require_accidents_if_that_feature_of_created_hypostases_transferred_to_every_case
    (Kind : Type)
    (god : Kind)
    (person hypostasis bearsAccident : Kind → Prop)
    (personRule : ∀ x, person x → hypostasis x)
    (universalReading : ∀ x, hypostasis x → bearsAccident x)
    (simplicity : ¬ bearsAccident god)
    : ¬ hypostasis god ∧ ¬ person god := ⟨fun h => simplicity (universalReading _ h),fun p => simplicity (universalReading _ (personRule _ p))⟩

/-- ST I. 29.3, arg. 4 Three restrictions on the defining terms. -/
theorem the_earthly_restrictions_on_reason_individuation_and_substance_each_exclude_the_divine_case
    (Kind : Type)
    (god : Kind)
    (rational individual substantial discursive material bearsAccident person : Kind → Prop)
    (defining : ∀ x, person x → rational x ∧ individual x ∧ substantial x)
    (reasoning : ∀ x, rational x → discursive x)
    (individuation : ∀ x, individual x → material x)
    (subjection : ∀ x, substantial x → bearsAccident x)
    (divine : ¬ discursive god ∧ ¬ material god ∧ ¬ bearsAccident god)
    : (¬ rational god ∧ ¬ individual god ∧ ¬ substantial god) ∧ ¬ person god := by
  have n : ¬ rational god := fun h => divine.1 (reasoning _ h)
  exact ⟨⟨n,fun h => divine.2.1 (individuation _ h),fun h => divine.2.2 (subjection _ h)⟩,fun p => n (defining _ p).1⟩

/-- ST I. 29.3, s. c. The wording of the creed. -/
theorem the_three_distinct_personal_names_of_the_quicumque_give_instances_against_a_ban_on_the_predication
    (Kind : Type)
    (father son spirit : Kind)
    (personal : Kind → Prop)
    (creed : personal father ∧ personal son ∧ personal spirit)
    (persons : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    : (∃ x y, personal x ∧ personal y ∧ x ≠ y) ∧ personal spirit ∧ ¬ (∀ p, ¬ personal p) := ⟨⟨father,son,creed.1,creed.2.1,persons.1⟩,creed.2.2,fun n => n spirit creed.2.2⟩

/-- ST I. 29.3, co. How the title signifies a perfection. -/
theorem the_perfection_of_intellectual_subsistence_preserves_a_proper_use_while_excluding_the_creaturely_manner
    (Person Kind : Type)
    (god : Person)
    (personName : Kind)
    (independent intellectual perfectMode personal : Person → Prop)
    (pureName fromCreature : Kind → Prop)
    (perfectionFits modeFits : Kind → Person → Prop)
    (subsistence : independent god)
    (intellect : intellectual god)
    (eminence : ∀ x, independent x → intellectual x → perfectMode x)
    (attribution : ∀ x, perfectMode x → personal x)
    (perfection : ∀ n, pureName n → perfectionFits n god)
    (source : ∀ n, pureName n → fromCreature n)
    (limit : ∀ n, fromCreature n → ¬ modeFits n god)
    (usage : pureName personName)
    : (perfectMode god ∧ personal god) ∧ (perfectionFits personName god ∧ ¬ modeFits personName god) := ⟨person_applies_eminently_to_divine_subsistence Person god independent intellectual perfectMode personal subsistence intellect eminence attribution,perfection_and_mode_of_signifying Person Kind god pureName fromCreature perfectionFits modeFits perfection source limit personName usage⟩

/-- ST I. 29.3, ad 1 Revelation and the possibility of translation. -/
theorem a_faithful_translation_is_a_counterexample_to_requiring_the_original_sound_of_every_divine_name
    (Kind : Type)
    (original translation : Kind)
    (sense : Kind → Kind)
    (scripturalSound permissible : Kind → Prop)
    (faithfulness : sense translation = sense original)
    (translated : permissible translation ∧ ¬ scripturalSound translation)
    (scripture : scripturalSound original)
    : translation ≠ original ∧ sense translation = sense original ∧ ¬ (∀ t, permissible t → scripturalSound t) := ⟨fun e => translated.2 (e ▸ scripture),faithfulness,fun r => translated.2 (r _ translated.1)⟩

/-- ST I. 29.3, ad 1 A new term for an inherited confession. -/
theorem pauls_warning_about_profane_novelties_does_not_settle_every_new_doctrinal_expression
    (Kind : Type)
    (persons gods : Kind)
    (explicitTerm contradicts : Kind → Prop)
    (firstAbsent : ¬ explicitTerm persons)
    (secondAbsent : ¬ explicitTerm gods)
    (compatible : ¬ contradicts persons)
    (opposed : contradicts gods)
    : ((∃ t, ¬ explicitTerm t ∧ ¬ contradicts t) ∧ (∃ t, ¬ explicitTerm t ∧ contradicts t)) ∧ ¬ (∀ t, ¬ explicitTerm t → contradicts t) := ⟨Lombard.scriptural_silence_does_not_by_itself_explain_the_different_verdicts_on_two_plural_formulas persons gods explicitTerm contradicts firstAbsent secondAbsent compatible opposed,fun ban => compatible (ban _ firstAbsent)⟩

/-- ST I. 29.3, ad 2 What the name was imposed to signify. -/
theorem the_dignity_of_rational_subsistence_extends_the_name_beyond_the_mask_and_beyond_an_ecclesiastical_office
    (Kind : Type)
    (subject : Kind)
    (rationalSubsistent dignified personal masked holdsOffice : Kind → Prop)
    (rational : rationalSubsistent subject)
    (dignity : ∀ x, rationalSubsistent x → dignified x)
    (application : ∀ x, rationalSubsistent x → dignified x → personal x)
    (ordinary : ¬ masked subject ∧ ¬ holdsOffice subject)
    : personal subject ∧ ¬ (∀ x, personal x → masked x) ∧ ¬ (∀ x, personal x → holdsOffice x) := by
  have p := application _ rational (dignity _ rational)
  exact ⟨p,fun h => ordinary.1 (h _ p),fun h => ordinary.2 (h _ p)⟩

/-- ST I. 29.3, ad 3 The poison beneath the honey. -/
theorem jeromes_acceptance_of_three_subsisting_persons_and_rejection_of_three_essences_distinguish_two_uses
    (Kind : Type)
    (profession confusion : Kind)
    (usesWord permitted : Kind → Prop)
    (confesses : usesWord profession)
    (approved : permitted profession)
    (misleading : usesWord confusion ∧ ¬ permitted confusion)
    : ¬ (∀ t, usesWord t → ¬ permitted t) ∧ ¬ (∀ t, usesWord t → permitted t) := ⟨Lombard.jeromes_profession_excludes_a_blanket_rejection_of_hypostasis profession usesWord permitted confesses approved,fun r => misleading.2 (r _ misleading.1)⟩

/-- ST I. 29.3, ad 4 The defining terms read of God. -/
theorem the_three_intellectual_and_subsistent_conditions_leave_material_individuation_and_discursive_thought_unrequired
    (Kind : Type)
    (god : Kind)
    (intellectual incommunicable subsists discursive material bearsAccident : Kind → Prop)
    (divine : intellectual god ∧ incommunicable god ∧ subsists god)
    (exceeds : ¬ discursive god ∧ ¬ material god ∧ ¬ bearsAccident god)
    : ¬ (∀ x, intellectual x → discursive x) ∧ ¬ (∀ x, incommunicable x → material x) ∧ ¬ (∀ x, subsists x → bearsAccident x) := ⟨fun r => exceeds.1 (r _ divine.1),fun r => exceeds.2.1 (r _ divine.2.1),fun r => exceeds.2.2 (r _ divine.2.2)⟩

/-- ST I. 29.3, ad 4 Richard of Saint Victor’s proposed definition. -/
theorem richards_incommunicable_existence_distinguishes_the_personal_condition_from_the_communicable_divine_nature
    (Person Kind : Type)
    (father son : Person)
    (nature personalExistence : Person → Kind)
    (common : nature father = nature son)
    (persons : father ≠ son)
    (incommunicable : ∀ p q, personalExistence p = personalExistence q → p = q)
    : nature father = nature son ∧ personalExistence father ≠ personalExistence son ∧ ¬ (∀ p q, nature p = nature q → personalExistence p = personalExistence q) := by
  have n : personalExistence father ≠ personalExistence son := fun e => persons (incommunicable _ _ e)
  exact ⟨common,n,fun r => n (r _ _ common)⟩

end Aquinas.Prima
