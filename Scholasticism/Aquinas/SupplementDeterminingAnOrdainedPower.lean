import Scholasticism.Aquinas.SupplementParticipationAndSacramentalOrder

namespace Aquinas.Supplement

/-- ST Suppl. 34.4. Invoking the Trinity (objection 1). -/
theorem divine_efficacy_sets_a_requirement_of_explicit_invocation_only_if_every_source_of_efficacy_must_be_named
    (E : Type)
    (formOfOrders : E)
    (derivesFromGod mustMentionDivinePower invokesTrinity : E → Prop)
    (source : derivesFromGod formOfOrders)
    (naming : ∀ x, derivesFromGod x → mustMentionDivinePower x)
    (expression : ∀ x, mustMentionDivinePower x → invokesTrinity x)
    : invokesTrinity formOfOrders := expression formOfOrders (naming formOfOrders source)

/-- ST Suppl. 34.4. Who may speak in the imperative (objection 2). -/
theorem mere_ministerial_status_excludes_an_imperative_only_if_the_imperative_claims_principal_authority
    (E : Type)
    (minister : E)
    (hasPrincipalAuthority mayUseImperative : E → Prop)
    (ministerialLimit : ¬ hasPrincipalAuthority minister)
    (imperativeRule : ∀ x, mayUseImperative x → hasPrincipalAuthority x)
    : ¬ mayUseImperative minister := fun h => ministerialLimit (imperativeRule minister h)

/-- ST Suppl. 34.4. An exercise subsequent to reception (objection 3). -/
theorem a_rule_confining_words_to_constituents_would_exclude_a_later_exercise_of_power
    (E : Type)
    (useOfOffice : E)
    (constitutive shouldName : E → Prop)
    (subsequentAct : ¬ constitutive useOfOffice)
    (narrowRule : ∀ x, shouldName x → constitutive x)
    : ¬ shouldName useOfOffice := fun h => subsequentAct (narrowRule useOfOffice h)

/-- ST Suppl. 34.4. The reward of a faithful minister (objection 4). -/
theorem a_common_last_end_requires_the_same_mention_of_reward_only_if_official_service_makes_no_difference
    (E : Type)
    (other orders : E)
    (orderedToReward mentionsReward : E → Prop)
    (sharedEnd : orderedToReward other ∧ orderedToReward orders)
    (otherWords : ¬ mentionsReward other)
    (parallel : ∀ x y, orderedToReward x → orderedToReward y → (mentionsReward x ↔ mentionsReward y))
    : ¬ mentionsReward orders := fun h => otherWords ((parallel other orders sharedEnd.1 sharedEnd.2).mpr h)

/-- ST Suppl. 34.4. A power transmitted by a power (reply 1). -/
theorem the_homogeneous_transmission_of_ministerial_power_can_give_orders_a_distinct_way_of_signifying_its_source
    (E : Type)
    (orders other : E)
    (effectLikeMinistersPower expressByCommand : E → Prop)
    (contrastCase : effectLikeMinistersPower orders ∧ ¬ effectLikeMinistersPower other)
    (expression : ∀ x, effectLikeMinistersPower x → expressByCommand x)
    : expressByCommand orders ∧ ¬ effectLikeMinistersPower other := ⟨expression orders contrastCase.1, contrastCase.2⟩

/-- ST Suppl. 34.4. Two respects of authority (reply 2). -/
theorem the_bishops_derivative_power_over_the_office_is_compatible_with_ministerial_status_in_the_sacrament
    (E F : Type)
    (bishop : E)
    (lowerOffice : F)
    (fromPowerOf : F → E → Prop)
    (authorityOver : E → F → Prop)
    (principalInSacrament : E → Prop)
    (derives : fromPowerOf lowerOffice bishop)
    (ministerial : ¬ principalInSacrament bishop)
    (transmission : ∀ p x, fromPowerOf p x → authorityOver x p)
    : authorityOver bishop lowerOffice ∧ ¬ principalInSacrament bishop := ⟨transmission lowerOffice bishop derives, ministerial⟩

/-- ST Suppl. 34.4. Final and efficient causes of the office (reply 3). -/
theorem use_can_be_an_effect_in_one_causal_order_and_the_end_in_another
    (E : Type)
    (power use : E)
    (efficientlyCauses isEndOf : E → E → Prop)
    (admissibleForDefinition : E → Prop)
    (exercise : efficientlyCauses power use)
    (purpose : isEndOf use power)
    (finalAccount : ∀ e, isEndOf e power → admissibleForDefinition e)
    : efficientlyCauses power use ∧ admissibleForDefinition use := ⟨exercise, finalAccount use purpose⟩

/-- ST Suppl. 34.4. The condition on a minister’s reward (reply 4). -/
theorem a_conditional_reward_for_faithful_execution_can_be_named_where_an_office_is_entrusted
    (E : Type)
    (minister : E)
    (entrustedOffice faithful entitledToReward : E → Prop)
    (office : entrustedOffice minister)
    (promise : ∀ x, entrustedOffice x → faithful x → entitledToReward x)
    : faithful minister → entitledToReward minister := promise minister office

/-- ST Suppl. 34.5. Keys and candlesticks (objection 1). -/
theorem the_absence_of_sanctifying_power_in_an_implement_excludes_matter_only_if_all_matter_must_itself_house_that_power
    (E : Type)
    (key : E)
    (hasSanctifyingPower sacramentalMatter : E → Prop)
    (implement : ¬ hasSanctifyingPower key)
    (assumesPresence : ∀ x, sacramentalMatter x → hasSanctifyingPower x)
    : ¬ sacramentalMatter key := fun h => implement (assumesPresence key h)

/-- ST Suppl. 34.5. The sevenfold gift and the material (objection 2). -/
theorem the_confirmation_comparison_requires_a_common_rule_about_prior_blessing_of_material
    (E : Type)
    (ordinationItem : E)
    (preblessed materialOfSevenfoldGift : E → Prop)
    (noBlessing : ¬ preblessed ordinationItem)
    (transfer : ∀ x, materialOfSevenfoldGift x → preblessed x)
    : ¬ materialOfSevenfoldGift ordinationItem := fun h => noBlessing (transfer ordinationItem h)

/-- ST Suppl. 34.5. The disputed necessity of touching the object (objection 3). -/
theorem the_view_that_only_presentation_is_required_conflicts_with_matter_only_under_a_universal_contact_rule
    (E : Type)
    (instrument : E)
    (contactNecessary sacramentalMatter : E → Prop)
    (reportedOpinion : ¬ contactNecessary instrument)
    (generalRule : ∀ x, sacramentalMatter x → contactNecessary x)
    : ¬ sacramentalMatter instrument := fun h => reportedOpinion (generalRule instrument h)

/-- ST Suppl. 34.5. Words and things applied to orders (contrary argument 1). -/
theorem identifying_the_things_in_the_words_and_things_account_supplies_matter_for_orders
    (E F : Type)
    (orders : E)
    (usesThing isMatterOf : F → E → Prop)
    (lombard : ∃ x, usesThing x orders)
    (constitution : ∀ x r, usesThing x r → isMatterOf x r)
    : ∃ x, isMatterOf x orders := by
  obtain ⟨x,hx⟩ := lombard
  exact ⟨x, constitution x orders hx⟩

/-- ST Suppl. 34.5. Receiving and dispensing sacraments (contrary argument 2). -/
theorem the_argument_from_baptism_to_orders_uses_the_greater_requirement_for_dispensation
    (E : Type)
    (baptism order : E)
    (greaterScope : E → E → Prop)
    (requiresMatter : E → Prop)
    (baptismalMatter : requiresMatter baptism)
    (distinction : greaterScope order baptism)
    (transfer : ∀ x y, greaterScope x y → requiresMatter y → requiresMatter x)
    : requiresMatter order := transfer order baptism distinction baptismalMatter

/-- ST Suppl. 34.5. Prior blessing and material efficacy (reply 2). -/
theorem a_requirement_to_bless_items_containing_the_efficacy_does_not_cover_every_instrument_that_specifies_an_office
    (E : Type)
    (instrument : E)
    (containsEfficacy specifiesPower : E → Prop)
    (specifies : specifiesPower instrument)
    (distinctFunction : ¬ containsEfficacy instrument)
    : ¬ (∀ x, specifiesPower x → containsEfficacy x) := fun h => distinctFunction (h instrument specifies)

/-- ST Suppl. 34.5. Presentation and the words receive this (reply 3). -/
theorem presenting_an_instrument_as_a_sign_and_touching_it_at_the_words_receive_are_separate_questions
    (E : Type)
    (words item : E)
    (powerFromMinister : Prop)
    (indicatesPresentation : E → Prop)
    (suggestsContact : E → Prop)
    (source : powerFromMinister)
    (specifyingItem : indicatesPresentation item)
    (imperative : suggestsContact words)
    : (powerFromMinister ∧ indicatesPresentation item) ∧ suggestsContact words := ⟨⟨source, specifyingItem⟩, imperative⟩

end Aquinas.Supplement
