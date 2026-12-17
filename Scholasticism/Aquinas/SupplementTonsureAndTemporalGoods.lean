import Scholasticism.Aquinas.SupplementDisciplineAndImputation

namespace Aquinas.Supplement

/-- ST Suppl. 40.1. The prophetic threat (objection 1). -/
theorem a_scriptural_threat_attached_to_one_shaving_practice_excludes_clerical_tonsure_only_if_outward_similarity_preserves_its_meaning
    (E : Type)
    (citedPractice clericalTonsure : E)
    (similar : E → E → Prop)
    (threatened : E → Prop)
    (propheticThreat : threatened citedPractice)
    (appearance : similar citedPractice clericalTonsure)
    (transfer : ∀ x y, similar x y → threatened x → threatened y)
    : threatened clericalTonsure := transfer citedPractice clericalTonsure appearance propheticThreat

/-- ST Suppl. 40.1. Nazirites as figures (objection 2). -/
theorem a_nazirite_figure_without_divine_ministerial_office_rules_out_the_antitype_only_if_every_feature_of_the_figure_must_agree
    (E : Type)
    (nazarite cleric : E)
    (figures : E → E → Prop)
    (minister : E → Prop)
    (figure : figures nazarite cleric)
    (earlierState : ¬ minister nazarite)
    (fullCorrespondence : ∀ x y, figures x y → (minister x ↔ minister y))
    : ¬ minister cleric := fun h => earlierState ((fullCorrespondence nazarite cleric figure).mpr h)

/-- ST Suppl. 40.1. The objection to retaining a crown of hair (objection 3). -/
theorem complete_removal_follows_if_rejection_of_superfluity_is_the_only_signification_that_the_hair_must_bear
    (E : Type)
    (rite : E)
    (mustExpressTotalRenunciation mustRemoveAll : E → Prop)
    (rejection : mustExpressTotalRenunciation rite)
    (singleMeaning : ∀ x, mustExpressTotalRenunciation x → mustRemoveAll x)
    : mustRemoveAll rite := singleMeaning rite rejection

/-- ST Suppl. 40.1. Service and the sign of rule (contrary argument 1). -/
theorem the_royal_sign_fits_service_to_god_under_gregorys_interpretation
    (E : Type)
    (ministry : E)
    (serviceToGod participatesInReigning suitedToCrown : E → Prop)
    (office : serviceToGod ministry)
    (gregory : ∀ x, serviceToGod x → participatesInReigning x)
    (royalSign : ∀ x, participatesInReigning x → suitedToCrown x)
    : suitedToCrown ministry := royalSign ministry (gregory ministry office)

/-- ST Suppl. 40.1. Hair as a covering (contrary argument 2). -/
theorem the_unveiled_mind_supplies_a_reason_for_uncovering_the_head_under_the_cited_sign_relation
    (E : Type)
    (minister : E)
    (requiresUnveiledMind aptToUncover : E → Prop)
    (contemplation : requiresUnveiledMind minister)
    (sign : ∀ x, requiresUnveiledMind x → aptToUncover x)
    : aptToUncover minister := sign minister contemplation

/-- ST Suppl. 40.1. The purpose of the condemned practice (reply 1). -/
theorem the_prohibition_in_the_idolatrous_case_does_not_cover_every_similar_shaving
    (E : Type)
    (condemnedAction clericalAction : E)
    (shavesHead servesIdolatry : E → Prop)
    (appearance : shavesHead condemnedAction ∧ shavesHead clericalAction)
    (intention : servesIdolatry condemnedAction ∧ ¬ servesIdolatry clericalAction)
    : ¬ (∀ x, shavesHead x → servesIdolatry x) := fun h => intention.2 (h clericalAction appearance.2)

/-- ST Suppl. 40.1. Partial correspondence of the earlier figures (reply 2). -/
theorem a_shared_sign_of_renunciation_can_coexist_with_a_distinctive_clerical_crown
    (E : Type)
    (nazarite cleric : E)
    (signifiesRenunciation hasCrown : E → Prop)
    (commonMeaning : signifiesRenunciation nazarite ∧ signifiesRenunciation cleric)
    (forms : ¬ hasCrown nazarite ∧ hasCrown cleric)
    : ¬ (∀ x y, signifiesRenunciation x → signifiesRenunciation y → (hasCrown x ↔ hasCrown y)) := fun h => forms.1 ((h nazarite cleric commonMeaning.1 commonMeaning.2).mpr forms.2)

/-- ST Suppl. 40.1. Two meanings in one form (reply 3). -/
theorem the_need_to_represent_royal_dignity_excludes_complete_shaving_under_the_crown_requirement
    (E : Type)
    (rite : E)
    (needsCrown allRemoved : E → Prop)
    (royalSign : needsCrown rite)
    (shape : ∀ x, allRemoved x → ¬ needsCrown x)
    : ¬ allRemoved rite := fun h => shape rite h royalSign

/-- ST Suppl. 40.2. An external sign with an inward meaning (objection 1). -/
theorem inferring_a_character_from_the_exterior_tonsure_needs_the_intermediate_claim_that_every_inward_signified_is_a_power
    (E : Type)
    (tonsure : E)
    (inwardMeaning confersSpiritualPower imprintsCharacter : E → Prop)
    (sign : inwardMeaning tonsure)
    (converts : ∀ x, inwardMeaning x → confersSpiritualPower x)
    (powerMark : ∀ x, confersSpiritualPower x → imprintsCharacter x)
    : imprintsCharacter tonsure := powerMark tonsure (converts tonsure sign)

/-- ST Suppl. 40.2. A common episcopal minister (objection 2). -/
theorem episcopal_administration_alone_cannot_distinguish_a_character_giving_rite_from_a_preparatory_appointment
    (E : Type)
    (orders tonsure : E)
    (bishopAdministers givesCharacter : E → Prop)
    (commonMinister : bishopAdministers orders ∧ bishopAdministers tonsure)
    (firstEffect : givesCharacter orders)
    (proposedTransfer : ∀ x y, bishopAdministers x → bishopAdministers y → givesCharacter x → givesCharacter y)
    : givesCharacter tonsure := proposedTransfer orders tonsure commonMinister.1 commonMinister.2 firstEffect

/-- ST Suppl. 40.2. Status acquired by tonsure (objection 3). -/
theorem a_clerical_grade_of_dignity_entails_sacramental_order_only_if_every_distinction_of_status_is_an_ordinal_power
    (E : Type)
    (cleric : E)
    (distinctStatus addedPower holdsOrder : E → Prop)
    (rank : distinctStatus cleric)
    (conversion : ∀ x, distinctStatus x → addedPower x)
    (definitionByPower : ∀ x, addedPower x → holdsOrder x)
    : holdsOrder cleric := definitionByPower cleric (conversion cleric rank)

/-- ST Suppl. 40.2. Conferral outside Mass (contrary argument 1). -/
theorem a_tonsure_performed_outside_mass_fails_a_condition_assigned_to_every_conferral_of_orders
    (E : Type)
    (performance : E)
    (atMass confersOrder : E → Prop)
    (caseOutside : ¬ atMass performance)
    (historicalRule : ∀ x, confersOrder x → atMass x)
    : ¬ confersOrder performance := fun h => caseOutside (historicalRule performance h)

/-- ST Suppl. 40.2. What the words specify (contrary argument 2). -/
theorem silence_about_a_specific_power_distinguishes_tonsure_under_the_rule_for_ordination_words
    (E : Type)
    (tonsure : E)
    (namesPower givesOrder : E → Prop)
    (words : ¬ namesPower tonsure)
    (ordinalForms : ∀ x, givesOrder x → namesPower x)
    : ¬ givesOrder tonsure := fun h => words (ordinalForms tonsure h)

/-- ST Suppl. 40.2. The inward reality signified (reply 1). -/
theorem an_inward_reality_signified_without_communication_of_a_special_power_fails_to_entail_character
    (E : Type)
    (sign : E)
    (inwardMeaning specialPower givesCharacter : E → Prop)
    (meaning : inwardMeaning sign)
    (limit : ¬ specialPower sign)
    (requirement : ∀ x, givesCharacter x → specialPower x)
    : inwardMeaning sign ∧ ¬ givesCharacter sign := ⟨meaning, fun h => limit (requirement sign h)⟩

/-- ST Suppl. 40.2. The bishop’s wider ministry of dedication (reply 2). -/
theorem the_bishop_can_assign_to_worship_an_item_or_person_without_conferring_a_grade_of_orders
    (E : Type)
    (vestment : E)
    (assignedByBishop receivesOrder : E → Prop)
    (dedication : assignedByBishop vestment)
    (obviousDifference : ¬ receivesOrder vestment)
    : ¬ (∀ x, assignedByBishop x → receivesOrder x) := fun h => obviousDifference (h vestment dedication)

/-- ST Suppl. 40.2. A higher state and a degree of power (reply 3). -/
theorem a_distinction_of_status_without_increase_of_specific_power_fails_to_establish_sacramental_order
    (E : Type)
    (cleric : E)
    (statusAboveLay higherPower receivesOrder : E → Prop)
    (state : statusAboveLay cleric ∧ ¬ higherPower cleric)
    (power : ∀ x, receivesOrder x → higherPower x)
    : statusAboveLay cleric ∧ ¬ receivesOrder cleric := ⟨state.1, fun h => state.2 (power cleric h)⟩

/-- ST Suppl. 40.3. The Lord as one’s portion (objection 1). -/
theorem choosing_the_lord_as_portion_excludes_property_only_if_ownership_is_itself_a_second_ultimate_end
    (E : Type)
    (cleric : E)
    (choosesLord ownsGoods dividesUltimateEnd : E → Prop)
    (profession : choosesLord cleric)
    (ruleOfEnd : ∀ x, choosesLord x → ¬ dividesUltimateEnd x)
    (assumption : ∀ x, ownsGoods x → dividesUltimateEnd x)
    : ¬ ownsGoods cleric := fun h => ruleOfEnd cleric profession (assumption cleric h)

/-- ST Suppl. 40.3. Land distribution under the old law (objection 2). -/
theorem the_levites_lack_of_a_tribal_allotment_implies_no_personal_inheritance_only_if_the_two_entitlements_coincide
    (E : Type)
    (levi : E)
    (tribalTerritory ownsPatrimony : E → Prop)
    (distribution : ¬ tribalTerritory levi)
    (assumedLink : ∀ x, ownsPatrimony x → tribalTerritory x)
    : ¬ ownsPatrimony levi := fun h => distribution (assumedLink levi h)

/-- ST Suppl. 40.3. Hugh on the Church’s stipend (objection 3). -/
theorem an_obligation_of_support_excludes_private_goods_only_if_it_applies_to_every_cleric_and_is_exclusive
    (E : Type)
    (cleric : E)
    (dependentOnStipend hasPatrimony : E → Prop)
    (unrestrictedReading : dependentOnStipend cleric)
    (exclusivity : ∀ x, dependentOnStipend x → ¬ hasPatrimony x)
    : ¬ hasPatrimony cleric := exclusivity cleric unrestrictedReading

/-- ST Suppl. 40.3. Jeremiah’s family and patrimony (contrary argument 1). -/
theorem jeremiahs_priestly_line_and_inherited_property_give_a_counterexample_to_a_universal_property_ban
    (E : Type)
    (jeremiah : E)
    (priestlyLine possessesInheritance : E → Prop)
    (jeremiahOne : priestlyLine jeremiah)
    (jeremiahThirtyTwo : possessesInheritance jeremiah)
    : ¬ (∀ x, priestlyLine x → ¬ possessesInheritance x) := fun h => h jeremiah jeremiahOne jeremiahThirtyTwo

/-- ST Suppl. 40.3. The distinction from religious profession (contrary argument 2). -/
theorem a_secular_cleric_may_differ_from_a_religious_in_respect_of_a_vow_of_poverty
    (E : Type)
    (religious secular : E)
    (boundToRenounce : E → Prop)
    (religiousProfession : boundToRenounce religious)
    (distinction : ¬ boundToRenounce secular)
    : ¬ (∀ x y, boundToRenounce x → boundToRenounce y) := fun h => distinction (h religious secular religiousProfession)

/-- ST Suppl. 40.3. Love of goods and the ordering of the end (reply 1). -/
theorem property_can_be_possessed_without_being_chosen_as_an_equal_ultimate_end
    (E : Type)
    (cleric : E)
    (possessesGoods choosesGoodsAsEqualEnd worshipUndisturbed : E → Prop)
    (goods : possessesGoods cleric ∧ ¬ choosesGoodsAsEqualEnd cleric)
    (priority : worshipUndisturbed cleric)
    : ¬ (∀ x, possessesGoods x → choosesGoodsAsEqualEnd x) ∧ worshipUndisturbed cleric := ⟨fun h => goods.2 (h cleric goods.1), priority⟩

/-- ST Suppl. 40.3. Family inheritance and tribal allotment (reply 2). -/
theorem dispersed_levitical_inheritance_is_consistent_with_the_absence_of_one_tribal_territory
    (E : Type)
    (levites : E)
    (paternalInheritance oneTribalTerritory : E → Prop)
    (privateRight : paternalInheritance levites)
    (dispersed : ¬ oneTribalTerritory levites)
    : ¬ (∀ x, paternalInheritance x → oneTribalTerritory x) := fun h => dispersed (h levites privateRight)

/-- ST Suppl. 40.3. Support and service belong to different parties (reply 3). -/
theorem the_promoting_bishops_support_obligation_is_restricted_to_need_while_the_clerics_service_obligation_remains
    (E : Type)
    (needy providedFor : E)
    (isNeedy promoted : E → Prop)
    (bishopOwesSupport owesService : E → Prop)
    (contrasting : isNeedy needy ∧ ¬ isNeedy providedFor)
    (promotion : promoted needy ∧ promoted providedFor)
    (supportRule : ∀ x, promoted x → (bishopOwesSupport x ↔ isNeedy x))
    (service : ∀ x, promoted x → owesService x)
    : bishopOwesSupport needy ∧ ¬ bishopOwesSupport providedFor ∧ owesService providedFor := ⟨(supportRule needy promotion.1).mpr contrasting.1, fun h => contrasting.2 ((supportRule providedFor promotion.2).mp h), service providedFor promotion.2⟩

end Aquinas.Supplement
