import Scholasticism.Aquinas.EtymologyDueCircumstancesAndMultipleFailuresDisputed
import Scholasticism.Aquinas.UndueFormsOfWorship
import Scholasticism.Aquinas.MoralCeremonialObligation

namespace Aquinas.TimeOfASignAndProportionToTheEndOfWorshipDisputed

/-- II-II.93.1, arg. 1. The objection cites Joel 2 on calling upon the Lord. Its universal application assumes that every outward mode of worship is an instance of invoking in the requisite sense. -/
theorem joels_promise_reaches_every_outward_rite_only_if_every_such_rite_counts_as_the_invocation_named
    {A : Type}
    (outwardWorship invokesAsJoelMeans underPromise : A → Prop)
    (joel : ∀ a, invokesAsJoelMeans a → underPromise a)
    (broadReading : ∀ a, outwardWorship a → invokesAsJoelMeans a) :
    ∀ a, outwardWorship a → underPromise a := fun a h => joel a (broadReading a h)

/-- II-II.93.1, arg. 2. The objector appeals to Jacob in Genesis 28. The Prima Secundae distinction about worship before Moses confirms the limited fact from which a separate argument for permission in every later age would have to proceed. -/
theorem jacobs_vow_precedes_mosaic_legislation_so_its_example_does_not_alone_determine_later_permission
    {R : Type}
    (worship prescribedByMoses mosaicPrecept : R → Prop)
    (jacobsOffering : R)
    (genesis : worship jacobsOffering)
    (priority : ¬ prescribedByMoses jacobsOffering)
    (enactment : ∀ r, mosaicPrecept r → prescribedByMoses r) :
    worship jacobsOffering ∧ ¬ mosaicPrecept jacobsOffering := Aquinas.MoralCeremonialObligation.worship_can_precede_ceremonial_legislation worship prescribedByMoses mosaicPrecept jacobsOffering genesis priority enactment

/-- II-II.93.1, arg. 3. The objection cites Gregory’s instruction to Augustine of Canterbury. Toleration of distinct local rites supports a range of permissible choices, while a universal conclusion requires every rite to be in that range. -/
theorem gregorys_permission_to_choose_among_recognized_customs_has_a_domain_smaller_than_all_possible_rites
    {R : Type}
    (acceptedCustom permitted : R → Prop)
    (roman gallican : R)
    (romanCustom : acceptedCustom roman)
    (gallicanCustom : acceptedCustom gallican)
    (difference : roman ≠ gallican)
    (gregory : ∀ r, acceptedCustom r → permitted r) :
    ∃ r s, permitted r ∧ permitted s ∧ r ≠ s := ⟨roman, gallican, gregory roman romanCustom, gregory gallican gallicanCustom, difference⟩

/-- II-II.93.1, s. c.. Aquinas cites Augustine on Galatians. The previously formalized principle of Christian fulfillment limits the argument to a sign interpreted as still professing the event to be future after its fulfillment. -/
theorem augustines_contrary_turns_on_the_temporal_claim_ascribed_to_the_rite_in_his_christian_reading
    {R : Type}
    (professesStillFuture appropriateAfterFulfillment : R → Prop)
    (specifiedRite : R)
    (attributedMeaning : professesStillFuture specifiedRite)
    (temporalTruth : ∀ r, appropriateAfterFulfillment r → ¬ professesStillFuture r) :
    ¬ appropriateAfterFulfillment specifiedRite := Aquinas.MoralCeremonialObligation.a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled professesStillFuture appropriateAfterFulfillment specifiedRite attributedMeaning temporalTruth

/-- II-II.93.1, ad 1. Aquinas joins Joel 2 to John 4. If invoking in the specified sense requires truthful worship, a rite signifying what is false falls outside the antecedent of Joel’s promise. -/
theorem the_reply_to_joel_reads_saving_invocation_through_johns_requirement_of_truth
    {A : Type}
    (invokesInSavingSense worshipsInTruth expressesFalsehood : A → Prop)
    (rite : A)
    (misrepresentation : expressesFalsehood rite)
    (incompatible : ∀ a, expressesFalsehood a → ¬ worshipsInTruth a)
    (john : ∀ a, invokesInSavingSense a → worshipsInTruth a) :
    ¬ invokesInSavingSense rite := fun h => incompatible rite misrepresentation (john rite h)

/-- II-II.93.1, ad 2. Aquinas distinguishes inward instruction before the legislation from subsequently promulgated commands. Identity of the one honored leaves room for a difference in the norm governing a rite. -/
theorem the_same_recipient_of_worship_does_not_make_the_mode_of_instruction_identical_across_epochs
    {E P : Type}
    (recipient : E → P)
    (receivesExternalPrecept : E → Prop)
    (earlier later : E)
    (sameGod : recipient earlier = recipient later)
    (beforeLaw : ¬ receivesExternalPrecept earlier)
    (promulgation : receivesExternalPrecept later) :
    recipient earlier = recipient later ∧ earlier ≠ later := ⟨sameGod, fun e => beforeLaw (e ▸ promulgation)⟩

/-- II-II.93.1, ad 3. The reply grants the plurality of received rites and qualifies it by truthfulness. The plurality of admissible customs therefore excludes a rule that all truthful rites are identical. -/
theorem roman_and_gallican_customs_can_both_preserve_truth_while_remaining_different_customs
    {R : Type}
    (conformsToTruth : R → Prop)
    (roman gallican : R)
    (first : conformsToTruth roman)
    (second : conformsToTruth gallican)
    (diversity : roman ≠ gallican) :
    ¬ (∀ r s, conformsToTruth r → conformsToTruth s → r = s) := fun h => diversity (h roman gallican first second)

/-- II-II.93.2, arg. 1. The objection invokes Sirach 43. On the premise that all human offerings fall short of what God deserves, no such offering can exceed that measure. -/
theorem sirachs_statement_about_the_greatness_of_god_excludes_exceeding_what_is_owed_in_absolute_quantity
    {A : Type}
    (humanOffering fallsShort exceedsAbsoluteDebt : A → Prop)
    (sirach : ∀ a, humanOffering a → fallsShort a)
    (orderRule : ∀ a, fallsShort a → ¬ exceedsAbsoluteDebt a) :
    ¬ (∃ a, humanOffering a ∧ exceedsAbsoluteDebt a) := fun ⟨a, offered, excess⟩ => orderRule a (sirach a offered) excess

/-- II-II.93.2, arg. 2. The objection compares faith, hope and charity with their exterior profession. The inference transfers a measure of interior worship to its sign, which requires a separate relation. -/
theorem absence_of_excess_in_interior_virtues_passes_to_a_sign_only_if_the_sign_has_the_same_measure
    {A : Type}
    (excessInExternalAct entailsInteriorExcess : A → Prop)
    (rite : A)
    (interiorMeasure : ¬ entailsInteriorExcess rite)
    (assertedTransfer : ∀ r, excessInExternalAct r → entailsInteriorExcess r) :
    ¬ excessInExternalAct rite := fun h => interiorMeasure (assertedTransfer rite h)

/-- II-II.93.2, arg. 3. The objection reasons from the divine origin of everything one offers. To establish the fittingness of every practice it would also need that origin to guarantee proportionate use. -/
theorem the_origin_of_all_goods_in_divine_gift_does_not_decide_whether_each_use_serves_the_end_of_worship
    {A : Type}
    (usesReceivedGood useProportionate : A → Prop)
    (practice : A)
    (gift : usesReceivedGood practice)
    (misplaced : ¬ useProportionate practice) :
    ¬ (∀ a, usesReceivedGood a → useProportionate a) := fun h => misplaced (h practice gift)

/-- II-II.93.2, s. c.. The contrary cites Augustine on the use of Scripture. A fiction associated with an otherwise sacred text may still be rejected. Its association therefore cannot suffice to secure its acceptance. -/
theorem augustines_rejection_of_superstitious_fictions_distinguishes_a_human_addition_from_its_scriptural_setting
    {A : Type}
    (associatedWithScripture accepted : A → Prop)
    (fiction : A)
    (setting : associatedWithScripture fiction)
    (augustine : ¬ accepted fiction) :
    ¬ (∀ a, associatedWithScripture a → accepted a) := fun h => augustine (h fiction setting)

/-- II-II.93.2, ad 1. The reply makes explicit the restriction in glorifying God. An act outside that end cannot be required on the sole ground that people should give glory as far as they can. -/
theorem the_command_to_glorify_god_presupposes_that_the_proposed_act_actually_contributes_to_that_end
    {A : Type}
    (commandedAsGlorification contributesToGlory : A → Prop)
    (unrelatedAct : A)
    (lack : ¬ contributesToGlory unrelatedAct)
    (scope : ∀ a, commandedAsGlorification a → contributesToGlory a) :
    ¬ commandedAsGlorification unrelatedAct := fun h => lack (scope unrelatedAct h)

/-- II-II.93.2, ad 2. Aquinas’s prior measure of the exterior observance applies to an act outside the interior end. The formal conclusion distinguishes failure of proportion from excess in absolute amount. -/
theorem the_exterior_sign_and_the_interior_end_do_not_have_identical_conditions_of_proportion
    {A : Type}
    (achievesInteriorEnd proportionateToEnd excessiveInAmount : A → Prop)
    (practice : A)
    (exteriorOnly : ¬ achievesInteriorEnd practice)
    (relation : ∀ a, proportionateToEnd a → achievesInteriorEnd a)
    (limited : ¬ excessiveInAmount practice) :
    ¬ proportionateToEnd practice ∧ ¬ excessiveInAmount practice := Aquinas.UndueFormsOfWorship.an_outward_observance_can_be_superfluous_relative_to_its_end achievesInteriorEnd proportionateToEnd excessiveInAmount practice exteriorOnly relation limited

/-- II-II.93.2, ad 3. The reply confines the objection to absolute quantity. Failure of proportion in an act that does not exceed what is absolutely owed makes the two notions extensionally distinct. -/
theorem absolute_quantity_and_proportion_give_different_tests_for_superfluity
    {A : Type}
    (superfluousByProportion exceedsAbsoluteDebt : A → Prop)
    (observance : A)
    (relative : superfluousByProportion observance)
    (absoluteLimit : ¬ exceedsAbsoluteDebt observance) :
    ¬ (∀ a, superfluousByProportion a ↔ exceedsAbsoluteDebt a) := fun h => absoluteLimit ((h observance).1 relative)

end Aquinas.TimeOfASignAndProportionToTheEndOfWorshipDisputed
