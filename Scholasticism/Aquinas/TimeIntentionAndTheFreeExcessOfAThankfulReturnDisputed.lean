import Scholasticism.Aquinas.ParticularBenefactorsTwoMeasuresOfGiftAndTheRecipientsWillDisputed

namespace Aquinas.TimeIntentionAndTheFreeExcessOfAThankfulReturnDisputed

/-- II-II.106.4, arg. 1. The objector identifies absence of a fixed deadline with an obligation of immediate payment. The inference concerning a grateful return supposes a legal rule extends to this moral debt. -/
theorem the_rule_for_an_undated_debt_reaches_a_gift_only_if_it_applies_to_debts_of_gratitude
    {D : Type}
    (lacksDeadline immediatelyDue : D → Prop)
    (debtOfGratitude : D)
    (noTerm : lacksDeadline debtOfGratitude)
    (generalization : ∀ d, lacksDeadline d → immediatelyDue d) :
    immediatelyDue debtOfGratitude := generalization debtOfGratitude noTerm

/-- II-II.106.4, arg. 2. The objection takes prompt action as a sign of heightened fervor and fervor as a reason for praise. It must identify haste in the particular case with the relevant kind of fervor. -/
theorem greater_fervor_recommends_immediate_action_only_if_immediacy_is_a_sign_of_well_ordered_fervor
    {A : Type}
    (swift fervent praiseworthy : A → Prop)
    (repayment : A)
    (immediate : swift repayment)
    (signRule : ∀ a, swift a → fervent a)
    (ranking : ∀ a, fervent a → praiseworthy a) :
    praiseworthy repayment := ranking repayment (signRule repayment immediate)

/-- II-II.106.4, arg. 3. The objector cites Seneca’s prompt benefactor. Equal readiness to give and return need not place a benefit and its return on the same date, as the recipient’s circumstances may differ. -/
theorem matching_the_givers_promptness_implies_the_same_time_of_return_only_if_suitable_times_coincide
    {T : Type}
    (fittingToGive fittingToReturn : T → Prop)
    (now : T)
    (origin : fittingToGive now)
    (wrongTimeForReturn : ¬ fittingToReturn now) :
    ¬ (∀ t, fittingToGive t → fittingToReturn t) := fun h => wrongTimeForReturn (h now origin)

/-- II-II.106.4, s. c.. The contrary contrasts a wish to be free of debt with a grateful response. A hasty transfer made from the former motive defeats the claim that speed alone attests gratitude. -/
theorem senecas_hasty_debtor_supplies_a_case_where_speed_alone_is_no_sign_of_gratitude
    {A : Type}
    (quick expressesGratitude : A → Prop)
    (hurriedSettlement : A)
    (haste : quick hurriedSettlement)
    (motive : ¬ expressesGratitude hurriedSettlement) :
    ¬ (∀ a, quick a → expressesGratitude a) := fun h => motive (h hurriedSettlement haste)

/-- II-II.106.4, ad 1. Aquinas distinguishes the due time of a moral return from the legal case of retaining another’s property against the owner’s will. The article’s two conditions show that immediate acknowledgment need not entail immediate repayment. -/
theorem an_obligation_to_acknowledge_a_gift_now_and_to_wait_for_a_fitting_material_return_are_compatible
    {T : Type}
    (owesAcknowledgment suitableForReturn owesImmediateGift : T → Prop)
    (now : T)
    (thanks : owesAcknowledgment now)
    (untimely : ¬ suitableForReturn now)
    (dueTime : ∀ t, owesImmediateGift t → suitableForReturn t) :
    owesAcknowledgment now ∧ ¬ owesImmediateGift now := Aquinas.GratitudeAndBenefit.prompt_gratitude_of_will_can_precede_a_suitable_material_return owesAcknowledgment suitableForReturn owesImmediateGift now thanks untimely dueTime

/-- II-II.106.4, ad 2. The reply subjects fervor to practical reason. When premature action violates its temporal condition, the mere presence of fervor does not suffice for praise. -/
theorem enthusiasm_that_anticipates_the_fitting_time_can_fail_the_condition_of_reasonable_fervor
    {A : Type}
    (fervent fittingTime praiseworthy : A → Prop)
    (premature : A)
    (enthusiasm : fervent premature)
    (early : ¬ fittingTime premature)
    (measure : ∀ a, praiseworthy a → fittingTime a) :
    fervent premature ∧ ¬ praiseworthy premature := ⟨enthusiasm, fun h => early (measure premature h)⟩

/-- II-II.106.4, ad 3. Aquinas applies one principle to the original benefit and its return. Each may have its own fitting occasion, after which one ought no longer to delay. -/
theorem the_shared_norm_of_promptness_for_giving_and_returning_begins_at_each_acts_appropriate_time
    {A T : Type}
    (fittingAt noFurtherDelay : A → T → Prop)
    (gift returnGift : A)
    (first later : T)
    (originalTime : fittingAt gift first)
    (returnTime : fittingAt returnGift later)
    (promptness : ∀ a t, fittingAt a t → noFurtherDelay a t) :
    noFurtherDelay gift first ∧ noFurtherDelay returnGift later := ⟨promptness gift first originalTime, promptness returnGift later returnTime⟩

/-- II-II.106.5, arg. 1. The objection focuses on the external effect of beneficium. An inference about the entire ground of gratitude additionally requires that nothing in the giver’s intention distinguish equal effects. -/
theorem the_etymological_appeal_to_a_benefit_as_a_deed_needs_an_exhaustive_account_of_what_is_morally_assessed
    {G M I : Type}
    (effect : G → M)
    (intention : G → I)
    (first second : G)
    (equalEffects : effect first = effect second)
    (differentWill : intention first ≠ intention second) :
    ¬ (∀ a b, effect a = effect b → intention a = intention b) := Aquinas.GratitudeAndBenefit.equal_transfers_can_differ_in_generosity_of_intention effect intention first second equalEffects differentWill

/-- II-II.106.5, arg. 2. The objection argues from gratitude’s relation to justice to the equality of external things. Its inference assumes every related virtue measures repayment by amount in the same way. -/
theorem the_equality_rule_of_justice_reaches_gratitude_only_if_its_annexed_parts_inherit_the_same_measure
    {V : Type}
    (annexedToJustice measuresExternalEquality : V → Prop)
    (gratitude : V)
    (classification : annexedToJustice gratitude)
    (inheritance : ∀ v, annexedToJustice v → measuresExternalEquality v) :
    measuresExternalEquality gratitude := inheritance gratitude classification

/-- II-II.106.5, arg. 3. The objection assigns direct knowledge of the human heart to God. For the further inference to human ignorance it needs a principle disallowing knowledge through signs. -/
theorem absence_of_direct_access_to_the_givers_heart_does_not_yet_exclude_every_inference_about_intention
    {P : Type}
    (knowsDirectly canInferFromSigns : P → Prop)
    (observer : P)
    (noImmediateAccess : ¬ knowsDirectly observer)
    (evidence : canInferFromSigns observer) :
    ¬ (∀ p, canInferFromSigns p → knowsDirectly p) := fun h => noImmediateAccess (h observer evidence)

/-- II-II.106.5, s. c.. The contrary compares a small but willingly made gift with another of greater size. A reversed ordering in the debt of gratitude refutes an invariant ranking by material amount. -/
theorem senecas_small_gift_freely_given_tests_a_measure_based_only_on_the_external_amount
    {G : Type}
    (largerMaterial greaterDebt : G → G → Prop)
    (small great : G)
    (amount : largerMaterial great small)
    (liberality : greaterDebt small great)
    (orderRule : ∀ a b, greaterDebt a b → ¬ greaterDebt b a) :
    ¬ (∀ a b, largerMaterial a b → greaterDebt a b) := fun h => orderRule small great liberality (h great small amount)

/-- II-II.106.5, ad 1. Aquinas cites Seneca on the giver’s mind. The classification of a benefit as a praiseworthy act uses its voluntary character, so producing an external advantage without the relevant will is insufficient. -/
theorem a_benefits_external_effect_and_the_will_that_specifies_it_as_generous_are_two_aspects_of_one_gift
    {A : Type}
    (producesAdvantage generousWill praiseworthyGift : A → Prop)
    (unintendedBenefit : A)
    (effect : producesAdvantage unintendedBenefit)
    (noIntention : ¬ generousWill unintendedBenefit)
    (formalGround : ∀ a, praiseworthyGift a → generousWill a) :
    producesAdvantage unintendedBenefit ∧ ¬ praiseworthyGift unintendedBenefit := ⟨effect, fun h => noIntention (formalGround unintendedBenefit h)⟩

/-- II-II.106.5, ad 2. The reply recalls the distinction between an annexed part and a species of a genus. Where a moral debt is recognized in the absence of a contract one cannot infer legal liability from the corresponding duty of gratitude. -/
theorem classification_by_reduction_to_justice_does_not_make_gratitude_a_species_of_strict_exchange
    {D : Type}
    (moralDebt legalDebt : D → Prop)
    (gift : D)
    (gratitude : moralDebt gift)
    (noContract : ¬ legalDebt gift) :
    ¬ (∀ d, moralDebt d → legalDebt d) := fun h => noContract (h gift gratitude)

/-- II-II.106.5, ad 3. The reply distinguishes immediate divine knowledge of affection from an observer’s access through the manner of giving. On the evidence premise, lack of direct access does not rule out a sign of goodwill. -/
theorem prompt_and_joyful_giving_can_be_observed_as_a_sign_without_direct_knowledge_of_the_heart
    {A : Type}
    (givenJoyfully signOfGoodwill directInsight : A → Prop)
    (gift : A)
    (manner : givenJoyfully gift)
    (evidence : ∀ a, givenJoyfully a → signOfGoodwill a)
    (indirect : ¬ directInsight gift) :
    signOfGoodwill gift ∧ ¬ directInsight gift := ⟨evidence gift manner, indirect⟩

/-- II-II.106.6, arg. 1. Aquinas’s objector cites life and existence received from parents. If equality is beyond the child’s means, a strictly larger material return is also beyond those means under the assumed ordering. -/
theorem the_parental_example_defeats_an_unqualified_demand_for_a_materially_larger_return
    {G : Type}
    (feasibleLarge feasibleEqual : G → Prop)
    (parentalGift : G)
    (unrepayable : ¬ feasibleEqual parentalGift)
    (downward : ∀ g, feasibleLarge g → feasibleEqual g) :
    ¬ feasibleLarge parentalGift := fun h => unrepayable (downward parentalGift h)

/-- II-II.106.6, arg. 2. This models the absence of a last term in the proposed succession. -/
theorem every_positive_surplus_can_be_the_beginning_of_a_further_return_without_a_largest_finite_payment : ¬ ∃ largest : Nat, ∀ next : Nat, next ≤ largest := by
  rintro ⟨largest, upper⟩
  have impossible := upper (largest + 1)
  omega

/-- II-II.106.6, arg. 3. The objection extends the cardinal virtue’s equality of things to every grateful return. On that extra premise, a surplus would indeed violate the proposed measure. -/
theorem an_excess_of_material_amount_violates_gratitude_only_if_equality_of_external_things_is_its_measure
    {A : Type}
    (excessAmount violatesDueMeasure : A → Prop)
    (returnGift : A)
    (greater : excessAmount returnGift)
    (equalityAssumed : ∀ a, excessAmount a → violatesDueMeasure a) :
    violatesDueMeasure returnGift := equalityAssumed returnGift greater

/-- II-II.106.6, s. c. The positive surplus is a witness for the second initiative in the quantitative illustration. -/
theorem aristotles_initiative_after_repayment_corresponds_to_a_positive_free_surplus_in_the_quantitative_example (gift returned : Nat) (more : gift < returned) :
    ∃ surplus : Nat, 0 < surplus ∧ returned = gift + surplus :=
  (Aquinas.GratitudeAndBenefit.a_return_beyond_equivalence_contains_a_positive_free_excess gift returned).mp more

/-- II-II.106.6, ad 1. Aquinas distinguishes the material effect of parental beneficence from the affection of giver and recipient. A willing child can meet what can be done in gratitude even where material equivalence is impossible. -/
theorem the_inability_to_return_the_gift_of_life_in_kind_need_not_exclude_a_grateful_will
    {P : Type}
    (canEqualMaterialReturn willingToReturn : P → Prop)
    (child : P)
    (parentalGift : ¬ canEqualMaterialReturn child)
    (will : willingToReturn child) :
    ¬ (∀ p, willingToReturn p → canEqualMaterialReturn p) := fun h => parentalGift (h child will)

/-- II-II.106.6, ad 2. Aquinas appeals to the continuing debt of love in Romans 13. The fact that someone has performed a return on one occasion therefore need not mean that every future obligation of gratitude has ended. -/
theorem an_ongoing_obligation_from_charity_is_compatible_with_a_finite_act_of_repayment
    {T : Type}
    (returnMade debtOfLoveContinues : T → Prop)
    (occasion : T)
    (recompense : returnMade occasion)
    (charity : debtOfLoveContinues occasion) :
    ¬ (∀ t, returnMade t → ¬ debtOfLoveContinues t) := fun h => h occasion recompense charity

/-- II-II.106.6, ad 3. Aquinas matches a freely initiated benefit with a freely offered return. Where the latter includes an additional voluntary gift, likeness of will can coexist with inequality of amounts. -/
theorem a_material_surplus_can_express_equality_of_generous_readiness_between_giver_and_recipient
    {G M I : Type}
    (amount : G → M)
    (willingDisposition : G → I)
    (gift returnGift : G)
    (excess : amount gift ≠ amount returnGift)
    (sameReadiness : willingDisposition gift = willingDisposition returnGift) :
    ¬ (∀ a b, willingDisposition a = willingDisposition b → amount a = amount b) := fun h => excess (h gift returnGift sameReadiness)

end Aquinas.TimeIntentionAndTheFreeExcessOfAThankfulReturnDisputed
