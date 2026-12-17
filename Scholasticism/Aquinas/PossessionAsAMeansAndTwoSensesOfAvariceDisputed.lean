import Scholasticism.Aquinas.TheFreeGiftItsRecipientAndTheRankOfLiberalityDisputed
import Scholasticism.Aquinas.AvariceAndWealth

namespace Aquinas.PossessionAsAMeansAndTwoSensesOfAvariceDisputed

/-- II-II.118.1, arg. 1. The opening objection relates avarice to a desire for money and the goods by which life is sustained. A fitting instance of desiring such goods defeats a condemnation of the desire without qualification. -/
theorem a_natural_need_for_external_goods_supports_wanting_them_without_settling_the_amount_to_be_wanted
    {A : Type}
    (seeksExternalGoods vicious : A → Prop)
    (provision : A)
    (subsistence : seeksExternalGoods provision)
    (measured : ¬ vicious provision) :
    ¬ (∀ a, seeksExternalGoods a → vicious a) := fun h => measured (h provision subsistence)

/-- II-II.118.1, arg. 2. The objector enumerates wrongdoing against God, another or oneself. The reply distinguishes external acquisition, inner affection and the preference of a temporal good to the eternal. -/
theorem the_division_of_wrongdoing_by_its_patient_excludes_avarice_only_given_all_three_exclusions
    {A : Type}
    (wrong againstGod againstNeighbor againstSelf : A → Prop)
    (avarice : A)
    (division : ∀ a, wrong a → againstGod a ∨ againstNeighbor a ∨ againstSelf a)
    (one : ¬ againstGod avarice)
    (two : ¬ againstNeighbor avarice)
    (three : ¬ againstSelf avarice) :
    ¬ wrong avarice := fun h => (division avarice h).elim one (fun rest => rest.elim two three)

/-- II-II.118.1, arg. 3. The objection cites Aristotle on need and age and treats the occurrence of a natural inclination as excluding fault. Its inference turns on evaluating every response to a natural need in the same way. -/
theorem the_objection_from_the_need_for_security_requires_a_natural_inclination_to_exclude_every_excess
    {A : Type}
    (respondsToNeed faulty : A → Prop)
    (desire : A)
    (naturalOrigin : respondsToNeed desire)
    (universalExemption : ∀ a, respondsToNeed a → ¬ faulty a) :
    ¬ faulty desire := universalExemption desire naturalOrigin

/-- II-II.118.1, s. c.. The contrary appeals to Hebrews 13. On its reading, a manner of living that conforms to the cited injunction excludes the acquisitive disposition the text forbids. -/
theorem hebrews_joins_the_prohibition_of_avarice_to_contentment_with_what_is_present
    {P : Type}
    (followsInjunction avaricious : P → Prop)
    (person : P)
    (compliance : followsInjunction person)
    (hebrews : ∀ p, followsInjunction p → ¬ avaricious p) :
    ¬ avaricious person := hebrews person compliance

/-- II-II.118.1, ad 1. Aquinas grants the natural desire for possessions as means and applies the argument in the answer. Exceeding the measure supplied by their end defeats the proposed claim of right order. -/
theorem desire_for_a_means_is_measured_by_the_end_so_exceeding_that_measure_is_inconsistent_with_right_order
    {A : Type}
    (excess proportional rightlyOrdered : A → Prop)
    (acquisition : A)
    (tooMuch : excess acquisition)
    (measure : ∀ a, excess a → ¬ proportional a)
    (means : ∀ a, rightlyOrdered a → proportional a) :
    ¬ rightlyOrdered acquisition := Aquinas.AvariceAndWealth.the_end_limits_the_acquisition_of_instrumental_goods excess proportional rightlyOrdered acquisition tooMuch measure means

/-- II-II.118.1, ad 2. Conservation of a fixed stock in a two-person allocation. -/
theorem in_a_fixed_stock_of_rival_goods_a_larger_share_for_one_recipient_means_a_smaller_share_for_the_other (first second firstAfter secondAfter : Nat)
    (sameStock : first + second = firstAfter + secondAfter)
    (larger : first < firstAfter) : secondAfter < second := by omega

/-- II-II.118.1, ad 3. The source speaks of persons seeking to make up a perceived deficiency. Aquinas measures this response by reason. An excessive response is possible even where the need motivating it is genuine. -/
theorem need_can_explain_a_desire_for_security_without_removing_the_requirement_of_proportion
    {A : Type}
    (naturalNeed exceedsMeasure proportionate : A → Prop)
    (desire : A)
    (need : naturalNeed desire)
    (excess : exceedsMeasure desire)
    (rule : ∀ a, exceedsMeasure a → ¬ proportionate a) :
    naturalNeed desire ∧ ¬ proportionate desire := ⟨need,rule desire excess⟩

/-- II-II.118.2, arg. 1. The objector cites Augustine’s broad usage and the description of sin through abandonment of the unchangeable good. This yields generality for that reading of the word. -/
theorem augustines_general_sense_of_avarice_follows_any_inordinate_attachment_to_a_changeable_good
    {A : Type}
    (sinful attachesInordinately avariceBroad : A → Prop)
    (aversion : ∀ a, sinful a → attachesInordinately a)
    (augustine : ∀ a, attachesInordinately a → avariceBroad a) :
    ∀ a, sinful a → avariceBroad a := fun a h => augustine a (aversion a h)

/-- II-II.118.2, arg. 2. The objection takes silver or money in the broad sense of transferable external wealth. The preceding question supplies an explicit counterexample to treating everything so described as coin. -/
theorem isidores_account_of_pecunia_can_cover_goods_measurable_by_currency_without_reducing_them_to_coinage
    {G : Type}
    (measurable pecunia coin : G → Prop)
    (thing : G)
    (measure : measurable thing)
    (terminology : ∀ g, measurable g → pecunia g)
    (notCurrency : ¬ coin thing) :
    ∃ g, pecunia g ∧ ¬ coin g := Aquinas.TheProperUseOfWealthAndTheGiversDispositionDisputed.a_good_measurable_in_money_can_belong_to_the_broad_sense_of_wealth_without_being_coin measurable pecunia coin thing measure terminology notCurrency

/-- II-II.118.2, arg. 3. The objector reads the Gloss on Romans 7 alongside the commandment in Exodus 20. The inference needs the general sense of inordinate desire in the first text to equal the narrower sense in the second. -/
theorem the_gloss_on_romans_yields_universality_for_specific_avarice_only_after_the_two_senses_of_desire_are_identified
    {A : Type}
    (sin broadCoveting narrowAvarice : A → Prop)
    (gloss : ∀ a, sin a → broadCoveting a)
    (identification : ∀ a, broadCoveting a → narrowAvarice a) :
    ∀ a, sin a → narrowAvarice a := fun a h => identification a (gloss a h)

/-- II-II.118.2, s. c.. The contrary cites Romans 1. The inference uses the enumeration as evidence for a specific application of the word, consistently with the wider Augustinian use. -/
theorem pauls_enumeration_in_romans_places_avarice_alongside_other_particular_faults
    {V : Type}
    (individuallyListed treatedAsParticular : V → Prop)
    (avarice : V)
    (paulineList : individuallyListed avarice)
    (enumeration : ∀ v, individuallyListed v → treatedAsParticular v) :
    treatedAsParticular avarice := enumeration avarice paulineList

/-- II-II.118.2, ad 2. Aquinas distinguishes a good obtainable with money from the aspect under which a person desires it. The earlier strict-object theorem applies to the desire for honor considered in this respect. -/
theorem something_purchasable_can_be_desired_for_honor_or_pleasure_without_being_desired_as_wealth
    {A : Type}
    (inordinate seeksWealth strictAvarice : A → Prop)
    (ambition : A)
    (disorder : inordinate ambition)
    (otherAspect : ¬ seeksWealth ambition)
    (specification : ∀ a, strictAvarice a → seeksWealth a) :
    ∃ a, inordinate a ∧ ¬ strictAvarice a := Aquinas.AvariceAndWealth.avarice_in_its_strict_sense_has_a_more_specific_object_than_any_inordinate_desire inordinate seeksWealth strictAvarice ambition disorder otherAspect specification

/-- II-II.118.2, ad 3. The reply interprets the Gloss as using concupiscence generally. The prohibition can extend to the other goods sought through possessions under that reading. -/
theorem a_general_sense_of_coveting_can_extend_from_possessions_to_goods_obtainable_through_possessions
    {G : Type}
    (obtainedThroughPossessions desiredInordinately coveredByProhibition : G → Prop)
    (desiredEnd : G)
    (means : obtainedThroughPossessions desiredEnd)
    (disorder : desiredInordinately desiredEnd)
    (gloss : ∀ g, obtainedThroughPossessions g → desiredInordinately g → coveredByProhibition g) :
    coveredByProhibition desiredEnd := gloss desiredEnd means disorder

/-- II-II.118.3, arg. 1. The objector invokes Chrysostom on Matthew 5 and Aristotle’s special justice. Aquinas distinguishes the senses in which acquisitiveness can oppose each virtue. -/
theorem opposition_to_particular_justice_excludes_opposition_to_liberality_only_under_an_exclusivity_assumption
    {V : Type}
    (opposesJustice opposesLiberality : V → Prop)
    (avarice : V)
    (authorities : opposesJustice avarice)
    (exclusion : ∀ v, opposesJustice v → ¬ opposesLiberality v) :
    ¬ opposesLiberality avarice := exclusion avarice authorities

/-- II-II.118.3, arg. 2. The objector takes the measure in acquisition and retention to be the one justice establishes. The proof isolates the legal-debt qualification made in the reply. -/
theorem an_excess_in_holdings_falls_under_justice_if_it_exceeds_the_measure_of_what_is_owed
    {A : Type}
    (exceedsHoldings exceedsAnothersDue againstJustice : A → Prop)
    (acquisition : A)
    (excess : exceedsHoldings acquisition)
    (allegedMeasure : ∀ a, exceedsHoldings a → exceedsAnothersDue a)
    (justice : ∀ a, exceedsAnothersDue a → againstJustice a) :
    againstJustice acquisition := justice acquisition (allegedMeasure acquisition excess)

/-- II-II.118.3, arg. 3. Aristotle describes liberality between two opposite vices and describes a gain at another’s expense under justice. The objection would identify these two descriptions of the relevant extreme. -/
theorem the_objection_from_a_missing_opposite_vice_depends_on_using_the_same_sense_of_avarice
    {V : Type}
    (opposedToLiberality hasOppositeVice : V → Prop)
    (avarice : V)
    (mean : ∀ v, opposedToLiberality v → hasOppositeVice v)
    (justiceReading : ¬ hasOppositeVice avarice) :
    ¬ opposedToLiberality avarice := fun h => justiceReading (mean avarice h)

/-- II-II.118.3, s. c.. The contrary quotes Ecclesiastes 5 on the lover of wealth who is never satisfied. That description concerns the inner affection and can be applied independently of taking another’s goods. -/
theorem the_unsatisfied_attachment_in_ecclesiastes_opposes_liberality_as_moderation_of_desire
    {A : Type}
    (unsatisfied excessive opposedToLiberality : A → Prop)
    (desire : A)
    (ecclesiastes : unsatisfied desire)
    (reading : ∀ a, unsatisfied a → excessive a)
    (moderation : ∀ a, excessive a → opposedToLiberality a) :
    opposedToLiberality desire := moderation desire (reading desire ecclesiastes)

/-- II-II.118.3, ad 1. Aquinas assigns Chrysostom’s opposition to justice to the first sense and Aristotle’s illiberality to the second. An inner excess can be present in someone who has taken no one else’s property. -/
theorem the_authorities_on_justice_and_aristotles_illiberality_can_address_distinct_aspects_of_attachment
    {A : Type}
    (excessive opposesLiberality takesAnotherGood : A → Prop)
    (attachment : A)
    (passion : excessive attachment)
    (virtue : ∀ a, excessive a → opposesLiberality a)
    (property : ¬ takesAnotherGood attachment) :
    ∃ a, opposesLiberality a ∧ ¬ takesAnotherGood a := Aquinas.AvariceAndWealth.immoderate_attachment_to_wealth_can_occur_without_taking_anothers_property excessive opposesLiberality takesAnotherGood attachment passion virtue property

/-- II-II.118.3, ad 2. The reply contrasts the legal debt regulating taking and retaining what is another’s with the moral measure of liberality. A person may comply with the first condition while failing the second. -/
theorem respecting_anothers_legal_title_and_moderating_ones_own_attachment_are_distinct_measures
    {A : Type}
    (respectsTitle affectionMeasured : A → Prop)
    (person : A)
    (justice : respectsTitle person)
    (avariciousDesire : ¬ affectionMeasured person) :
    ¬ (∀ a, respectsTitle a → affectionMeasured a) := fun h => avariciousDesire (h person justice)

/-- II-II.118.3, ad 3. Aquinas distinguishes the counterpart in a division of goods from the opposite vice. The person deprived can suffer a loss without committing the wrong. Under the affectional description prodigality supplies an opposite vice. -/
theorem receiving_less_than_ones_due_is_a_loss_without_necessarily_being_a_fault_of_the_recipient
    {P : Type}
    (receivesTooLittle suffersLoss atFault : P → Prop)
    (deprived : P)
    (shortfall : receivesTooLittle deprived)
    (injury : ∀ p, receivesTooLittle p → suffersLoss p)
    (innocent : ¬ atFault deprived) :
    ∃ p, suffersLoss p ∧ ¬ atFault p := ⟨deprived,injury deprived shortfall,innocent⟩

end Aquinas.PossessionAsAMeansAndTwoSensesOfAvariceDisputed
