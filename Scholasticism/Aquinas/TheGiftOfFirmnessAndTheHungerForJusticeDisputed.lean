import Scholasticism.Aquinas.MoralGifts
import Scholasticism.Aquinas.TheStrengthOfAnImpedimentAndTheMeasureOfPersistenceDisputed

namespace Aquinas.TheGiftOfFirmnessAndTheHungerForJusticeDisputed

/-- II-II.139.1, arg. 1. The objector presupposes that virtues and gifts are distinct. The earlier account proves this distinction from rational direction and the Spirit’s inspiration. It permits Aquinas to distinguish the two habits that receive this name. -/
theorem the_distinction_of_gift_and_virtue_is_preserved_under_the_common_name_fortitude_by_distinguishing_their_movers
    {H P : Type}
    (mover : H → P)
    (gift virtue : H)
    (spirit reason : P)
    (inspiration : mover gift = spirit)
    (rationalDirection : mover virtue = reason)
    (distinct : spirit ≠ reason) :
    gift ≠ virtue := Aquinas.MoralGifts.distinct_movers_explain_the_distinction_of_gifts mover gift virtue spirit reason inspiration rationalDirection distinct

/-- II-II.139.1, arg. 2. The objection reasons from the passing of fearful adversity in heaven. Its force reaches the present earthly act. It rules out the gift itself only if continuing under exactly this matter is necessary to the gift. -/
theorem gregorys_description_of_confidence_in_adversity_rules_out_that_earthly_act_where_there_is_no_adversity
    {P : Type}
    (inAdversity confidenceAgainstAdversity hasGift : P → Prop)
    (blessed : P)
    (peace : ¬ inAdversity blessed)
    (earthly : ∀ p, confidenceAgainstAdversity p → inAdversity p)
    (identicalExercise : ∀ p, hasGift p → confidenceAgainstAdversity p) :
    ¬ hasGift blessed := fun h => peace (earthly blessed (identicalExercise blessed h))

/-- II-II.139.1, arg. 3. The objector relates Augustine’s withdrawal from destructive pleasures to temperance. Excluding fortitude would additionally require that no such withdrawal be an arduous good work. -/
theorem augustines_separation_from_harmful_pleasures_yields_an_exclusive_place_under_temperance_only_if_one_act_has_a_single_formal_description
    {A : Type}
    (restrainsPleasure arduousWork : A → Prop)
    (act : A)
    (augustine : restrainsPleasure act)
    (soleAspect : ∀ a, restrainsPleasure a → ¬ arduousWork a) :
    ¬ arduousWork act := soleAspect act augustine

theorem the_office_ascribed_to_fortitude_in_the_enumeration_of_isaiah_is_distinct_in_the_earlier_table_of_seven_gifts (office : Aquinas.MoralGifts.Office)
    (assignment : Aquinas.MoralGifts.giftFor office = .fortitude) :
    office = .firmnessInDanger :=
  Aquinas.MoralGifts.seven_gifts_have_distinct_offices office .firmnessInDanger assignment

/-- II-II.139.1, ad 1. Aquinas assigns the virtue steadfastness in facing danger and the gift confidence in ultimate deliverance. A case of bearing a temporal loss demonstrates why this confidence cannot be inferred to guarantee every intervening outcome. -/
theorem firmness_in_present_adversity_does_not_establish_that_every_temporal_danger_will_be_escaped
    {P : Type}
    (steadfast escapesEveryTemporalLoss trustsUltimateEnd : P → Prop)
    (witness : P)
    (firm : steadfast witness)
    (temporalLoss : ¬ escapesEveryTemporalLoss witness)
    (ultimate : trustsUltimateEnd witness) :
    trustsUltimateEnd witness ∧ ¬ (∀ p, steadfast p → escapesEveryTemporalLoss p) := ⟨ultimate,fun h => temporalLoss (h witness firm)⟩

/-- II-II.139.1, ad 2. The reply places the final exercise of this gift in the enjoyment of complete security. The earlier proof about the gifts in glory retains the motion’s formal principle while earthly material passes. -/
theorem receptivity_to_the_spirit_can_remain_in_glory_without_an_earthly_adversity_to_overcome
    {P : Type}
    (subjectToGod followsSpirit facesAdversity : P → Prop)
    (blessed : P)
    (consummation : subjectToGod blessed)
    (direction : ∀ p, subjectToGod p → followsSpirit p)
    (peace : ¬ facesAdversity blessed) :
    followsSpirit blessed ∧ ¬ facesAdversity blessed := Aquinas.MoralGifts.the_essence_of_a_gift_remains_in_glory subjectToGod followsSpirit facesAdversity blessed consummation direction peace

/-- II-II.139.1, ad 3. Aquinas includes any arduous good work within the relevant comparison and assigns a directive role to counsel. The earlier account of the gift of counsel supplies the inference from higher guidance to improved practical direction in this case. -/
theorem the_gift_of_counsel_can_direct_the_choice_of_the_arduous_good_that_fortitude_executes
    {A : Type}
    (divinelyGuided orderedByHigherRule betterDirected : A → Prop)
    (arduousWork : A)
    (counsel : divinelyGuided arduousWork)
    (higher : ∀ a, divinelyGuided a → orderedByHigherRule a)
    (practical : ∀ a, orderedByHigherRule a → betterDirected a) :
    betterDirected arduousWork := Aquinas.PrudenceGiftOfCounsel.guidance_by_a_higher_rule_can_perfect_practical_reason divinelyGuided orderedByHigherRule betterDirected arduousWork counsel higher practical

theorem an_affinity_between_piety_and_justice_does_not_force_the_same_correspondence_as_the_order_of_the_beatitudes : ∃ byObject byOrder : Bool → Nat, byObject false = byObject true ∧ byOrder false ≠ byOrder true :=
  Aquinas.FilialWorshipAndTwoCorrespondencesOfTheBeatitudesDisputed.the_same_beatitude_by_object_and_different_beatitudes_by_order_are_jointly_possible

/-- II-II.139.2, arg. 2. The objector treats desire for the good as proceeding from charity and connects charity with wisdom. Its negative conclusion requires the stronger premise that anything belonging to charity must fall outside the work of fortitude. -/
theorem the_reference_of_desire_to_charity_excludes_fortitude_only_if_the_root_and_the_specific_gift_have_exclusive_offices
    {A : Type}
    (desiresGood fromCharity pertainsToFortitude : A → Prop)
    (hunger : A)
    (desire : desiresGood hunger)
    (love : ∀ a, desiresGood a → fromCharity a)
    (exclusivity : ∀ a, fromCharity a → ¬ pertainsToFortitude a) :
    ¬ pertainsToFortitude hunger := exclusivity hunger (love hunger desire)

/-- II-II.139.2, arg. 3. The objection looks for a corresponding fruit because a beatitude includes delight. Its inference can be stated by contraposition. The final reply supplies fruits that challenge the negative premise. -/
theorem an_argument_from_the_absence_of_any_corresponding_fruit_requires_that_each_corresponding_beatitude_entail_such_a_fruit
    {G B F : Type}
    (beatitudeFor : B → G → Prop)
    (fruitFor : F → G → Prop)
    (fortitude : G)
    (connection : ∀ b g, beatitudeFor b g → ∃ f, fruitFor f g)
    (allegedAbsence : ¬ (∃ f, fruitFor f fortitude)) :
    ¬ (∃ b, beatitudeFor b fortitude) := fun h => h.elim (fun b bh => allegedAbsence (connection b fortitude bh))

/-- II-II.139.2, s. c.. The contrary cites Augustine on the labor of turning affection to true goods. The answer reads hunger and thirst as the intensity with which one seeks a virtuous work. Applying the earlier lemma gives the material fitness alongside the ordinal pairing. -/
theorem augustines_fourth_beatitude_is_fitting_to_fortitude_through_the_arduous_desire_for_true_good
    {A : Type}
    (hungersForJustice intenseDesire arduous : A → Prop)
    (desire : A)
    (beatitude : hungersForJustice desire)
    (image : ∀ a, hungersForJustice a → intenseDesire a)
    (challenge : ∀ a, intenseDesire a → arduous a) :
    arduous desire := Aquinas.GiftOfFortitude.hungering_for_justice_exemplifies_the_arduousness_associated_with_fortitude hungersForJustice intenseDesire arduous desire beatitude image challenge

/-- II-II.139.2, ad 1. Chrysostom’s broader reading of justice in Matthew reaches works of all the virtues. The earlier argument on legal justice exhibits how an act can fall under that general ordering and still have a particular virtuous office. Fortitude concerns what is arduous in such a work. -/
theorem justice_in_the_universal_sense_can_direct_a_work_proper_to_another_virtue_in_the_beatitudes_scope
    {A V : Type}
    (properTo : A → V → Prop)
    (servesCommonGood underGeneralJustice : A → Prop)
    (work : A)
    (virtue : V)
    (special : properTo work virtue)
    (common : servesCommonGood work)
    (generalRule : ∀ a, servesCommonGood a → underGeneralJustice a) :
    properTo work virtue ∧ underGeneralJustice work := Aquinas.JusticeAsVirtue.legal_justice_can_direct_an_act_of_another_virtue_to_the_common_good properTo servesCommonGood underGeneralJustice work virtue special common generalRule

/-- II-II.139.2, ad 2. The reply invokes charity as root of all gifts and virtues. The general theorem on the connected gifts applies to a recipient of wisdom and yields the gift of fortitude for the same person under Aquinas’s premises about indwelling. -/
theorem the_common_root_of_the_gifts_in_charity_permits_the_same_person_to_have_wisdom_and_fortitude
    {P G : Type}
    (hasGift : P → G → Prop)
    (charity indwelling : P → Prop)
    (person : P)
    (wisdom fortitude : G)
    (given : hasGift person wisdom)
    (union : ∀ p g, hasGift p g → charity p)
    (presence : ∀ p, charity p → indwelling p)
    (gifts : ∀ p g, indwelling p → hasGift p g) :
    hasGift person fortitude := Aquinas.MoralGifts.gifts_are_connected_through_charity hasGift charity indwelling person wisdom given union presence gifts fortitude

/-- II-II.139.2, ad 3. The reply names patience in bearing present evils and longanimity in waiting and continuing to act for a good. Naming both gives concrete witnesses against the objection that no fruit answers to fortitude. -/
theorem patience_and_longanimity_supply_two_corresponding_fruits_under_different_temporal_relations
    {F : Type}
    (bearsPresentEvil waitsForGood corresponding : F → Prop)
    (patience longanimity : F)
    (present : bearsPresentEvil patience)
    (future : waitsForGood longanimity)
    (endurance : ∀ f, bearsPresentEvil f → corresponding f)
    (continuity : ∀ f, waitsForGood f → corresponding f) :
    corresponding patience ∧ corresponding longanimity := ⟨endurance patience present,continuity longanimity future⟩

end Aquinas.TheGiftOfFirmnessAndTheHungerForJusticeDisputed
