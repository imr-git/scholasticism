import Scholasticism.Aquinas.RecipientsGesturesAndPlacesOfAdorationDisputed
import Scholasticism.Aquinas.MoralHumanLegislation
import Scholasticism.Aquinas.SacrificeAndSigns

namespace Aquinas.NaturalAcknowledgmentAndDeterminateOfferingsDisputed

/-- II-II.85.1, arg. 1. The objector observes diversity among scriptural offerings. This establishes a difference of materials, challenging a requirement that every community use the same material. -/
theorem melchizedeks_bread_and_wine_show_a_difference_in_the_matter_of_offerings
    {C M : Type}
    (material : C → M)
    (firstCommunity otherCommunity : C)
    (variation : material firstCommunity ≠ material otherCommunity) :
    ¬ (∀ c d, material c = material d) := fun h => variation (h firstCommunity otherCommunity)

/-- II-II.85.1, arg. 2. The objection moves from absence of an account of Adam’s or Isaac’s offering to absence of the act. It requires an evidentiary premise about the scope of the narrative. -/
theorem silence_about_isaacs_offering_would_establish_nonobservance_only_if_every_observance_were_reported
    {P : Type}
    (offered explicitlyRecorded : P → Prop)
    (isaac : P)
    (silence : ¬ explicitlyRecorded isaac)
    (completenessAssumed : ∀ p, offered p → explicitlyRecorded p) :
    ¬ offered isaac := fun h => silence (completenessAssumed isaac h)

/-- II-II.85.1, arg. 3. The objection compares sacrificial signs with conventional speech. The proposed contradiction needs convention at the level of the sign to exclude a natural communicative role. -/
theorem conventional_selection_of_a_sign_cannot_by_itself_exclude_a_natural_need_for_signification
    {S : Type}
    (conventionallyChosen servesNaturalExpression : S → Prop)
    (spokenSign : S)
    (word : conventionallyChosen spokenSign)
    (conveysThought : servesNaturalExpression spokenSign) :
    ¬ (∀ s, conventionallyChosen s → ¬ servesNaturalExpression s) := fun h => h spokenSign word conveysThought

/-- II-II.85.1, s. c.. The contrary infers natural grounding from an attributed universality across peoples and ages. Its premise gives an offering for each community, without naming one matter common to all. -/
theorem the_contrarys_claim_of_universality_concerns_some_offering_in_each_community
    {C S : Type}
    (offeredBy : C → S → Prop)
    (communityOne communityTwo : C)
    (universalityClaim : ∀ c, ∃ s, offeredBy c s) :
    (∃ s, offeredBy communityOne s) ∧ (∃ s, offeredBy communityTwo s) := ⟨universalityClaim communityOne, universalityClaim communityTwo⟩

/-- II-II.85.1, ad 1. Aquinas compares the natural requirement with positive determination. The earlier result on legislation distinguishes admissible forms from the particular form selected in a community. -/
theorem the_general_law_of_offering_leaves_the_positive_determination_of_a_particular_rite_open
    {S : Type}
    (admissible selected : S → Prop)
    (x y : S)
    (options : admissible x ∧ admissible y)
    (decision : selected x ∧ ¬ selected y) :
    x ≠ y ∧ ¬ (∀ s, admissible s → selected s) := Aquinas.MoralHumanLegislation.a_general_requirement_can_leave_several_determinations_open admissible selected x y options decision

/-- II-II.85.1, ad 2. Aquinas replies that Scripture selects occurrences of special significance and gives a typological account of Isaac. This qualifies the inference from the narrative’s silence. -/
theorem a_narrative_selecting_events_for_their_special_significance_need_not_record_every_observance
    {A : Type}
    (occurs recorded hasSpecialNarrativeRole : A → Prop)
    (routineObservance : A)
    (practice : occurs routineObservance)
    (ordinary : ¬ hasSpecialNarrativeRole routineObservance)
    (selectivity : ∀ a, recorded a → hasSpecialNarrativeRole a) :
    ∃ a, occurs a ∧ ¬ recorded a := ⟨routineObservance, practice, fun h => ordinary (selectivity routineObservance h)⟩

/-- II-II.85.1, ad 3. The reply distinguishes the natural human act of expressing thought from conventional determination of a sign. Distinct terms can express the same concept. -/
theorem different_conventional_words_can_realize_a_single_work_of_expressing_thought
    {W C : Type}
    (signifies : W → C)
    (firstWord secondWord : W)
    (thought : C)
    (forms : firstWord ≠ secondWord)
    (first : signifies firstWord = thought)
    (second : signifies secondWord = thought) :
    ∃ x y, x ≠ y ∧ signifies x = signifies y := ⟨firstWord, secondWord, forms, first.trans second.symm⟩

/-- II-II.85.2, arg. 1. The objection cites 2 Peter 1 and the psalm’s name of gods. Its inference requires participation in divinity to confer entitlement to the same sacrificial honor. -/
theorem participation_in_the_divine_nature_licenses_sacrifice_to_saints_only_if_it_transmits_the_same_honor
    {P : Type}
    (participatesInDivineNature dueSacrifice : P → Prop)
    (saint : P)
    (peter : participatesInDivineNature saint)
    (transfer : ∀ p, participatesInDivineNature p → dueSacrifice p) :
    dueSacrifice saint := transfer saint peter

/-- II-II.85.2, arg. 2. The objection compares the cost of sacrificial goods with gifts made to princes. Inferring a greater corresponding honor needs a common measure linking price and significance. -/
theorem the_comparison_with_royal_gifts_assumes_price_alone_ranks_every_kind_of_honor
    {A : Type}
    (cost symbolicRank : A → Nat)
    (sacrifice royalGift : A)
    (prices : cost sacrifice < cost royalGift)
    (transfer : ∀ a b, cost a < cost b → symbolicRank a < symbolicRank b) :
    symbolicRank sacrifice < symbolicRank royalGift := transfer sacrifice royalGift prices

/-- II-II.85.2, arg. 3. The objection reasons from churches and altars associated with saints. It needs a further assertion that the commemorated person and the recipient of the sacrifice are identical. -/
theorem the_altar_objection_identifies_the_saint_commemorated_with_the_offerings_recipient
    {A P : Type}
    (commemorates addressedTo : A → P)
    (altarOffering : A)
    (saint : P)
    (designation : commemorates altarOffering = saint)
    (identityAssumed : ∀ a, addressedTo a = commemorates a) :
    addressedTo altarOffering = saint := (identityAssumed altarOffering).trans designation

/-- II-II.85.2, s. c.. Aquinas cites Exodus 22 as authority for the exclusivity of the sacrificial recipient. This reading records the historical precept’s restriction on worship. -/
theorem the_exodus_citation_restricts_the_lawful_recipient_of_sacrifice_in_the_law_under_discussion
    {P : Type}
    (permittedRecipient : P → Prop)
    (god another : P)
    (exodus : ∀ p, permittedRecipient p → p = god)
    (distinction : another ≠ god) :
    ¬ permittedRecipient another := fun h => distinction (exodus another h)

/-- II-II.85.2, ad 1. Aquinas distinguishes equality and participation. Under the premise that an equal honor requires equality in the relevant excellence, the honor does not transfer. -/
theorem sharing_the_name_of_divinity_by_participation_does_not_establish_equality_of_honor
    {P : Type}
    (participates equalInExcellence dueEqualHonor : P → Prop)
    (saint : P)
    (share : participates saint)
    (inequality : ¬ equalInExcellence saint)
    (measure : ∀ p, dueEqualHonor p → equalInExcellence p) :
    participates saint ∧ ¬ dueEqualHonor saint := ⟨share, fun h => inequality (measure saint h)⟩

/-- II-II.85.2, ad 2. Aquinas locates the distinction in signification of the supreme ruler. Two objects can have the same price while differing in ritual significance. -/
theorem the_price_of_the_material_and_the_unique_honor_signified_are_separate_aspects_of_an_offering
    {A K : Type}
    (price : A → Nat)
    (signification : A → K)
    (one other : A)
    (costs : price one = price other)
    (signs : signification one ≠ signification other) :
    ¬ (∀ a b, price a = price b → signification a = signification b) := fun h => signs (h one other costs)

/-- II-II.85.2, ad 3. The reply cites Augustine on the liturgy for Peter and Paul. It assigns remembrance to the martyr and the sacrificial thanksgiving to God. -/
theorem a_memorial_of_a_martyr_can_offer_thanks_to_god_for_the_martyrs_victory
    {A P : Type}
    (commemorates givesThanksTo : A → P)
    (observance : A)
    (martyr god : P)
    (memory : commemorates observance = martyr)
    (thanksgiving : givesThanksTo observance = god)
    (differentPersons : martyr ≠ god) :
    commemorates observance ≠ givesThanksTo observance := fun h => differentPersons (memory.symm.trans (h.trans thanksgiving))

end Aquinas.NaturalAcknowledgmentAndDeterminateOfferingsDisputed
