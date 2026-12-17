import Scholasticism.Aquinas.TheGravityOfSpeechAndTheHearersDutyDisputed
import Scholasticism.Aquinas.JusticeAndTalebearing

namespace Aquinas.FriendshipReputationAndTheMeaningOfAReportDisputed

/-- II-II.74.1, arg. 1. The objection cites Isidore on the manner of the speech. The two wrongs could share that feature while differing in the good whose loss is intended. -/
theorem isidores_description_of_a_shared_manner_of_speaking_does_not_yet_determine_a_common_end
    {A E : Type}
    (sameMode : A → Prop)
    (aim : A → E)
    (one other : A)
    (first : sameMode one)
    (second : sameMode other)
    (differentEnds : aim one ≠ aim other) :
    sameMode one ∧ sameMode other ∧ one ≠ other := ⟨first, second, fun h => differentEnds (congrArg aim h)⟩

/-- II-II.74.1, arg. 2. The objector reads the terms joined in Leviticus 19 as interchangeable with the word for detraction. The conclusion depends on two specific identifications. -/
theorem the_pairing_in_leviticus_needs_a_lexical_identity_premise_to_yield_the_objectors_conclusion
    {W : Type}
    (criminator whisperer detractor : W)
    (firstIdentification : criminator = whisperer)
    (secondIdentification : criminator = detractor) :
    whisperer = detractor := firstIdentification.symm.trans secondIdentification

/-- II-II.74.1, arg. 3. The objection reads Sirach 28 as attaching the same description to the two wrongs. Shared predicates can be predicated of distinct kinds. -/
theorem sharing_a_description_as_double_tongued_does_not_establish_that_two_kinds_of_speech_are_identical
    {K : Type}
    (calledDoubleTongued : K → Prop)
    (one other : K)
    (first : calledDoubleTongued one)
    (second : calledDoubleTongued other)
    (distinct : one ≠ other) :
    ¬ (∀ x y, calledDoubleTongued x → calledDoubleTongued y → x = y) := fun h => distinct (h one other first second)

/-- II-II.74.1, s. c.. The contrary reads Romans 1 through a gloss distinguishing those who sow discord and those who diminish good repute. The difference of end supplies the distinction. -/
theorem the_gloss_on_romans_distinguishes_the_intended_goods_of_friendship_and_good_name
    {A G : Type}
    (intendedLoss : A → G)
    (talebearing detraction : A)
    (friendship reputation : G)
    (division : intendedLoss talebearing = friendship)
    (goodName : intendedLoss detraction = reputation)
    (goods : friendship ≠ reputation) :
    talebearing ≠ detraction := Aquinas.JusticeAndTalebearing.breaking_a_friendship_has_a_different_formal_end_from_damaging_a_reputation intendedLoss talebearing detraction friendship reputation division goodName goods

/-- II-II.74.1, ad 1. The reply to Isidore distinguishes a matter judged bad without qualification from something displeasing to this listener. A good deed can fall into the latter class. -/
theorem what_a_hearer_dislikes_can_be_a_good_deed_under_a_different_description
    {A : Type}
    (goodInItself displeasesHearer : A → Prop)
    (deed : A)
    (value : goodInItself deed)
    (attitude : displeasesHearer deed) :
    ¬ (∀ a, displeasesHearer a → ¬ goodInItself a) := fun h => h deed attitude value

/-- II-II.74.1, ad 2. Aquinas distinguishes the public criminator of Leviticus from the kinds of speech considered here by their respective modes of address. -/
theorem the_public_charge_in_aquinass_reading_of_leviticus_differs_from_the_report_made_in_a_subjects_absence
    {A : Type}
    (publiclyAddressesSubject : A → Prop)
    (accusation privateReport : A)
    (publicCharge : publiclyAddressesSubject accusation)
    (privateMode : ¬ publiclyAddressesSubject privateReport) :
    accusation ≠ privateReport := fun h => privateMode (h ▸ publicCharge)

/-- II-II.74.1, ad 3. Aquinas reads the two tongues of Sirach 28 by reference to the two friends whose peace is threatened. If friendship is symmetric, loss of the bond in one direction entails its loss in the other. -/
theorem the_peace_affronted_in_sirach_is_a_relation_between_two_people
    {P : Type}
    (friends : P → P → Prop)
    (first second : P)
    (reciprocity : ∀ p q, friends p q → friends q p)
    (estranged : ¬ friends first second) :
    ¬ friends second first := fun h => estranged (reciprocity second first h)

/-- II-II.74.2, arg. 1. The objector compares real evil mentioned in detraction with apparent evil mentioned in talebearing and needs the spoken content alone to determine gravity. -/
theorem the_first_comparison_ranks_the_content_spoken_about_rather_than_the_good_at_which_the_speech_is_aimed
    {A : Type}
    (materialGravity gravity : A → Nat)
    (detraction talebearing : A)
    (comparison : materialGravity talebearing < materialGravity detraction)
    (supposedRule : ∀ a b, materialGravity a < materialGravity b → gravity a < gravity b) :
    gravity talebearing < gravity detraction := supposedRule talebearing detraction comparison

/-- II-II.74.2, arg. 2. The objection appeals to 2 Chronicles 19 and argues from the number of potential friends lost. It assumes a determinate loss of friendship from the initial loss of reputation. -/
theorem the_objection_about_many_lost_friends_relies_on_reputational_loss_settling_subsequent_friendship
    {P : Type}
    (losesStanding losesManyFriends : P → Prop)
    (person : P)
    (reputation : losesStanding person)
    (transfer : ∀ p, losesStanding p → losesManyFriends p) :
    losesManyFriends person := transfer person reputation

/-- II-II.74.2, arg. 3. James 4 supplies the point about speaking against the law. The objector adds the passage from dishonoring the law to dishonoring its giver. -/
theorem the_appeal_to_james_connects_speech_against_a_brother_to_dishonor_of_the_lawgiver
    {A : Type}
    (speaksAgainstBrother disregardsLaw dishonorsLawgiver : A → Prop)
    (remark : A)
    (speech : speaksAgainstBrother remark)
    (james : ∀ a, speaksAgainstBrother a → disregardsLaw a)
    (relation : ∀ a, disregardsLaw a → dishonorsLawgiver a) :
    dishonorsLawgiver remark := relation remark (james remark speech)

/-- II-II.74.2, s. c.. The contrary takes Sirach 5 as identifying an injury to friendship. The warning assigns a particular kind of loss to the act. -/
theorem sirachs_judgment_against_the_double_tongued_names_hatred_and_enmity_as_consequences
    {A : Type}
    (sowsDiscord damagesFriendship : A → Prop)
    (speech : A)
    (sirach : sowsDiscord speech)
    (harm : ∀ a, sowsDiscord a → damagesFriendship a) :
    damagesFriendship speech := harm speech sirach

/-- II-II.74.2, ad 1. In answering the objection Aquinas subordinates the material object to the intended loss. Applying his earlier comparison requires both the valuation of goods and the rule transmitting it to acts. -/
theorem the_comparison_by_intended_loss_can_differ_from_a_comparison_by_the_harshness_of_the_words
    {A G : Type}
    (target : A → G)
    (better : G → G → Prop)
    (graver : A → A → Prop)
    (division detraction : A)
    (valuation : better (target division) (target detraction))
    (moralComparison : ∀ a b, better (target a) (target b) → graver a b) :
    graver division detraction := Aquinas.JusticeAndTalebearing.a_higher_estimate_of_friendship_underlies_the_comparison_of_verbal_faults target better graver division detraction valuation moralComparison

/-- II-II.74.2, ad 2. The reply treats good reputation as a disposition to friendship. It distinguishes injuring such a condition from aiming directly at the friendship itself. -/
theorem a_disposition_toward_friendship_can_exist_without_the_friendship_it_disposes_a_person_to
    {P : Type}
    (goodRepute currentlyFriends : P → Prop)
    (newlyKnown : P)
    (disposition : goodRepute newlyKnown)
    (noBondYet : ¬ currentlyFriends newlyKnown) :
    ¬ (∀ p, goodRepute p → currentlyFriends p) := fun h => noBondYet (h newlyKnown disposition)

/-- II-II.74.2, ad 3. The reply reads James 4 with 1 John 4 and Proverbs 6. An intention to divide friends opposes the neighbor-love commanded by the law on the theological assumptions given. -/
theorem the_command_to_love_supplies_the_relation_between_injury_to_a_friendship_and_injury_to_the_law
    {A : Type}
    (seeksDivision opposesNeighborLove violatesCommand : A → Prop)
    (speech : A)
    (endSought : seeksDivision speech)
    (love : ∀ a, seeksDivision a → opposesNeighborLove a)
    (scripture : ∀ a, opposesNeighborLove a → violatesCommand a) :
    violatesCommand speech := scripture speech (love speech endSought)

end Aquinas.FriendshipReputationAndTheMeaningOfAReportDisputed
