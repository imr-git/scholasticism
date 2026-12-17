import Scholasticism.Aquinas.PreceptsAndTheirReceptionDisputed
import Scholasticism.Aquinas.HopeAndItsObject

namespace Aquinas.EndsAndObjectsOfHopeDisputed

/-- II-II.17.1, arg. 1. The objection invokes Augustine’s account of virtue and a case in which a passion of hope is used badly. -/
theorem an_extreme_in_the_passion_of_hope_prevents_identifying_every_hopeful_movement_with_virtuous_use
    {A : Type}
    (hopefulPassion badUse virtuousUse : A → Prop)
    (extreme : A)
    (passion : hopefulPassion extreme)
    (excess : badUse extreme)
    (augustine : ∀ a, virtuousUse a → ¬ badUse a) :
    ¬ (∀ a, hopefulPassion a → virtuousUse a) := fun h => augustine extreme (h extreme passion) excess

/-- II-II.17.1, arg. 2. The objector places Lombard’s description of hope as arising from grace and merits alongside Augustine’s account of the divine source of an infused virtue. -/
theorem the_objection_from_merit_requires_reading_lombard_as_treating_the_habit_itself_as_earned
    {H : Type}
    (earnedByMerit infusedVirtue : H → Prop)
    (hope : H)
    (objectorsReading : earnedByMerit hope)
    (infusion : ∀ h, infusedVirtue h → ¬ earnedByMerit h) :
    ¬ infusedVirtue hope := fun h => infusion hope h objectorsReading

/-- II-II.17.1, arg. 3. The argument from Physics VII depends on taking the perfection of a virtue to imply possession of the end already. -/
theorem a_uniform_sense_of_perfection_would_make_nonpossession_of_the_end_a_disqualification
    {P G : Type}
    (possesses hopesFor : P → G → Prop)
    (perfectedInHoping : P → Prop)
    (person : P)
    (endGood : G)
    (hope : hopesFor person endGood)
    (future : ∀ p g, hopesFor p g → ¬ possesses p g)
    (proposedPerfection : ∀ p, perfectedInHoping p → possesses p endGood) :
    ¬ perfectedInHoping person := fun h => future person endGood hope (proposedPerfection person h)

/-- II-II.17.1, s. c.. The authority is Gregory’s interpretation of Job’s three daughters as faith, hope and charity. The symbolic interpretation supplies the premise. -/
theorem gregorys_reading_of_jobs_daughters_places_hope_among_virtues
    {S V : Type}
    (denotes : S → V)
    (signOfVirtue : S → Prop)
    (virtue : V → Prop)
    (daughter : S)
    (hope : V)
    (reading : denotes daughter = hope)
    (allegory : signOfVirtue daughter)
    (interpretation : ∀ s, signOfVirtue s → virtue (denotes s)) :
    virtue hope := reading ▸ interpretation daughter allegory

/-- II-II.17.1, ad 1. Aquinas locates good use in hope’s conformity to the divine rule just as he locates virtue in a passion’s conformity to right reason. -/
theorem a_hope_that_reaches_its_due_rule_is_excluded_from_the_counterexamples_of_misuse
    {A : Type}
    (reachesRule goodUse misuse : A → Prop)
    (measure : ∀ a, reachesRule a → goodUse a)
    (incompatible : ∀ a, misuse a → ¬ goodUse a) :
    ∀ a, reachesRule a → ¬ misuse a := fun a h bad => incompatible a bad (measure a h)

/-- II-II.17.1, ad 2. The reply distinguishes the expected reward and the act of formed hope from the gratuitous origin of the habit. -/
theorem an_order_of_merit_for_the_expected_good_does_not_transfer_to_the_habit_of_expectation
    {X : Type}
    (givenByGraceAlone relatedToMerit : X → Prop)
    (habit reward : X)
    (habitualGift : givenByGraceAlone habit)
    (gratuity : ∀ x, givenByGraceAlone x → ¬ relatedToMerit x)
    (rewardOrder : relatedToMerit reward) :
    habit ≠ reward := fun h => gratuity habit habitualGift (h ▸ rewardOrder)

/-- II-II.17.1, ad 3. Perfection of reliance and lack of the good expected belong to different respects in the reply. -/
theorem hope_can_conform_to_its_rule_before_the_person_possesses_the_end
    {P G : Type}
    (reliesOnDivineHelp orderedInHope : P → Prop)
    (possesses : P → G → Prop)
    (person : P)
    (endGood : G)
    (reliance : reliesOnDivineHelp person)
    (conformity : ∀ p, reliesOnDivineHelp p → orderedInHope p)
    (futureGood : ¬ possesses person endGood) :
    ∃ p, orderedInHope p ∧ ¬ possesses p endGood := ⟨person, conformity person reliance, futureGood⟩

/-- II-II.17.2, arg. 1. The hidden good spoken of in First Corinthians 2 is taken to exceed every present movement of mind. The objection needs this reading to exclude hope. -/
theorem the_objection_from_first_corinthians_depends_on_taking_every_apprehension_to_require_full_comprehension
    {G : Type}
    (hoped understoodFully : G → Prop)
    (beatitude : G)
    (veiled : ¬ understoodFully beatitude)
    (proposedCondition : ∀ g, hoped g → understoodFully g) :
    ¬ hoped beatitude := fun h => veiled (proposedCondition beatitude h)

/-- II-II.17.2, arg. 2. The objection attends to goods of the present life requested in Matthew 6, while interpreting petition as an expression of hope. -/
theorem the_lords_prayer_gives_an_example_of_a_requested_good_other_than_final_beatitude
    {G : Type}
    (requested hoped : G → Prop)
    (bread beatitude : G)
    (petition : requested bread)
    (expressesHope : ∀ g, requested g → hoped g)
    (distinctGoods : bread ≠ beatitude) :
    ¬ (∀ g, hoped g → g = beatitude) := fun h => distinctGoods (h bread (expressesHope bread petition))

/-- II-II.17.2, arg. 3. The objection argues that the mark arduous does not pick out beatitude among all goods difficult for the agent. -/
theorem arduousness_is_shared_by_goods_that_are_distinct_from_beatitude
    {G : Type}
    (arduous : G → Prop)
    (temporalGood beatitude : G)
    (difficulty : arduous temporalGood)
    (distinct : temporalGood ≠ beatitude) :
    ¬ (∀ g, arduous g → g = beatitude) := fun h => distinct (h temporalGood difficulty)

/-- II-II.17.2, s. c.. Hebrews 6 depicts hope entering within the veil. The identification of this destination with heavenly beatitude is supplied by the gloss. -/
theorem the_gloss_identifies_the_good_beyond_the_veil_in_hebrews_with_heavenly_beatitude
    {G : Type}
    (withinVeil beatitude : G)
    (directsHopeTo : G → Prop)
    (hebrews : directsHopeTo withinVeil)
    (gloss : withinVeil = beatitude) :
    directsHopeTo beatitude := gloss ▸ hebrews

/-- II-II.17.2, ad 1. Aquinas distinguishes the general apprehension of perfect good from the pilgrim’s comprehensive knowledge of what beatitude is like. -/
theorem a_person_can_apprehend_an_end_as_perfect_good_without_grasping_its_specific_character
    {G : Type}
    (apprehendedAsPerfectGood comprehendedWithinLife intelligibleForHope : G → Prop)
    (beatitude : G)
    (generalConception : apprehendedAsPerfectGood beatitude)
    (veiled : ¬ comprehendedWithinLife beatitude)
    (enoughForHope : ∀ g, apprehendedAsPerfectGood g → intelligibleForHope g) :
    intelligibleForHope beatitude ∧ ¬ comprehendedWithinLife beatitude := ⟨enoughForHope beatitude generalConception, veiled⟩

/-- II-II.17.2, ad 2. Goods sought from God in the Lord’s Prayer can be sought secondarily through their relation to what is sought principally. -/
theorem petitions_for_several_goods_can_refer_to_one_principal_end
    {G : Type}
    (requested : G → Prop)
    (orderedTo : G → G → Prop)
    (first second beatitude : G)
    (petitions : requested first ∧ requested second)
    (ruleOfPetition : ∀ g, requested g → orderedTo g beatitude) :
    ∃ e, orderedTo first e ∧ orderedTo second e := ⟨beatitude, ruleOfPetition first petitions.1, ruleOfPetition second petitions.2⟩

/-- II-II.17.2, ad 3. The reply compares a good both with the agent’s capacity and with the final good already hoped for. -/
theorem the_relative_arduousness_of_a_secondary_good_does_not_require_its_being_greatest_in_the_order_of_ends
    {G : Type}
    (exceedsUnaidedCapacity isGreatest : G → Prop)
    (lessThan : G → G → Prop)
    (means endGood : G)
    (arduous : exceedsUnaidedCapacity means)
    (ordering : lessThan means endGood)
    (greatness : ∀ x y, lessThan x y → ¬ isGreatest x) :
    ∃ g, exceedsUnaidedCapacity g ∧ ¬ isGreatest g := ⟨means, arduous, greatness means endGood ordering⟩

/-- II-II.17.3, arg. 1. The objection reads Philippians 1 as confidence that the good work begun in the addressees will be perfected on the day of Christ. -/
theorem pauls_confidence_in_the_completion_of_another_persons_good_work_supports_other_directed_hope
    {P : Type}
    (expectsCompletion hopesForBeatitudeOf : P → P → Prop)
    (paul hearer : P)
    (philippians : expectsCompletion paul hearer)
    (interpretation : ∀ p q, expectsCompletion p q → hopesForBeatitudeOf p q)
    (addressee : paul ≠ hearer) :
    ∃ p q, p ≠ q ∧ hopesForBeatitudeOf p q := ⟨paul, hearer, addressee, interpretation paul hearer philippians⟩

/-- II-II.17.3, arg. 2. The instruction to pray for one another in James is joined to the objection’s rule relating what one petitions to what one hopes. -/
theorem intercession_in_james_supplies_an_instance_of_petition_for_anothers_salvation
    {P : Type}
    (petitionsFor hopesFor : P → P → Prop)
    (petitioner neighbor : P)
    (intercession : petitionsFor petitioner neighbor)
    (hopeInPetition : ∀ p q, petitionsFor p q → hopesFor p q)
    (distinctPersons : petitioner ≠ neighbor) :
    ∃ p q, hopesFor p q ∧ p ≠ q := ⟨petitioner, neighbor, hopeInPetition petitioner neighbor intercession, distinctPersons⟩

/-- II-II.17.3, arg. 3. The objection infers from Augustine’s admonition about despair for the living that another person can be an object of despair, then invokes the common object of the opposing acts. -/
theorem the_common_object_of_hope_and_despair_extends_a_possible_object_of_despair_to_an_object_of_hope
    {P : Type}
    (possibleDespairFor possibleHopeFor : P → P → Prop)
    (agent other : P)
    (objectOfWarning : possibleDespairFor agent other)
    (opposedActs : ∀ p q, possibleDespairFor p q → possibleHopeFor p q) :
    possibleHopeFor agent other := opposedActs agent other objectOfWarning

/-- II-II.17.3, s. c.. The Enchiridion states that the things hoped for pertain to the person who hopes. This rules out a good wholly unrelated to that person in the specified sense. -/
theorem augustines_condition_on_the_person_to_whom_a_hoped_for_good_belongs_has_a_testable_consequence
    {P G : Type}
    (pertains hopes : P → G → Prop)
    (agent : P)
    (good : G)
    (augustine : ∀ p g, hopes p g → pertains p g)
    (unrelated : ¬ pertains agent good) :
    ¬ hopes agent good := fun h => unrelated (augustine agent good h)

/-- II-II.17.3, ad arg.. Aquinas refers all three objections to the account of a friend’s good as one’s own through union in love. -/
theorem the_collective_reply_derives_hope_for_a_friend_from_union_in_love
    {P G : Type}
    (united : P → P → Prop)
    (ownGood hopesFor : P → G → Prop)
    (person friend : P)
    (friendsBeatitude : G)
    (love : united person friend)
    (friendsGood : ownGood friend friendsBeatitude)
    (communion : ∀ p q g, united p q → ownGood q g → ownGood p g)
    (eligible : ∀ g, ownGood person g → hopesFor person g) :
    hopesFor person friendsBeatitude := Aquinas.HopeAndItsObject.union_in_love_extends_hope_to_anothers_beatitude united ownGood hopesFor person friend friendsBeatitude love friendsGood communion eligible

/-- II-II.17.4, arg. 1. Prayer by the saints is said to assist in attaining the end. The selected conclusion concerns the possibility of an assisting person. -/
theorem gregorys_account_of_intercession_gives_human_prayer_a_subordinate_role
    {P G : Type}
    (praysFor assistsToward : P → G → Prop)
    (saint : P)
    (beatitude : G)
    (prayer : praysFor saint beatitude)
    (gregory : ∀ p g, praysFor p g → assistsToward p g) :
    ∃ p, assistsToward p beatitude := ⟨saint, gregory saint beatitude prayer⟩

/-- II-II.17.4, arg. 2. The objection reads Jeremiah 9 as reproaching people who cannot be trusted and asks why unreliability should be censured if all interpersonal reliance is excluded. -/
theorem the_reproach_in_jeremiah_depends_on_some_form_of_interpersonal_reliability_being_good
    {P : Type}
    (censuredForBetrayal owesFidelity : P → Prop)
    (neighbor : P)
    (jeremiah : censuredForBetrayal neighbor)
    (reproach : ∀ p, censuredForBetrayal p → owesFidelity p) :
    ¬ (∀ p, ¬ owesFidelity p) := fun h => h neighbor (reproach neighbor jeremiah)

/-- II-II.17.4, arg. 3. The objection applies the interpretation of petition as hope to what a person may rightly ask of another. -/
theorem requesting_help_from_a_person_expresses_an_expectation_from_that_person
    {P G : Type}
    (licitPetition expectsFrom : P → P → G → Prop)
    (petitioner helper : P)
    (aid : G)
    (request : licitPetition petitioner helper aid)
    (expression : ∀ p q g, licitPetition p q g → expectsFrom p q g) :
    ∃ g, licitPetition petitioner helper g ∧ expectsFrom petitioner helper g := ⟨aid, request, expression petitioner helper aid request⟩

/-- II-II.17.4, s. c.. The sed contra cites Jeremiah 17 about trusting in man. Its consequences for subordinate trust depend on how the reliance in the text is understood. -/
theorem jeremiahs_reproof_bears_on_the_kind_of_reliance_condemned_in_the_oracle
    {R : Type}
    (condemnedInOracle licit : R → Prop)
    (reliance : R)
    (jeremiah : condemnedInOracle reliance)
    (censure : ∀ r, condemnedInOracle r → ¬ licit r) :
    ∃ r, condemnedInOracle r ∧ ¬ licit r := ⟨reliance, jeremiah, censure reliance jeremiah⟩

/-- II-II.17.4, ad arg.. The reply to all objections distinguishes the end and principal ground of hope from assistance received through a person. -/
theorem the_collective_reply_allows_a_secondary_helper_for_a_means_ordered_to_beatitude
    {G H : Type}
    (assistsIn : H → G → Prop)
    (orderedTo : G → G → Prop)
    (helper : H)
    (means endGood : G)
    (assistance : assistsIn helper means)
    (relationToEnd : orderedTo means endGood) :
    ∃ g, assistsIn helper g ∧ orderedTo g endGood := Aquinas.HopeAndItsObject.a_secondary_helper_can_serve_the_same_ultimate_good assistsIn orderedTo helper means endGood assistance relationToEnd

end Aquinas.EndsAndObjectsOfHopeDisputed
