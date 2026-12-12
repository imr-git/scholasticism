import Scholasticism.Aquinas.UnionBenefitAndGloryDisputed
import Scholasticism.Aquinas.CharityAndLoving

namespace Aquinas.ActsAndTheGroundsOfLoveDisputed

/-- II-II.27.1, arg. 1. The objection uses the better person as both a seat of greater charity and a more lovable object. The proof isolates the common instance on which the argument depends. -/
theorem the_same_person_can_have_better_charity_and_be_more_lovable_while_the_two_comparisons_have_different_roles
    {P : Type}
    (better greaterCharity moreLovable : P → P → Prop)
    (one other : P)
    (moral : better one other)
    (habit : ∀ x y, better x y → greaterCharity x y)
    (object : ∀ x y, better x y → moreLovable x y) :
    greaterCharity one other ∧ moreLovable one other := ⟨habit one other moral, object one other moral⟩

/-- II-II.27.1, arg. 2. The objection appeals to those who seek flattery and infers appropriateness from frequency, passing through what is natural. -/
theorem the_popularity_argument_needs_a_bridge_from_a_widely_desired_object_to_the_good_of_this_virtue
    {A : Type}
    (commonlyDesired fitsNature fitsCharity : A → Prop)
    (receivingLove : A)
    (aristotle : commonlyDesired receivingLove)
    (majority : ∀ a, commonlyDesired a → fitsNature a)
    (transfer : ∀ a, fitsNature a → fitsCharity a) :
    fitsCharity receivingLove := transfer receivingLove (majority receivingLove aristotle)

/-- II-II.27.1, arg. 3. Augustine gives prior love as an inducement. The objection takes the explanation for the return of love as that for the sake of which one loves. -/
theorem the_inference_from_loving_first_to_final_priority_requires_treating_an_inducement_as_an_end
    {A : Type}
    (induces endOf prior : A → A → Prop)
    (beingLoved loving : A)
    (augustine : induces beingLoved loving)
    (conversion : ∀ a b, induces a b → endOf a b)
    (finalPriority : ∀ a b, endOf a b → prior a b) :
    prior beingLoved loving := finalPriority beingLoved loving (conversion beingLoved loving augustine)

/-- II-II.27.1, s. c.. The opposing argument combines Ethics VIII with the prior account of charity as a kind of friendship. -/
theorem aristotles_description_of_friendship_applies_to_charity_given_its_identification_as_a_friendship
    {H : Type}
    (friendship expressedPrimarilyInLoving : H → Prop)
    (charity : H)
    (asFriendship : friendship charity)
    (aristotle : ∀ h, friendship h → expressedPrimarilyInLoving h) :
    expressedPrimarilyInLoving charity := aristotle charity asFriendship

/-- II-II.27.1, ad 1. Aquinas distinguishes the better person’s lovableness from the lesser person’s inability to match it in the exercise of loving. -/
theorem greater_lovableness_of_the_object_does_not_supply_every_lover_with_adequate_capacity
    {P : Type}
    (lovable : P → Prop)
    (adequatelyLoves : P → P → Prop)
    (better lesser : P)
    (goodness : lovable better)
    (incapacity : ¬ adequatelyLoves lesser better) :
    ¬ (∀ lover object, lovable object → adequatelyLoves lover object) := fun h => incapacity (h lesser better goodness)

/-- II-II.27.1, ad 2. Aquinas reads being loved like being honored as testimony of good in the recipient. He describes exercising charity as itself an instance of the virtue’s good. -/
theorem honor_as_evidence_of_goodness_and_the_act_of_virtue_as_a_good_have_distinct_reasons_for_desire
    {A : Type}
    (soughtForEvidence goodAsExercise : A → Prop)
    (reception activity : A)
    (testimony : soughtForEvidence reception)
    (virtue : goodAsExercise activity)
    (intrinsicallySought : ¬ soughtForEvidence activity) :
    (∃ a, goodAsExercise a ∧ ¬ soughtForEvidence a) ∧ reception ≠ activity := ⟨⟨activity, virtue, intrinsicallySought⟩, fun e => intrinsicallySought (e ▸ testimony)⟩

/-- II-II.27.1, ad 3. Aquinas explains the force of Augustine’s inducement through the distinction between the route to loving and the end of loving. -/
theorem being_loved_can_occasion_an_act_of_loving_without_being_the_end_of_that_act
    {A : Type}
    (prompts soughtAsEnd : A → A → Prop)
    (earlierLove response : A)
    (initiative : prompts earlierLove response)
    (outwardGoodwill : ¬ soughtAsEnd earlierLove response) :
    ¬ (∀ a b, prompts a b → soughtAsEnd a b) := fun h => outwardGoodwill (h earlierLove response initiative)

/-- II-II.27.2, arg. 1. The objection treats Aristotle’s description of love and the definition of benevolence as reversible under the same description of wishing good. -/
theorem two_exhaustive_definitions_by_wishing_good_would_identify_love_and_benevolence
    {A : Type}
    (loving wishingGood benevolence : A → Prop)
    (readingOfAristotle : ∀ a, loving a ↔ wishingGood a)
    (meaningOfBenevolence : ∀ a, benevolence a ↔ wishingGood a) :
    ∀ a, loving a ↔ benevolence a := fun a => (readingOfAristotle a).trans (meaningOfBenevolence a).symm

/-- II-II.27.2, arg. 2. The objection passes from the seat of the habit through its act to a will tending to a good, which it names benevolence. -/
theorem locating_charitable_love_in_the_will_puts_it_under_the_objections_broad_account_of_benevolence
    {A : Type}
    (actOfCharity actOfWill tendsToGood benevolent : A → Prop)
    (seat : ∀ a, actOfCharity a → actOfWill a)
    (direction : ∀ a, actOfWill a → tendsToGood a)
    (account : ∀ a, actOfWill a → tendsToGood a → benevolent a) :
    ∀ a, actOfCharity a → benevolent a := fun a h => account a (seat a h) (direction a (seat a h))

/-- II-II.27.2, arg. 3. The objection cites wishing the friend good and willing the friend’s life among the five marks of friendship. It gives these first two to benevolence. -/
theorem the_first_two_marks_in_aristotles_list_fall_under_goodwill_to_the_friend
    {P : Type}
    (wantsGood wantsLife goodwill : P → Prop)
    (friend : P)
    (firstMarks : wantsGood friend ∧ wantsLife friend)
    (inBenevolence : ∀ p, wantsGood p → wantsLife p → goodwill p) :
    goodwill friend := inBenevolence friend firstMarks.1 firstMarks.2

/-- II-II.27.2, s. c.. Aristotle calls benevolence a beginning of friendship. The opposing argument distinguishes beginning the relationship from possessing the affective union of love. -/
theorem a_beginning_of_friendship_can_be_present_before_the_love_characteristic_of_friendship
    {P : Type}
    (hasBeginning hasFriendship charitableLove : P → Prop)
    (newcomer : P)
    (beginning : hasBeginning newcomer)
    (notYet : ¬ hasFriendship newcomer)
    (act : ∀ p, charitableLove p → hasFriendship p) :
    ∃ p, hasBeginning p ∧ ¬ charitableLove p := ⟨newcomer, beginning, fun h => notYet (act newcomer h)⟩

/-- II-II.27.2, ad 1. Aquinas interprets the Rhetoric as naming an especially manifest element of love. The counterexample developed in the body of the article shows why its converse fails. -/
theorem a_feature_manifesting_love_need_not_be_its_exhaustive_definition
    {P : Type}
    (wishesWell united charitableLove : P → Prop)
    (stranger : P)
    (goodwill : wishesWell stranger)
    (distance : ¬ united stranger)
    (affection : ∀ p, charitableLove p → united p) :
    wishesWell stranger ∧ ¬ charitableLove stranger := Aquinas.CharityAndLoving.benevolence_without_affective_union_does_not_suffice_for_the_act_of_love wishesWell united charitableLove stranger goodwill distance affection

/-- II-II.27.2, ad 2. The reply concedes that love is an act of will tending to good and includes union with the beloved as a further condition. -/
theorem adding_affective_union_to_an_act_of_will_gives_the_distinguishing_condition_in_the_reply
    {P : Type}
    (willsGood united loves : P → Prop)
    (account : ∀ p, loves p ↔ willsGood p ∧ united p) :
    ∀ p, willsGood p → (loves p ↔ united p) := fun p hw => ⟨fun hl => ((account p).mp hl).2, fun hu => (account p).mpr ⟨hw, hu⟩⟩

/-- II-II.27.2, ad 3. Aristotle derives the marks of friendship toward another from friendship toward oneself. Aquinas treats this relation as an instance of affective union. -/
theorem treating_a_friend_as_oneself_explains_how_the_five_marks_express_affective_union
    {P : Type}
    (actsTowardAsSelf united : P → P → Prop)
    (marksFromSelf : P → P → Prop)
    (agent friend : P)
    (reading : marksFromSelf agent friend)
    (transfer : ∀ a b, marksFromSelf a b → actsTowardAsSelf a b)
    (union : ∀ a b, actsTowardAsSelf a b → united a b) :
    united agent friend := union agent friend (transfer agent friend reading)

/-- II-II.27.3, arg. 1. The objection reads learning to love the divine through the sensible as making sensible things the reason for loving God. -/
theorem gregorys_route_from_familiar_to_unfamiliar_would_determine_the_reason_for_love_under_the_proposed_transfer
    {O : Type}
    (learnedThrough lovedFor : O → O → Prop)
    (divine familiar : O)
    (gregory : learnedThrough divine familiar)
    (transfer : ∀ a b, learnedThrough a b → lovedFor a b) :
    lovedFor divine familiar := transfer divine familiar gregory

/-- II-II.27.3, arg. 2. Romans 1 describes knowing God through created things. The objection takes the dependence of loving on knowing to impose the same mediation. -/
theorem the_argument_from_romans_transfers_the_route_of_knowledge_to_the_ground_of_love
    {O : Type}
    (knownThrough lovedBecauseOf : O → O → Prop)
    (god works : O)
    (romans : knownThrough god works)
    (uniformOrder : ∀ a b, knownThrough a b → lovedBecauseOf a b) :
    lovedBecauseOf god works := uniformOrder god works romans

/-- II-II.27.3, arg. 3. The Gloss and Augustine identify hope and fear as dispositions leading to love. The objection transfers their different objects to that love itself. -/
theorem the_objection_from_hope_and_fear_takes_their_objects_for_the_final_reasons_for_charity
    {H O : Type}
    (prepares : H → Prop)
    (objectOf finalReason : H → O → Prop)
    (hope fear : H)
    (reward penalty : O)
    (introduced : prepares hope ∧ prepares fear)
    (objects : objectOf hope reward ∧ objectOf fear penalty)
    (transfer : ∀ h x, prepares h → objectOf h x → finalReason h x) :
    finalReason hope reward ∧ finalReason fear penalty := ⟨transfer hope reward introduced.1 objects.1, transfer fear penalty introduced.2 objects.2⟩

/-- II-II.27.3, s. c.. Aquinas cites Augustine’s characterization of fruition and his identification of God as its proper object. -/
theorem augustines_definition_of_fruition_takes_its_object_as_loved_for_its_own_sake
    {O : Type}
    (toBeEnjoyed lovedForItself : O → Prop)
    (god : O)
    (enjoyment : toBeEnjoyed god)
    (augustine : ∀ x, toBeEnjoyed x → lovedForItself x) :
    lovedForItself god := augustine god enjoyment

/-- II-II.27.3, ad 1. Aquinas distinguishes the sensible means of becoming disposed from formal, final and efficient causation. The proof isolates the distinction from a source of divine goodness. -/
theorem a_familiar_thing_can_dispose_a_lover_without_conferring_the_goodness_of_the_thing_loved
    {G : Type}
    (disposes sourceOfGoodness : G → Prop)
    (familiar : G)
    (learns : disposes familiar)
    (independence : ¬ sourceOfGoodness familiar) :
    ¬ (∀ g, disposes g → sourceOfGoodness g) := Aquinas.CharityAndLoving.a_benefit_can_dispose_the_lover_without_causing_divine_goodness disposes sourceOfGoodness familiar learns independence

/-- II-II.27.3, ad 2. Aquinas reads John 4 as distinguishing acquisition through another from the present ground of the judgment. -/
theorem johns_witnesses_can_learn_from_testimony_and_later_speak_from_their_own_acquaintance
    {S : Type}
    (reliesOnReport personallyAcquainted : S → Prop)
    (earlier later : S)
    (acquisition : reliesOnReport earlier)
    (witness : personallyAcquainted later ∧ ¬ reliesOnReport later) :
    earlier ≠ later ∧ ∃ s, personallyAcquainted s ∧ ¬ reliesOnReport s := ⟨fun e => witness.2 (e ▸ acquisition), later, witness⟩

/-- II-II.27.3, ad 3. Aquinas restricts both antecedents to the order of disposition. The proof distinguishes that relation from conferring a final end. -/
theorem hope_and_fear_may_each_prepare_a_lover_while_their_objects_supply_no_ultimate_end_for_charity
    {H : Type}
    (prepares fixesFinalEnd : H → Prop)
    (hope fear : H)
    (dispositions : prepares hope ∧ prepares fear)
    (differentOrder : ∀ h, prepares h → ¬ fixesFinalEnd h) :
    (prepares hope ∧ ¬ fixesFinalEnd hope) ∧ prepares fear ∧ ¬ fixesFinalEnd fear := ⟨⟨dispositions.1, differentOrder hope dispositions.1⟩, dispositions.2, differentOrder fear dispositions.2⟩

/-- II-II.27.4, arg. 1. The objection combines Augustine on the unknown with First Corinthians 13, treating immediate acquaintance as necessary for direct love. -/
theorem the_objection_from_enigmatic_knowledge_requires_immediate_knowledge_for_every_immediate_love
    {P : Type}
    (knowsDirectly lovesDirectly : P → Prop)
    (pilgrim : P)
    (mirror : ¬ knowsDirectly pilgrim)
    (strongerReading : ∀ p, lovesDirectly p → knowsDirectly p) :
    ¬ lovesDirectly pilgrim := fun h => mirror (strongerReading pilgrim h)

/-- II-II.27.4, arg. 2. The objector invokes the unity of spirit in First Corinthians 6, then applies a principle that inability in the lesser rules out ability in the greater. -/
theorem the_argument_from_the_greater_difficulty_of_love_needs_a_shared_scale_of_capacity
    {A : Type}
    (possible : A → Prop)
    (harder : A → A → Prop)
    (directLove directKnowledge : A)
    (comparison : harder directLove directKnowledge)
    (incapacity : ¬ possible directKnowledge)
    (scale : ∀ a b, harder a b → possible a → possible b) :
    ¬ possible directLove := fun h => incapacity (scale directLove directKnowledge comparison h)

/-- II-II.27.4, arg. 3. The objection reads Isaiah 59 about separation through sin and locates its principal seat in the will. It assumes the faculty chiefly affected cannot directly unite. -/
theorem the_objection_from_sins_separation_measures_immediate_union_by_the_faults_location
    {F : Type}
    (chieflyAffected directlyUnites : F → Prop)
    (will : F)
    (fault : chieflyAffected will)
    (restriction : ∀ f, chieflyAffected f → ¬ directlyUnites f) :
    ¬ directlyUnites will := restriction will fault

/-- II-II.27.4, s. c.. The opposing argument compares the ending of enigmatic cognition with the enduring charity of First Corinthians 13. -/
theorem pauls_endurance_of_charity_rules_out_every_such_act_being_in_the_class_of_mediation_that_ceases
    {A : Type}
    (whollyDependentOnPassingMedium ceases : A → Prop)
    (charity : A)
    (endurance : ¬ ceases charity)
    (passing : ∀ a, whollyDependentOnPassingMedium a → ceases a) :
    ¬ whollyDependentOnPassingMedium charity := fun h => endurance (passing charity h)

/-- II-II.27.4, ad 1. Aquinas locates the starting point of appetition in the very thing reached at the end of knowing. An effect as a way to knowledge need not intervene as the object of this act of love. -/
theorem the_object_reached_through_an_effect_can_be_the_first_direct_object_of_love
    {P O : Type}
    (learnsBy : P → O → O → Prop)
    (terminatesIn directlyLoves : P → O → Prop)
    (person : P)
    (effect cause : O)
    (knowledge : learnsBy person effect cause)
    (term : ∀ p x y, learnsBy p x y → terminatesIn p y)
    (appetite : ∀ p y, terminatesIn p y → directlyLoves p y) :
    learnsBy person effect cause ∧ directlyLoves person cause := ⟨knowledge, appetite person cause (term person effect cause knowledge)⟩

/-- II-II.27.4, ad 2. The reply calls the passage a kind of circulation. Cognition rises from created effects to the divine end. Love extends to creatures for the sake of that end. -/
theorem the_created_effect_and_the_divine_end_are_traversed_in_opposite_orders_by_knowledge_and_love
    {O : Type}
    (knowledgePasses loveExtends : O → O → Prop)
    (creature god : O)
    (ascent : knowledgePasses creature god)
    (descent : loveExtends god creature)
    (distinct : creature ≠ god) :
    ∃ a b, a ≠ b ∧ knowledgePasses a b ∧ loveExtends b a := ⟨creature, god, distinct, ascent, descent⟩

/-- II-II.27.4, ad 3. The reply distinguishes bare cognition from the charity that removes sinful aversion and unites the soul with God. -/
theorem acquaintance_alone_can_coexist_with_the_aversion_that_charity_overcomes
    {P : Type}
    (knowledgeable charity averted : P → Prop)
    (person : P)
    (knowledge : knowledgeable person)
    (aversion : averted person)
    (conversion : ∀ p, charity p → ¬ averted p) :
    ∃ p, knowledgeable p ∧ ¬ charity p := ⟨person, knowledge, fun h => conversion person h aversion⟩

end Aquinas.ActsAndTheGroundsOfLoveDisputed
