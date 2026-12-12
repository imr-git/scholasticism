import Scholasticism.Aquinas.SharedGoodsAndRecipientsDisputed

namespace Aquinas.NatureFaultAndGoodwillDisputed

/-- II-II.25.5, arg. 1. The objection reads Romans 7 and Philippians 1 as a refusal of the body’s company and takes this as evidence against loving it. -/
theorem pauls_words_would_exclude_love_of_the_body_if_they_rejected_its_nature_rather_than_its_present_condition
    {B : Type}
    (refusesBodilyNature lovesBody : B → Prop)
    (ownBody : B)
    (readingOfPaul : refusesBodilyNature ownBody)
    (incompatibility : ∀ b, refusesBodilyNature b → ¬ lovesBody b) :
    ¬ lovesBody ownBody := incompatibility ownBody readingOfPaul

/-- II-II.25.5, arg. 2. The objector makes the same mode of divine enjoyment necessary in every object of charitable love. -/
theorem the_inability_of_a_body_itself_to_know_and_love_god_excludes_it_only_under_a_direct_participation_test
    {B : Type}
    (directDivineEnjoyment charitablyLoved : B → Prop)
    (body : B)
    (bodilyLimit : ¬ directDivineEnjoyment body)
    (restriction : ∀ b, charitablyLoved b → directDivineEnjoyment b) :
    ¬ charitablyLoved body := fun h => bodilyLimit (restriction body h)

/-- II-II.25.5, arg. 3. The objector requires a recipient capable of returning charity to the person doing the loving. -/
theorem the_reciprocity_objection_would_apply_to_love_of_the_body_only_if_the_body_were_a_second_person
    {B : Type}
    (returnsCharity charitablyLoved : B → Prop)
    (body : B)
    (noSeparateAgent : ¬ returnsCharity body)
    (interpersonalRestriction : ∀ b, charitablyLoved b → returnsCharity b) :
    ¬ charitablyLoved body := fun h => noSeparateAgent (interpersonalRestriction body h)

/-- II-II.25.5, s. c.. On Christian Doctrine supplies the item in the list under which the body is to be loved. -/
theorem augustines_fourfold_enumeration_places_ones_own_body_among_what_should_be_loved
    {O : Type}
    (onAugustinianList dueLove : O → Prop)
    (body : O)
    (enumeration : onAugustinianList body)
    (listMeaning : ∀ x, onAugustinianList x → dueLove x) :
    dueLove body := listMeaning body enumeration

/-- II-II.25.5, ad 1. Aquinas reads Second Corinthians 5 alongside Romans 7 and Philippians 1. The desire concerns release from corruption rather than the disappearance of bodily nature. -/
theorem wishing_the_body_free_of_corruption_can_express_love_of_its_nature
    {B : Type}
    (createdForGood obstructed seeksHealing lovesCreatedBody : B → Prop)
    (body : B)
    (creation : createdForGood body)
    (corruption : obstructed body)
    (love : ∀ b, createdForGood b → lovesCreatedBody b)
    (care : ∀ b, lovesCreatedBody b → obstructed b → seeksHealing b) :
    lovesCreatedBody body ∧ seeksHealing body := Aquinas.CharityAndItsObjects.loving_the_body_can_include_willing_its_healing createdForGood obstructed seeksHealing lovesCreatedBody body creation corruption love care

/-- II-II.25.5, ad 2. Aquinas cites Augustine on bodily incorruption following fruition and also notes the role of bodily acts in seeking the end. -/
theorem bodily_participation_in_beatitude_can_be_consequent_on_the_souls_fruition
    {P B : Type}
    (enjoysGod : P → Prop)
    (bodyOf : P → B)
    (sharesInIncorruption directlyKnowsGod : B → Prop)
    (person : P)
    (fruition : enjoysGod person)
    (overflow : ∀ p, enjoysGod p → sharesInIncorruption (bodyOf p))
    (bodilyMode : ¬ directlyKnowsGod (bodyOf person)) :
    ∃ b, sharesInIncorruption b ∧ ¬ directlyKnowsGod b := ⟨bodyOf person, overflow person fruition, bodilyMode⟩

/-- II-II.25.5, ad 3. The reply restricts the reciprocity condition to friendship toward another and applies it to the case of care for one’s own body. -/
theorem one_persons_concern_for_their_body_is_distinct_from_two_persons_reciprocating_goodwill
    {P B : Type}
    (caresFor : P → B → Prop)
    (bodyOf : P → B)
    (person : P)
    (reciprocatesAsPerson : B → Prop)
    (bodilyCare : caresFor person (bodyOf person))
    (noSecondPerson : ¬ reciprocatesAsPerson (bodyOf person)) :
    ¬ (∀ p b, caresFor p b → reciprocatesAsPerson b) := fun h => noSecondPerson (h person (bodyOf person) bodilyCare)

/-- II-II.25.6, arg. 1. The objector cites David’s profession of hatred of the wicked while taking David to possess charity. -/
theorem the_objection_from_the_psalm_requires_reading_disapproval_of_wickedness_as_unqualified_hatred_of_the_person
    {P : Type}
    (hasCharity censuresWicked describedAsHatingPersons : P → Prop)
    (david : P)
    (charity : hasCharity david)
    (psalm : censuresWicked david)
    (reading : ∀ p, censuresWicked p → describedAsHatingPersons p) :
    ∃ p, hasCharity p ∧ describedAsHatingPersons p := ⟨david, charity, reading david psalm⟩

/-- II-II.25.6, arg. 2. The objection cites punitive passages in the Psalms and Exodus and takes the appearance of hostility as evidence about the agent’s love. The proof makes the disputed evidential step explicit. -/
theorem the_inference_from_a_penal_action_to_absence_of_love_needs_a_rule_about_what_that_action_expresses
    {A : Type}
    (appearsHostile manifestsAbsenceOfLove : A → Prop)
    (act : A)
    (appearance : appearsHostile act)
    (evidentialRule : ∀ a, appearsHostile a → manifestsAbsenceOfLove a) :
    manifestsAbsenceOfLove act := evidentialRule act appearance

/-- II-II.25.6, arg. 3. The objector reads a Psalm’s imprecation as a wish for harm and invokes the friend’s willing what is good for the other. -/
theorem the_imprecatory_objection_requires_the_psalm_to_express_a_wish_for_the_persons_evil
    {U : Type}
    (wishesEvil expressesFriendship : U → Prop)
    (utterance : U)
    (imprecatoryReading : wishesEvil utterance)
    (friendship : ∀ u, expressesFriendship u → ¬ wishesEvil u) :
    ¬ expressesFriendship utterance := fun h => friendship utterance h imprecatoryReading

/-- II-II.25.6, arg. 4. The objection takes sharing a friend’s joys and wishes to require endorsement of what the wrongdoer wants. -/
theorem requiring_agreement_with_every_present_wish_would_exclude_love_of_someone_whose_wish_is_wrong
    {P G : Type}
    (lovesPerson : P → Prop)
    (consentsTo : P → G → Prop)
    (person : P)
    (wrongAim : G)
    (disagreement : ¬ consentsTo person wrongAim)
    (unrestrictedAgreement : ∀ p, lovesPerson p → consentsTo p wrongAim) :
    ¬ lovesPerson person := fun h => disagreement (unrestrictedAgreement person h)

/-- II-II.25.6, arg. 5. The objection reads Second Corinthians 6 about withdrawing alongside Aristotle’s friendship in shared life. -/
theorem the_objection_from_separation_requires_unrestricted_company_as_a_necessary_condition_of_love
    {P : Type}
    (loved maintainsCompany : P → Prop)
    (person : P)
    (separationReading : ¬ maintainsCompany person)
    (universalCompany : ∀ p, loved p → maintainsCompany p) :
    ¬ loved person := fun h => separationReading (universalCompany person h)

/-- II-II.25.6, s. c.. The opposing authority reads the command to love one’s neighbor as extending to every human person. -/
theorem augustines_universal_neighbor_rule_includes_a_person_whose_wrongdoing_does_not_remove_their_human_nature
    {P : Type}
    (human neighbor owedCharitableLove : P → Prop)
    (wrongdoer : P)
    (nature : human wrongdoer)
    (augustine : ∀ p, human p → neighbor p)
    (command : ∀ p, neighbor p → owedCharitableLove p) :
    owedCharitableLove wrongdoer := command wrongdoer (augustine wrongdoer nature)

/-- II-II.25.6, ad 1. Aquinas interprets the intense hatred in the Psalm as opposition to an iniquity that harms the person. -/
theorem opposing_a_fault_that_harms_someone_can_follow_from_willing_that_persons_good
    {P F : Type}
    (capable willsBeatitude : P → Prop)
    (impedes opposes : F → P → Prop)
    (person : P)
    (fault : F)
    (capacity : capable person)
    (harm : impedes fault person)
    (love : ∀ p, capable p → willsBeatitude p)
    (response : ∀ f p, impedes f p → willsBeatitude p → opposes f p) :
    willsBeatitude person ∧ opposes fault person := Aquinas.CharityAndItsObjects.a_persons_capacity_for_beatitude_and_the_fault_have_distinct_objects capable willsBeatitude impedes opposes person fault capacity harm love response

/-- II-II.25.6, ad 2. Aquinas opens this reply with Aristotle’s comparison between helping a friend regain virtue and helping recover money. This selected consequence concerns the duty of assistance where recovery is hoped for. -/
theorem the_hoped_for_recovery_of_a_friend_gives_a_reason_to_offer_help_toward_virtue
    {P : Type}
    (friend mayRecoverVirtue owedRestorativeHelp : P → Prop)
    (person : P)
    (friendship : friend person)
    (hope : mayRecoverVirtue person)
    (aristotelianRule : ∀ p, friend p → mayRecoverVirtue p → owedRestorativeHelp p) :
    owedRestorativeHelp person := aristotelianRule person friendship hope

/-- II-II.25.6, ad 3. The reply gives three constructions of imprecatory texts. The first construes prediction and the third desires removal of wrongdoing while the person remains. -/
theorem prediction_and_wishing_to_remove_a_fault_are_readings_distinct_from_wishing_to_harm_the_person
    {U : Type}
    (imprecatoryText predictsOutcome willsPersonalHarm : U → Prop)
    (saying : U)
    (wording : imprecatoryText saying)
    (propheticReading : predictsOutcome saying)
    (predictiveNotOptative : ¬ willsPersonalHarm saying) :
    predictsOutcome saying ∧ ¬ (∀ u, imprecatoryText u → willsPersonalHarm u) := ⟨propheticReading, fun h => predictiveNotOptative (h saying wording)⟩

/-- II-II.25.6, ad 4. The reply invokes Jeremiah 15 to distinguish a wish that someone come to desire what is good from assent to a present wrongful wish. -/
theorem love_can_seek_a_change_in_a_friends_aim_instead_of_endorsing_its_present_object
    {P : Type}
    (seeksFriendsReform endorsesCurrentWish : P → Prop)
    (friend : P)
    (reform : seeksFriendsReform friend)
    (refusal : ¬ endorsesCurrentWish friend) :
    ¬ (∀ p, seeksFriendsReform p → endorsesCurrentWish p) := fun h => refusal (h friend reform)

/-- II-II.25.6, ad 5. Aquinas reads Matthew 9 about eating with sinners alongside Second Corinthians 6, distinguishing company from consent. -/
theorem the_meal_in_matthew_can_be_shared_without_consent_to_the_wrong_in_question
    {P : Type}
    (sharesMeal consentsToFault : P → P → Prop)
    (host guest : P)
    (matthew : sharesMeal host guest)
    (differentPurpose : ¬ consentsToFault host guest) :
    ¬ (∀ p q, sharesMeal p q → consentsToFault p q) := fun h => differentPurpose (h host guest matthew)

/-- II-II.25.7, arg. 1. The objector invokes the self-love founding the earthly city and takes this to establish self-love in the wrongdoer. -/
theorem augustines_account_of_babylon_concerns_a_form_of_self_love_capable_of_motivating_fault
    {P : Type}
    (selfPreferred contemptForGod : P → Prop)
    (person : P)
    (earthlyCity : contemptForGod person)
    (augustineReading : ∀ p, contemptForGod p → selfPreferred p) :
    ∃ p, selfPreferred p ∧ contemptForGod p := ⟨person, augustineReading person earthlyCity, earthlyCity⟩

/-- II-II.25.7, arg. 2. The objector reasons that wrongdoing leaves natural being in place, including a creature’s appetite for self-preservation. -/
theorem retention_of_nature_preserves_the_natural_desire_for_ones_own_good
    {P : Type}
    (human naturallySeeksPreservation : P → Prop)
    (wrongdoer : P)
    (preservedNature : human wrongdoer)
    (naturalAppetite : ∀ p, human p → naturallySeeksPreservation p) :
    naturallySeeksPreservation wrongdoer := naturalAppetite wrongdoer preservedNature

/-- II-II.25.7, arg. 3. Dionysius says that good is lovable to all. The objection adds people who regard themselves as good. -/
theorem the_mistaken_appraisal_of_oneself_as_good_can_motivate_an_apparent_self_love
    {P : Type}
    (takesSelfAsGood lovesApparentGood : P → Prop)
    (person : P)
    (estimate : takesSelfAsGood person)
    (dionysianPremise : ∀ p, takesSelfAsGood p → lovesApparentGood p) :
    lovesApparentGood person := dionysianPremise person estimate

/-- II-II.25.7, s. c.. The text cited as the opposing authority interprets loving iniquity as hatred of one’s own soul. -/
theorem the_psalm_connects_love_of_iniquity_with_opposition_to_the_good_of_ones_soul
    {P : Type}
    (delightsInIniquity actsAgainstOwnSoul : P → Prop)
    (person : P)
    (loveOfWrong : delightsInIniquity person)
    (psalm : ∀ p, delightsInIniquity p → actsAgainstOwnSoul p) :
    actsAgainstOwnSoul person := psalm person loveOfWrong

/-- II-II.25.7, ad 1. The reply reads Augustine’s qualification reaching as far as contempt of God and distinguishes it from the natural care of self. -/
theorem preferring_an_exterior_good_to_divine_good_specifies_the_self_love_censured_in_the_city_of_god
    {P : Type}
    (choosesExteriorOverDivine censuredSelfLove : P → Prop)
    (person : P)
    (preference : choosesExteriorOverDivine person)
    (qualification : ∀ p, choosesExteriorOverDivine p → censuredSelfLove p) :
    ∃ p, choosesExteriorOverDivine p ∧ censuredSelfLove p := ⟨person, preference, qualification person preference⟩

/-- II-II.25.7, ad 2. Aquinas grants that natural self-love remains and locates the fault in its perversion. -/
theorem the_survival_of_a_natural_appetite_is_compatible_with_disorder_in_its_exercise
    {P : Type}
    (seeksPreservation ordersDesireWell : P → Prop)
    (person : P)
    (natural : seeksPreservation person)
    (disorder : ¬ ordersDesireWell person) :
    ¬ (∀ p, seeksPreservation p → ordersDesireWell p) := fun h => disorder (h person natural)

/-- II-II.25.7, ad 3. Aquinas distinguishes an apparent self-love based on an estimate of goodness from a true willing of one’s good. -/
theorem a_favorable_appraisal_of_oneself_does_not_establish_genuine_self_love_if_ones_inward_good_is_damaged
    {P : Type}
    (seeksApparentGood damagesInnerGood trulyLovesSelf : P → Prop)
    (person : P)
    (estimate : seeksApparentGood person)
    (damage : damagesInnerGood person)
    (selfFriendship : ∀ p, trulyLovesSelf p → ¬ damagesInnerGood p) :
    seeksApparentGood person ∧ ¬ trulyLovesSelf person := Aquinas.CharityAndItsObjects.misidentifying_ones_chief_good_can_undermine_true_self_love seeksApparentGood damagesInnerGood trulyLovesSelf person estimate damage selfFriendship

/-- II-II.25.8, arg. 1. The objection distinguishes the many who obtain pardon in the Lord’s Prayer from the few showing the great love of enemies described by Augustine. -/
theorem augustines_rarity_observation_would_exclude_a_universal_duty_only_if_it_concerned_the_same_form_of_enemy_love
    {P : Type}
    (pardoned hasCharity showsExtraordinaryEnemyLove : P → Prop)
    (person : P)
    (pardon : pardoned person)
    (charityNecessary : ∀ p, pardoned p → hasCharity p)
    (augustineReading : ¬ showsExtraordinaryEnemyLove person) :
    ¬ (∀ p, hasCharity p → showsExtraordinaryEnemyLove p) := fun h => augustineReading (h person (charityNecessary person pardon))

/-- II-II.25.8, arg. 2. The objection compares natural contraries such as sheep and wolf and considers the enemy only in the aspect of opposition. -/
theorem natural_aversion_to_a_contrary_excludes_enemy_love_only_if_hostility_exhausts_the_persons_relevant_description
    {P : Type}
    (hostile avoidedAsHostile whollyUnlovable : P → Prop)
    (enemy : P)
    (opposition : hostile enemy)
    (naturalReaction : ∀ p, hostile p → avoidedAsHostile p)
    (extension : ∀ p, avoidedAsHostile p → whollyUnlovable p) :
    whollyUnlovable enemy := extension enemy (naturalReaction enemy opposition)

/-- II-II.25.8, arg. 3. The objection invokes the reproach to David in Second Samuel and extends that characterization to every sense of love of enemies. -/
theorem joabs_reproach_concerns_a_reading_of_loving_enemies_that_treats_enmity_itself_as_a_good
    {A : Type}
    (lovesEnmity wrong : A → Prop)
    (reproachedAct : A)
    (joabReading : lovesEnmity reproachedAct)
    (perversion : ∀ a, lovesEnmity a → wrong a) :
    wrong reproachedAct := perversion reproachedAct joabReading

/-- II-II.25.8, s. c.. Matthew 5 commands love for enemies. Its scope applies to the present case under the description enemy. -/
theorem matthews_command_includes_a_person_who_remains_an_enemy_in_the_group_to_be_loved
    {P : Type}
    (enemy owedLove : P → Prop)
    (person : P)
    (enmity : enemy person)
    (matthew : ∀ p, enemy p → owedLove p) :
    ∃ p, enemy p ∧ owedLove p := ⟨person, enmity, matthew person enmity⟩

/-- II-II.25.8, ad 1. The reply refers to the respondeo’s distinction between excluding no enemy from general care and performing a particular act beyond that obligation. -/
theorem the_collective_scope_of_neighbor_love_can_include_an_enemy_before_any_exceptional_personal_favor
    {P : Type}
    (neighbor enemy lovesUnderGeneralCharity : P → Prop)
    (person : P)
    (hostility : enemy person)
    (humanity : neighbor person)
    (generalRule : ∀ p, neighbor p → lovesUnderGeneralCharity p) :
    ∃ p, enemy p ∧ lovesUnderGeneralCharity p := Aquinas.CharityAndItsObjects.an_enemy_still_falls_under_general_neighbor_love neighbor enemy lovesUnderGeneralCharity person hostility humanity generalRule

/-- II-II.25.8, ad 2. The reply distinguishes disapproval of hostility from love for a human being capable of beatitude. -/
theorem a_person_can_be_a_natural_neighbor_and_an_enemy_under_distinct_descriptions
    {P : Type}
    (hostile capableOfBeatitude owedLove : P → Prop)
    (person : P)
    (enmity : hostile person)
    (nature : capableOfBeatitude person)
    (love : ∀ p, capableOfBeatitude p → owedLove p) :
    ∃ p, hostile p ∧ owedLove p := ⟨person, enmity, love person nature⟩

/-- II-II.25.8, ad 3. Aquinas restricts the reproached sense of the expression to willing the enmity as enmity. -/
theorem loving_someone_who_is_an_enemy_does_not_require_loving_the_enmity
    {P : Type}
    (lovesPerson approvesHostility : P → Prop)
    (enemy : P)
    (charity : lovesPerson enemy)
    (disapproval : ¬ approvesHostility enemy) :
    ¬ (∀ p, lovesPerson p → approvesHostility p) := fun h => disapproval (h enemy charity)

end Aquinas.NatureFaultAndGoodwillDisputed
