import Scholasticism.Aquinas.TertiaNativity
import Scholasticism.Lombard.InstitutionAndPrefigurationArguments
import Scholasticism.Lombard.BaptismalMinistryAndConfirmationArguments

namespace Aquinas.Tertia

/-- ST III.38.1. John’s baptism as preparation. -/
theorem a_preparatory_rite_can_connect_a_public_witness_to_the_coming_rite
    (E : Type)
    (john christ people : E)
    (testifiesTo preparesFor : E → E → Prop)
    (witness : testifiesTo john christ)
    (catechesis : preparesFor people christ)
    : ∃ endPoint, testifiesTo john endPoint ∧ preparesFor people endPoint := ⟨christ, witness, catechesis⟩

/-- ST III.38.2. The origin of a rite and the power of its effect. -/
theorem a_divine_commission_does_not_make_every_effect_superhuman
    (E : Type)
    (rite : E)
    (commissionedByGod exceedsHumanPower : E → Prop)
    (mission : commissionedByGod rite)
    (humanEffect : ¬ exceedsHumanPower rite)
    : ¬ (∀ x, commissionedByGod x → exceedsHumanPower x) := fun h => humanEffect (h rite mission)

/-- ST III.38.3. Disposition and conferral. -/
theorem preparation_for_grace_does_not_itself_identify_a_rite_as_conferring_grace
    (E : Type)
    (johnsRite : E)
    (disposesToGrace confersGrace : E → Prop)
    (preparation : disposesToGrace johnsRite)
    (distinction : ¬ confersGrace johnsRite)
    : ¬ (∀ x, disposesToGrace x → confersGrace x) := fun h => distinction (h johnsRite preparation)

/-- ST III.38.4. Other recipients of John’s baptism. -/
theorem a_rite_for_other_recipients_can_prepare_them_for_christ
    (E : Type)
    (john christ disciple : E)
    (baptizes prepares : E → E → Prop)
    (other : disciple ≠ christ)
    (washing : baptizes john disciple)
    (preparation : ∀ x, baptizes john x → prepares x christ)
    : ∃ x, x ≠ christ ∧ prepares x christ := ⟨disciple, other, preparation disciple washing⟩

/-- ST III.38.5. Why John continued after baptizing Christ. -/
theorem a_precursors_remaining_task_can_survive_a_single_event
    (E : Type)
    (afterBaptism : E)
    (stillDirectsHearers precursorHasPurpose : E → Prop)
    (witness : stillDirectsHearers afterBaptism)
    (preparation : ∀ t, stillDirectsHearers t → precursorHasPurpose t)
    : precursorHasPurpose afterBaptism := preparation afterBaptism witness

/-- ST III.38.6. Aquinas’s disagreement with Lombard. -/
theorem receiving_water_without_christian_baptism_leaves_the_whole_rite_due
    (E : Type)
    (recipient : E)
    (johnsWater receivedChristianBaptism requiresChristianBaptism : E → Prop)
    (former : johnsWater recipient)
    (distinction : ∀ x, johnsWater x → ¬ receivedChristianBaptism x)
    (completion : ∀ x, ¬ receivedChristianBaptism x → requiresChristianBaptism x)
    : requiresChristianBaptism recipient := completion recipient (distinction recipient former)

/-- ST III.39.1. The baptism of one who needs no cleansing. -/
theorem an_exemplary_action_can_be_undertaken_without_the_defect_it_cures_in_others
    (E : Type)
    (christ : E)
    (receivesBaptism needsCleansing setsExample : E → Prop)
    (receives : receivesBaptism christ)
    (innocence : ¬ needsCleansing christ)
    (exampleRule : ∀ x, receivesBaptism x → setsExample x)
    : setsExample christ ∧ ¬ needsCleansing christ := ⟨exampleRule christ receives, innocence⟩

/-- ST III.39.2. Two baptisms in Augustine’s comparison. -/
theorem the_rite_christ_receives_can_differ_from_the_one_he_institutes
    (E F : Type)
    (christ : E)
    (johnsRite christianRite : F)
    (receives institutes : E → F → Prop)
    (reception : receives christ johnsRite)
    (institution : institutes christ christianRite)
    (distinction : johnsRite ≠ christianRite)
    : ∃ x y, receives christ x ∧ institutes christ y ∧ x ≠ y := ⟨johnsRite, christianRite, reception, institution, distinction⟩

/-- ST III.39.3. Age and entry into public work. -/
theorem parallel_ages_make_a_biblical_comparison_available
    (ageOfChrist ageOfJoseph ageOfDavid : Nat)
    (christ : ageOfChrist = 30)
    (joseph : ageOfJoseph = 30)
    (david : ageOfDavid = 30)
    : ageOfChrist = ageOfJoseph ∧ ageOfChrist = ageOfDavid := ⟨christ.trans joseph.symm, christ.trans david.symm⟩

/-- ST III.39.4. The Jordan and the promised inheritance. -/
theorem the_jordan_connects_two_crossings_ordered_to_promised_ends
    (E F : Type)
    (jordan : E)
    (promisedLand heaven : F)
    (typifiesPassageTo : E → F → Prop)
    (israel : typifiesPassageTo jordan promisedLand)
    (baptism : typifiesPassageTo jordan heaven)
    (distinguishEnds : promisedLand ≠ heaven)
    : ∃ x y, typifiesPassageTo jordan x ∧ typifiesPassageTo jordan y ∧ x ≠ y := ⟨promisedLand, heaven, israel, baptism, distinguishEnds⟩

/-- ST III.39.5. The opened heavens. -/
theorem the_opening_of_heaven_can_signify_access_for_those_baptized
    (E : Type)
    (sign : E)
    (openHeaven signifiesHeavenlyPower signifiesAccess : E → Prop)
    (manifestation : openHeaven sign)
    (source : ∀ x, openHeaven x → signifiesHeavenlyPower x)
    (endRule : ∀ x, openHeaven x → signifiesAccess x)
    : signifiesHeavenlyPower sign ∧ signifiesAccess sign := ⟨source sign manifestation, endRule sign manifestation⟩

/-- ST III.39.6. The descent of the Spirit. -/
theorem a_manifestation_on_the_exemplar_can_announce_a_gift_to_others
    (E : Type)
    (christ baptized : E)
    (spiritShownOn giftSignifiedFor : E → Prop)
    (epiphany : spiritShownOn christ)
    (exemplar : ∀ x, spiritShownOn x → giftSignifiedFor baptized)
    : giftSignifiedFor baptized := exemplar christ epiphany

/-- ST III.39.7. The reality of the dove. -/
theorem a_real_visible_sign_need_not_be_assumed_into_a_divine_person
    (E : Type)
    (dove : E)
    (realBody assumedPersonally : E → Prop)
    (visibility : realBody dove)
    (manifestationOnly : ¬ assumedPersonally dove)
    : ¬ (∀ x, realBody x → assumedPersonally x) := fun h => manifestationOnly (h dove visibility)

/-- ST III.39.8. The Father’s voice at baptism. -/
theorem an_exemplar_of_adoption_can_manifest_the_prior_natural_sonship
    (E : Type)
    (son : E)
    (naturalSon declaredByFather exemplarOfAdoption : E → Prop)
    (eternal : naturalSon son)
    (voice : declaredByFather son)
    (pattern : ∀ x, naturalSon x → declaredByFather x → exemplarOfAdoption x)
    : exemplarOfAdoption son := pattern son eternal voice

/-- ST III.40.1. A public life fitted to the end of the Incarnation. -/
theorem public_proclamation_requires_access_to_the_people_addressed
    (E : Type)
    (teacher : E)
    (commissionedToPreach availableToHearers whollySolitary : E → Prop)
    (mission : commissionedToPreach teacher)
    (endRule : ∀ x, commissionedToPreach x → availableToHearers x)
    (withdrawal : ∀ x, whollySolitary x → ¬ availableToHearers x)
    : ¬ whollySolitary teacher := fun h => withdrawal teacher h (endRule teacher mission)

/-- ST III.40.2. Food, drink and accommodation to hearers. -/
theorem sharing_ordinary_habits_can_serve_a_mission_of_teaching_among_others
    (E : Type)
    (teacher : E)
    (livesAmongPeople sharesOrdinaryMeals reachesHearers : E → Prop)
    (life : livesAmongPeople teacher)
    (meals : sharesOrdinaryMeals teacher)
    (accommodation : ∀ x, livesAmongPeople x → sharesOrdinaryMeals x → reachesHearers x)
    : reachesHearers teacher := accommodation teacher life meals

/-- ST III.40.3. Poverty and the work of proclamation. -/
theorem voluntary_poverty_removes_a_particular_care_from_a_public_ministry
    (E : Type)
    (preacher : E)
    (encumberedByPossessions freeForMinistry chosenPoverty : E → Prop)
    (poverty : chosenPoverty preacher)
    (freedom : ∀ x, chosenPoverty x → ¬ encumberedByPossessions x)
    (service : ∀ x, ¬ encumberedByPossessions x → freeForMinistry x)
    : freeForMinistry preacher := service preacher (freedom preacher poverty)

/-- ST III.40.4. Christ’s observance of the Law. -/
theorem fulfilling_the_law_can_serve_the_release_of_those_under_it
    (E : Type)
    (christ : E)
    (observesLaw actsForThoseUnderLaw exemplifiesObedience : E → Prop)
    (observance : observesLaw christ)
    (redemption : actsForThoseUnderLaw christ)
    (model : ∀ x, observesLaw x → exemplifiesObedience x)
    : exemplifiesObedience christ ∧ actsForThoseUnderLaw christ := ⟨model christ observance, redemption⟩

/-- ST III.41.1. The purpose of enduring temptation. -/
theorem undergoing_temptation_can_ground_help_for_the_tempted_without_consenting_to_sin
    (E : Type)
    (christ : E)
    (undergoneTemptation helpsTempted consentsToSin : E → Prop)
    (experience : undergoneTemptation christ)
    (aid : ∀ x, undergoneTemptation x → helpsTempted x)
    (innocence : ¬ consentsToSin christ)
    : helpsTempted christ ∧ ¬ consentsToSin christ := ⟨aid christ experience, innocence⟩

/-- ST III.41.2. The desert and the reversal of exile. -/
theorem a_wilderness_encounter_can_reverse_the_former_defeat_in_the_reading
    (E : Type)
    (wilderness : E)
    (sceneOfExile sceneOfVictory : E → Prop)
    (adam : sceneOfExile wilderness)
    (christ : sceneOfVictory wilderness)
    : ∃ x, sceneOfExile x ∧ sceneOfVictory x := ⟨wilderness, adam, christ⟩

/-- ST III.41.3. The preceding fast. -/
theorem a_fast_can_prepare_for_combat_while_its_limit_attests_real_humanity
    (E : Type)
    (fast : E)
    (disciplinesDesire boundedLikeProphets fittedToCombat avoidsAppearanceOfPhantom : E → Prop)
    (discipline : disciplinesDesire fast)
    (limit : boundedLikeProphets fast)
    (preparation : ∀ x, disciplinesDesire x → fittedToCombat x)
    (witness : ∀ x, boundedLikeProphets x → avoidsAppearanceOfPhantom x)
    : fittedToCombat fast ∧ avoidsAppearanceOfPhantom fast := ⟨preparation fast discipline, witness fast limit⟩

/-- ST III.41.4. The progression of the three temptations. -/
theorem a_series_of_suggestions_can_be_ordered_by_advancing_severity
    (E : Type)
    (food display dominion : E)
    (leadsOnTo : E → E → Prop)
    (first : leadsOnTo food display)
    (second : leadsOnTo display dominion)
    : ∃ middle, leadsOnTo food middle ∧ leadsOnTo middle dominion := ⟨display, first, second⟩

/-- ST III.38.6 co. The explicitly named Master assigns two different outcomes. Aquinas accepts the first, but says the absence of sacramental grace and character in John’s water and the need for the whole instituted rite also reach the believer. -/
theorem aquinas_accepts_the_ephesian_washing_but_requires_the_whole_rite_also_for_lombards_instructed_group {Person : Type}
    (uninstructed believer : Person)
    (johns knowsTrinity reliesOnJohn masterWashed hands receivesSpirit : Person → Prop)
    (givesGrace imprintsCharacter receivedByJohn mustReceiveWhole : Person → Prop)
    (first : johns uninstructed ∧ ¬ knowsTrinity uninstructed ∧ reliesOnJohn uninstructed)
    (second : johns believer ∧ knowsTrinity believer ∧ ¬ reliesOnJohn believer)
    (firstTreatment : ∀ p, johns p → ¬ knowsTrinity p → reliesOnJohn p → masterWashed p)
    (secondTreatment : ∀ p, johns p → knowsTrinity p → ¬ reliesOnJohn p → hands p ∧ ¬ masterWashed p)
    (apostolicGift : ∀ p, hands p → receivesSpirit p)
    (waterOnly : ∀ p, johns p → ¬ givesGrace p ∧ ¬ imprintsCharacter p)
    (christianRite : ∀ p, receivedByJohn p → imprintsCharacter p)
    (whole : ∀ p, ¬ receivedByJohn p → mustReceiveWhole p) :
    (masterWashed uninstructed ∧ mustReceiveWhole uninstructed) ∧ ((hands believer ∧ receivesSpirit believer ∧ ¬ masterWashed believer) ∧ (¬ givesGrace believer ∧ ¬ imprintsCharacter believer ∧ mustReceiveWhole believer)) ∧ ¬ (∀ p, hands p → ¬ masterWashed p → ¬ mustReceiveWhole p) := by
  have report := Lombard.lombard_assigns_baptism_to_the_uninstructed_disciples_and_hands_without_a_new_washing_to_the_believing_disciples_of_john uninstructed believer johns knowsTrinity reliesOnJohn masterWashed hands receivesSpirit first second firstTreatment secondTreatment apostolicGift
  have missing : ∀ p, johns p → ¬ receivedByJohn p := fun p water was => (waterOnly p water).2 (christianRite p was)
  have due := fun p (prior : johns p) => receiving_water_without_christian_baptism_leaves_the_whole_rite_due Person p johns receivedByJohn mustReceiveWhole prior missing whole
  have firstDue := due uninstructed first.1
  have secondDue := due believer second.1
  have defects := waterOnly believer second.1
  exact ⟨⟨report.1, firstDue⟩, ⟨report.2.1, defects.1, defects.2, secondDue⟩, fun handsAlone => handsAlone believer report.2.1.1 report.2.1.2.2 secondDue⟩

/-- ST III.38.6 arg. 4 The objection infers a different outcome for the fully instructed recipients by treating ignorance of the Spirit as required for any new washing after John. -/
theorem the_objection_from_the_ephesians_requires_treating_their_ignorance_as_a_necessary_condition {Person : Type}
    (ephesian instructed : Person)
    (johns ignorant newWashing : Person → Prop)
    (ephesus : johns ephesian ∧ ignorant ephesian ∧ newWashing ephesian)
    (other : johns instructed ∧ ¬ ignorant instructed)
    (proposedCause : ∀ p, johns p → newWashing p → ignorant p) :
    (ignorant ephesian ∧ newWashing ephesian) ∧ ¬ newWashing instructed := by
  exact ⟨ephesus.2, fun more => other.2 (proposedCause instructed other.1 more)⟩

/-- ST III.38.6 ad 4 The ignorance noted at Ephesus is insufficient as the whole explanation. An instructed recipient of John alone still requires Christ’s baptism. -/
theorem knowing_the_trinity_excludes_ignorance_as_the_whole_reason_for_a_further_rite {Person : Type}
    (ephesian instructed : Person)
    (johns ignorant receivedChrist mustReceive : Person → Prop)
    (ephesus : johns ephesian ∧ ignorant ephesian)
    (knowledge : johns instructed ∧ ¬ ignorant instructed)
    (defect : ∀ p, johns p → ¬ receivedChrist p)
    (whole : ∀ p, ¬ receivedChrist p → mustReceive p) :
    (ignorant ephesian ∧ mustReceive ephesian) ∧ (¬ ignorant instructed ∧ mustReceive instructed) ∧ ¬ (∀ p, johns p → mustReceive p → ignorant p) := by
  have due := fun p (water : johns p) => receiving_water_without_christian_baptism_leaves_the_whole_rite_due Person p johns receivedChrist mustReceive water defect whole
  have informed := due instructed knowledge.1
  exact ⟨⟨ephesus.2, due ephesian ephesus.1⟩, ⟨knowledge.2, informed⟩, fun sole => knowledge.2 (sole instructed knowledge.1 informed)⟩

/-- ST III.38.6 arg. 1 The objector transfers the nonrepetition in Samaria to John’s recipient by assuming that the dignity of a minister orders the sufficiency of the earlier washing. -/
theorem transferring_the_samaritan_exemption_to_johns_recipients_requires_a_rule_about_ministerial_rank {Person : Type}
    (samaritan recipient john philip : Person)
    (washedBy atLeast : Person → Person → Prop)
    (hands needsWashing : Person → Prop)
    (samaria : washedBy samaritan philip ∧ hands samaritan ∧ ¬ needsWashing samaritan)
    (jordan : washedBy recipient john)
    (rank : atLeast john philip)
    (transfer : ∀ p q m n, washedBy p m → washedBy q n → atLeast n m → ¬ needsWashing p → ¬ needsWashing q) :
    hands samaritan ∧ ¬ needsWashing recipient := by
  exact ⟨samaria.2.1, transfer samaritan recipient philip john samaria.1 jordan rank samaria.2.2⟩

/-- ST III.38.6 arg. 2 The objector infers John’s washing from discipleship, then treats lack of a washing by Jesus’s own hands as absence of Christian baptism. The apostles’ presumed observance supplies the final inference. -/
theorem the_apostles_prior_discipleship_and_jesuss_own_hands_support_an_exemption_only_with_two_further_premises {Person : Type}
    (apostle : Person)
    (johnsDisciple johnsRite washedByJesus receivedChrist owesChrist : Person → Prop)
    (discipleship : johnsDisciple apostle)
    (firstBridge : ∀ p, johnsDisciple p → johnsRite p)
    (reading : ¬ washedByJesus apostle)
    (secondBridge : ∀ p, receivedChrist p → washedByJesus p)
    (observance : ∀ p, owesChrist p → receivedChrist p) :
    johnsRite apostle ∧ ¬ receivedChrist apostle ∧ ¬ (∀ p, johnsRite p → owesChrist p) := by
  have earlier := firstBridge apostle discipleship
  have none : ¬ receivedChrist apostle := fun given => reading (secondBridge apostle given)
  exact ⟨earlier, none, fun all => none (observance apostle (all apostle earlier))⟩

/-- ST III.38.6 arg. 3 The argument from silence requires the assumption that a baptism required for John would be recorded and that his greater standing transfers his exemption to a recipient. -/
theorem silence_about_john_can_reach_an_exemption_for_his_recipients_only_under_the_objectors_two_bridges {Person : Type}
    (john recipient : Person)
    (lesser : Person → Person → Prop)
    (recorded needsRite : Person → Prop)
    (silence : ¬ recorded john)
    (rank : lesser recipient john)
    (completeness : needsRite john → recorded john)
    (transfer : ∀ p q, lesser p q → needsRite p → needsRite q) :
    ¬ needsRite john ∧ ¬ needsRite recipient := by
  have exempt : ¬ needsRite john := fun need => silence (completeness need)
  exact ⟨exempt, fun need => exempt (transfer recipient john rank need)⟩

/-- ST III.38.6 arg. 5 Romans 10:8 in the Augustinian gloss and Acts 19:4 identify faith in Christ. Only the further sufficiency premise transfers baptismal effect on that ground. -/
theorem the_argument_from_one_faith_requires_identifying_rites_by_the_object_of_faith {Rite Object : Type}
    (johns christian : Rite)
    (christ : Object)
    (objectOfFaith : Rite → Object)
    (cleanses needsWhole : Rite → Prop)
    (acts : objectOfFaith johns = christ)
    (church : objectOfFaith christian = christ)
    (gift : cleanses christian)
    (sufficiency : ∀ x y, objectOfFaith x = objectOfFaith y → cleanses y → cleanses x)
    (noRepetition : ∀ x, cleanses x → ¬ needsWhole x) :
    objectOfFaith johns = objectOfFaith christian ∧ cleanses johns ∧ ¬ needsWhole johns := by
  have shared := acts.trans church.symm
  have effect := sufficiency johns christian shared gift
  exact ⟨shared, effect, noRepetition johns effect⟩

/-- ST III.38.6 s. c. Augustine gives both directions of the comparison. John’s rite leaves the Lord’s baptism due. A recipient of the Lord’s baptism has no need to seek John’s. -/
theorem augustines_asymmetry_requires_the_lords_baptism_after_john_but_no_baptism_of_john_after_the_lords {Person : Type}
    (prior later : Person)
    (johnOnly receivedLord owesLord owesJohn : Person → Prop)
    (earlier : johnOnly prior)
    (christian : receivedLord later)
    (servant : ∀ p, johnOnly p → ¬ receivedLord p)
    (lord : ∀ p, ¬ receivedLord p → owesLord p)
    (endOfPreparation : ∀ p, receivedLord p → ¬ owesJohn p) :
    owesLord prior ∧ ¬ owesJohn later ∧ ¬ (∀ p, johnOnly p → ¬ owesLord p) := by
  have due := receiving_water_without_christian_baptism_leaves_the_whole_rite_due Person prior johnOnly receivedLord owesLord earlier servant lord
  exact ⟨due, endOfPreparation later christian, fun sufficient => sufficient prior earlier due⟩

/-- ST III.38.6 ad 1 Augustine distinguishes the principal from the minister, conditionally naming Judas. Philip’s recipients provide the case of Christian baptism followed by apostolic hands. -/
theorem peter_and_a_hypothetical_judas_can_give_the_same_baptism_while_philips_recipients_receive_hands {Act Agent Quality : Type}
    (peters philips : Act)
    (christ : Agent)
    (principal minister : Act → Agent)
    (quality : Act → Quality)
    (sourceQuality : Agent → Quality)
    (receivedHands needsWashing : Act → Prop)
    (judasAct : Act → Prop)
    (peter : principal peters = christ)
    (philip : principal philips = christ)
    (different : minister peters ≠ minister philips)
    (source : ∀ x, quality x = sourceQuality (principal x))
    (samaria : receivedHands philips)
    (valid : ∀ x, principal x = christ → ¬ needsWashing x)
    (conditional : ∀ x, judasAct x → principal x = christ) :
    (quality peters = quality philips ∧ receivedHands philips ∧ ¬ needsWashing philips) ∧ (∀ x, judasAct x → quality x = quality peters ∧ ¬ needsWashing x) := by
  have same := Lombard.one_principal_gives_equal_sacramental_quality_through_unequal_ministers peters philips christ principal minister quality sourceQuality peter philip different source
  refine ⟨⟨same.1, samaria, valid philips philip⟩, ?_⟩
  intro x supposed
  have shared := conditional x supposed
  exact ⟨by rw [source x, source peters, shared, peter], valid x shared⟩

/-- ST III.38.6 ad 2 Augustine distinguishes the disciples already washed when acting as ministers from the report about Jesus’s own hands at the subsequent ministry. He judges Christian baptism more credible for their prior rite. -/
theorem the_disciples_ministering_baptism_can_be_previously_baptized_even_when_jesus_does_not_wash_the_later_multitude {Person : Type}
    (servant laterRecipient : Person)
    (ministerTo receivedLordFrom : Person → Person → Prop)
    (receivedLord washedByJesus washedBefore : Person → Prop)
    (narrative : ministerTo servant laterRecipient ∧ ¬ washedByJesus laterRecipient)
    (act : ∀ p q, ministerTo p q → receivedLordFrom q p)
    (ownership : ∀ q p, receivedLordFrom q p → receivedLord q)
    (priority : ∀ p q, ministerTo p q → washedBefore p) :
    (washedBefore servant ∧ receivedLord laterRecipient) ∧ ¬ (∀ p, receivedLord p → washedByJesus p) := by
  have received := ownership laterRecipient servant (act servant laterRecipient narrative.1)
  exact ⟨⟨priority servant laterRecipient narrative.1, received⟩, fun exclusive => narrative.2 (exclusive laterRecipient received)⟩

/-- ST III.38.6 ad 3 The Catena transmits a further historical claim under Chrysostom on Matthew. Jerome derives the spiritual baptism from Matthew 3:15. A refusal of the extra historical warrant leaves the latter argument available. -/
theorem the_historical_claim_about_johns_water_baptism_and_jeromes_claim_about_the_spirit_have_distinct_warrants {Case : Type}
    (accepted suspended : Case)
    (waterByJohn spiritForJohn acceptsReport assertsLaterWater : Case → Prop)
    (gospel : waterByJohn accepted ∧ waterByJohn suspended)
    (jerome : ∀ c, waterByJohn c → spiritForJohn c)
    (witness : acceptsReport accepted ∧ ¬ acceptsReport suspended)
    (extra : ∀ c, acceptsReport c ↔ assertsLaterWater c) :
    (spiritForJohn accepted ∧ assertsLaterWater accepted) ∧ (spiritForJohn suspended ∧ ¬ assertsLaterWater suspended) ∧ ¬ (∀ c, spiritForJohn c → assertsLaterWater c) := by
  have spiritual := jerome suspended gospel.2
  have held : ¬ assertsLaterWater suspended := fun report => witness.2 ((extra suspended).mpr report)
  exact ⟨⟨jerome accepted gospel.1, (extra accepted).mp witness.1⟩, ⟨spiritual, held⟩, fun transfer => held (transfer suspended spiritual)⟩

/-- ST III.38.6 ad 5 The designation of Christ as coming is the temporal mark of preparation. The same Christ is signified, but the new-law rite signifies grace as present. -/
theorem johns_direction_to_the_one_to_come_distinguishes_his_rite_from_a_sign_of_grace_already_present {Rite : Type}
    (johns christian : Rite)
    (toCome presentGrace prepares confers : Rite → Prop)
    (acts : toCome johns)
    (prospective : ∀ x, toCome x → prepares x ∧ ¬ presentGrace x)
    (newLaw : presentGrace christian)
    (efficacy : ∀ x, confers x → presentGrace x) :
    (prepares johns ∧ ¬ confers johns) ∧ johns ≠ christian ∧ ¬ (∀ x, prepares x → confers x) := by
  have comparison := prospective johns acts
  have absent : ¬ confers johns := fun effect => comparison.2 (efficacy johns effect)
  have different : johns ≠ christian := fun same => comparison.2 (same ▸ newLaw)
  exact ⟨⟨comparison.1, absent⟩, different, Lombard.johns_baptism_signifies_beyond_what_it_confers johns prepares confers comparison.1 absent⟩

end Aquinas.Tertia
