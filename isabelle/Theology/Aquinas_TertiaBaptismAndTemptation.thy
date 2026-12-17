theory Aquinas_TertiaBaptismAndTemptation
  imports Aquinas_TertiaNativity Lombard_Institution_And_Prefiguration_Arguments Lombard_Baptismal_Ministry_And_Confirmation_Arguments
begin

lemma a_preparatory_rite_can_connect_a_public_witness_to_the_coming_rite:
  fixes john christ people :: "'e"
    and testifiesTo preparesFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "testifiesTo john christ"
      "preparesFor people christ"
  shows "(\<exists> endPoint. testifiesTo john endPoint \<and> preparesFor people endPoint)"
  using assms by blast

lemma a_divine_commission_does_not_make_every_effect_superhuman:
  fixes rite :: "'e"
    and commissionedByGod exceedsHumanPower :: "'e \<Rightarrow> bool"
  assumes "commissionedByGod rite"
      "\<not> exceedsHumanPower rite"
  shows "\<not> ((\<forall> x. commissionedByGod x \<longrightarrow> exceedsHumanPower x))"
  using assms by blast

lemma preparation_for_grace_does_not_itself_identify_a_rite_as_conferring_grace:
  fixes johnsRite :: "'e"
    and disposesToGrace confersGrace :: "'e \<Rightarrow> bool"
  assumes "disposesToGrace johnsRite"
      "\<not> confersGrace johnsRite"
  shows "\<not> ((\<forall> x. disposesToGrace x \<longrightarrow> confersGrace x))"
  using assms by blast

lemma a_rite_for_other_recipients_can_prepare_them_for_christ:
  fixes john christ disciple :: "'e"
    and baptizes prepares :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "disciple \<noteq> christ"
      "baptizes john disciple"
      "(\<forall> x. baptizes john x \<longrightarrow> prepares x christ)"
  shows "(\<exists> x. x \<noteq> christ \<and> prepares x christ)"
  using assms by blast

lemma a_precursors_remaining_task_can_survive_a_single_event:
  fixes afterBaptism :: "'e"
    and stillDirectsHearers precursorHasPurpose :: "'e \<Rightarrow> bool"
  assumes "stillDirectsHearers afterBaptism"
      "(\<forall> t. stillDirectsHearers t \<longrightarrow> precursorHasPurpose t)"
  shows "precursorHasPurpose afterBaptism"
  using assms by blast

lemma receiving_water_without_christian_baptism_leaves_the_whole_rite_due:
  fixes recipient :: "'e"
    and johnsWater receivedChristianBaptism requiresChristianBaptism :: "'e \<Rightarrow> bool"
  assumes "johnsWater recipient"
      "(\<forall> x. johnsWater x \<longrightarrow> \<not> receivedChristianBaptism x)"
      "(\<forall> x. \<not> receivedChristianBaptism x \<longrightarrow> requiresChristianBaptism x)"
  shows "requiresChristianBaptism recipient"
  using assms by blast

lemma an_exemplary_action_can_be_undertaken_without_the_defect_it_cures_in_others:
  fixes christ :: "'e"
    and receivesBaptism needsCleansing setsExample :: "'e \<Rightarrow> bool"
  assumes "receivesBaptism christ"
      "\<not> needsCleansing christ"
      "(\<forall> x. receivesBaptism x \<longrightarrow> setsExample x)"
  shows "setsExample christ \<and> \<not> needsCleansing christ"
  using assms by blast

lemma the_rite_christ_receives_can_differ_from_the_one_he_institutes:
  fixes christ :: "'e"
    and johnsRite christianRite :: "'f"
    and receives institutes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "receives christ johnsRite"
      "institutes christ christianRite"
      "johnsRite \<noteq> christianRite"
  shows "(\<exists> x y. receives christ x \<and> institutes christ y \<and> x \<noteq> y)"
  using assms by blast

lemma parallel_ages_make_a_biblical_comparison_available:
  fixes ageOfChrist ageOfJoseph ageOfDavid :: "nat"
  assumes "ageOfChrist = 30"
      "ageOfJoseph = 30"
      "ageOfDavid = 30"
  shows "ageOfChrist = ageOfJoseph \<and> ageOfChrist = ageOfDavid"
  using assms by metis

lemma the_jordan_connects_two_crossings_ordered_to_promised_ends:
  fixes jordan :: "'e"
    and promisedLand heaven :: "'f"
    and typifiesPassageTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "typifiesPassageTo jordan promisedLand"
      "typifiesPassageTo jordan heaven"
      "promisedLand \<noteq> heaven"
  shows "(\<exists> x y. typifiesPassageTo jordan x \<and> typifiesPassageTo jordan y \<and> x \<noteq> y)"
  using assms by blast

lemma the_opening_of_heaven_can_signify_access_for_those_baptized:
  fixes sign :: "'e"
    and openHeaven signifiesHeavenlyPower signifiesAccess :: "'e \<Rightarrow> bool"
  assumes "openHeaven sign"
      "(\<forall> x. openHeaven x \<longrightarrow> signifiesHeavenlyPower x)"
      "(\<forall> x. openHeaven x \<longrightarrow> signifiesAccess x)"
  shows "signifiesHeavenlyPower sign \<and> signifiesAccess sign"
  using assms by blast

lemma a_manifestation_on_the_exemplar_can_announce_a_gift_to_others:
  fixes christ baptized :: "'e"
    and spiritShownOn giftSignifiedFor :: "'e \<Rightarrow> bool"
  assumes "spiritShownOn christ"
      "(\<forall> x. spiritShownOn x \<longrightarrow> giftSignifiedFor baptized)"
  shows "giftSignifiedFor baptized"
  using assms by blast

lemma a_real_visible_sign_need_not_be_assumed_into_a_divine_person:
  fixes dove :: "'e"
    and realBody assumedPersonally :: "'e \<Rightarrow> bool"
  assumes "realBody dove"
      "\<not> assumedPersonally dove"
  shows "\<not> ((\<forall> x. realBody x \<longrightarrow> assumedPersonally x))"
  using assms by blast

lemma an_exemplar_of_adoption_can_manifest_the_prior_natural_sonship:
  fixes son :: "'e"
    and naturalSon declaredByFather exemplarOfAdoption :: "'e \<Rightarrow> bool"
  assumes "naturalSon son"
      "declaredByFather son"
      "(\<forall> x. naturalSon x \<longrightarrow> declaredByFather x \<longrightarrow> exemplarOfAdoption x)"
  shows "exemplarOfAdoption son"
  using assms by blast

lemma public_proclamation_requires_access_to_the_people_addressed:
  fixes teacher :: "'e"
    and commissionedToPreach availableToHearers whollySolitary :: "'e \<Rightarrow> bool"
  assumes "commissionedToPreach teacher"
      "(\<forall> x. commissionedToPreach x \<longrightarrow> availableToHearers x)"
      "(\<forall> x. whollySolitary x \<longrightarrow> \<not> availableToHearers x)"
  shows "\<not> whollySolitary teacher"
  using assms by blast

lemma sharing_ordinary_habits_can_serve_a_mission_of_teaching_among_others:
  fixes teacher :: "'e"
    and livesAmongPeople sharesOrdinaryMeals reachesHearers :: "'e \<Rightarrow> bool"
  assumes "livesAmongPeople teacher"
      "sharesOrdinaryMeals teacher"
      "(\<forall> x. livesAmongPeople x \<longrightarrow> sharesOrdinaryMeals x \<longrightarrow> reachesHearers x)"
  shows "reachesHearers teacher"
  using assms by blast

lemma voluntary_poverty_removes_a_particular_care_from_a_public_ministry:
  fixes preacher :: "'e"
    and encumberedByPossessions freeForMinistry chosenPoverty :: "'e \<Rightarrow> bool"
  assumes "chosenPoverty preacher"
      "(\<forall> x. chosenPoverty x \<longrightarrow> \<not> encumberedByPossessions x)"
      "(\<forall> x. \<not> encumberedByPossessions x \<longrightarrow> freeForMinistry x)"
  shows "freeForMinistry preacher"
  using assms by blast

lemma fulfilling_the_law_can_serve_the_release_of_those_under_it:
  fixes christ :: "'e"
    and observesLaw actsForThoseUnderLaw exemplifiesObedience :: "'e \<Rightarrow> bool"
  assumes "observesLaw christ"
      "actsForThoseUnderLaw christ"
      "(\<forall> x. observesLaw x \<longrightarrow> exemplifiesObedience x)"
  shows "exemplifiesObedience christ \<and> actsForThoseUnderLaw christ"
  using assms by blast

lemma undergoing_temptation_can_ground_help_for_the_tempted_without_consenting_to_sin:
  fixes christ :: "'e"
    and undergoneTemptation helpsTempted consentsToSin :: "'e \<Rightarrow> bool"
  assumes "undergoneTemptation christ"
      "(\<forall> x. undergoneTemptation x \<longrightarrow> helpsTempted x)"
      "\<not> consentsToSin christ"
  shows "helpsTempted christ \<and> \<not> consentsToSin christ"
  using assms by blast

lemma a_wilderness_encounter_can_reverse_the_former_defeat_in_the_reading:
  fixes wilderness :: "'e"
    and sceneOfExile sceneOfVictory :: "'e \<Rightarrow> bool"
  assumes "sceneOfExile wilderness"
      "sceneOfVictory wilderness"
  shows "(\<exists> x. sceneOfExile x \<and> sceneOfVictory x)"
  using assms by blast

lemma a_fast_can_prepare_for_combat_while_its_limit_attests_real_humanity:
  fixes fast :: "'e"
    and disciplinesDesire boundedLikeProphets fittedToCombat avoidsAppearanceOfPhantom :: "'e \<Rightarrow> bool"
  assumes "disciplinesDesire fast"
      "boundedLikeProphets fast"
      "(\<forall> x. disciplinesDesire x \<longrightarrow> fittedToCombat x)"
      "(\<forall> x. boundedLikeProphets x \<longrightarrow> avoidsAppearanceOfPhantom x)"
  shows "fittedToCombat fast \<and> avoidsAppearanceOfPhantom fast"
  using assms by blast

lemma a_series_of_suggestions_can_be_ordered_by_advancing_severity:
  fixes food display dominion :: "'e"
    and leadsOnTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "leadsOnTo food display"
      "leadsOnTo display dominion"
  shows "(\<exists> middle. leadsOnTo food middle \<and> leadsOnTo middle dominion)"
  using assms by blast

lemma aquinas_accepts_the_ephesian_washing_but_requires_the_whole_rite_also_for_lombards_instructed_group:
  fixes uninstructed believer :: "'person"
    and johns knowsTrinity reliesOnJohn masterWashed hands receivesSpirit :: "'person \<Rightarrow> bool"
    and givesGrace imprintsCharacter receivedByJohn mustReceiveWhole :: "'person \<Rightarrow> bool"
  assumes first: "johns uninstructed \<and> \<not> knowsTrinity uninstructed \<and> reliesOnJohn uninstructed"
    and second: "johns believer \<and> knowsTrinity believer \<and> \<not> reliesOnJohn believer"
    and firstTreatment: "\<forall>p. johns p \<longrightarrow> \<not> knowsTrinity p \<longrightarrow> reliesOnJohn p \<longrightarrow> masterWashed p"
    and secondTreatment: "\<forall>p. johns p \<longrightarrow> knowsTrinity p \<longrightarrow> \<not> reliesOnJohn p \<longrightarrow> hands p \<and> \<not> masterWashed p"
    and apostolicGift: "\<forall>p. hands p \<longrightarrow> receivesSpirit p"
    and waterOnly: "\<forall>p. johns p \<longrightarrow> \<not> givesGrace p \<and> \<not> imprintsCharacter p"
    and christianRite: "\<forall>p. receivedByJohn p \<longrightarrow> imprintsCharacter p"
    and whole: "\<forall>p. \<not> receivedByJohn p \<longrightarrow> mustReceiveWhole p"
  shows "(masterWashed uninstructed \<and> mustReceiveWhole uninstructed) \<and> ((hands believer \<and> receivesSpirit believer \<and> \<not> masterWashed believer) \<and> (\<not> givesGrace believer \<and> \<not> imprintsCharacter believer \<and> mustReceiveWhole believer)) \<and> \<not> (\<forall>p. hands p \<longrightarrow> \<not> masterWashed p \<longrightarrow> \<not> mustReceiveWhole p)"
proof -
 note report = lombard_assigns_baptism_to_the_uninstructed_disciples_and_hands_without_a_new_washing_to_the_believing_disciples_of_john[where uninstructed=uninstructed and believer=believer and johns=johns and knowsTrinity=knowsTrinity and reliesOnJohn=reliesOnJohn and laterWashed=masterWashed and hands=hands and receivesSpirit=receivesSpirit, OF first second firstTreatment secondTreatment apostolicGift]
 have missing: "\<forall>p. johns p \<longrightarrow> \<not> receivedByJohn p" using waterOnly christianRite by blast
 have due: "\<And>p. johns p \<Longrightarrow> mustReceiveWhole p"
  by (rule receiving_water_without_christian_baptism_leaves_the_whole_rite_due[where johnsWater=johns and receivedChristianBaptism=receivedByJohn and requiresChristianBaptism=mustReceiveWhole, OF _ missing whole])
 show ?thesis using report first second waterOnly due[of believer] due[of uninstructed] by blast
qed

lemma the_objection_from_the_ephesians_requires_treating_their_ignorance_as_a_necessary_condition:
  fixes ephesian instructed :: "'person"
    and johns ignorant newWashing :: "'person \<Rightarrow> bool"
  assumes ephesus: "johns ephesian \<and> ignorant ephesian \<and> newWashing ephesian"
    and other: "johns instructed \<and> \<not> ignorant instructed"
    and proposedCause: "\<forall>p. johns p \<longrightarrow> newWashing p \<longrightarrow> ignorant p"
  shows "(ignorant ephesian \<and> newWashing ephesian) \<and> \<not> newWashing instructed"
  using assms by blast

lemma knowing_the_trinity_excludes_ignorance_as_the_whole_reason_for_a_further_rite:
  fixes ephesian instructed :: "'person"
    and johns ignorant receivedChrist mustReceive :: "'person \<Rightarrow> bool"
  assumes ephesus: "johns ephesian \<and> ignorant ephesian"
    and knowledge: "johns instructed \<and> \<not> ignorant instructed"
    and defect: "\<forall>p. johns p \<longrightarrow> \<not> receivedChrist p"
    and whole: "\<forall>p. \<not> receivedChrist p \<longrightarrow> mustReceive p"
  shows "(ignorant ephesian \<and> mustReceive ephesian) \<and> (\<not> ignorant instructed \<and> mustReceive instructed) \<and> \<not> (\<forall>p. johns p \<longrightarrow> mustReceive p \<longrightarrow> ignorant p)"
proof -
 have due: "\<And>p. johns p \<Longrightarrow> mustReceive p"
  by (rule receiving_water_without_christian_baptism_leaves_the_whole_rite_due[where johnsWater=johns and receivedChristianBaptism=receivedChrist and requiresChristianBaptism=mustReceive, OF _ defect whole])
 show ?thesis using due[of ephesian] due[of instructed] ephesus knowledge by blast
qed

lemma transferring_the_samaritan_exemption_to_johns_recipients_requires_a_rule_about_ministerial_rank:
  fixes samaritan recipient john philip :: "'person"
    and washedBy atLeast :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and hands needsWashing :: "'person \<Rightarrow> bool"
  assumes samaria: "washedBy samaritan philip \<and> hands samaritan \<and> \<not> needsWashing samaritan"
    and jordan: "washedBy recipient john"
    and rank: "atLeast john philip"
    and transfer: "\<forall>p q m n. washedBy p m \<longrightarrow> washedBy q n \<longrightarrow> atLeast n m \<longrightarrow> \<not> needsWashing p \<longrightarrow> \<not> needsWashing q"
  shows "hands samaritan \<and> \<not> needsWashing recipient"
  using assms by blast

lemma the_apostles_prior_discipleship_and_jesuss_own_hands_support_an_exemption_only_with_two_further_premises:
  fixes apostle :: "'person"
    and johnsDisciple johnsRite washedByJesus receivedChrist owesChrist :: "'person \<Rightarrow> bool"
  assumes discipleship: "johnsDisciple apostle"
    and firstBridge: "\<forall>p. johnsDisciple p \<longrightarrow> johnsRite p"
    and reading: "\<not> washedByJesus apostle"
    and secondBridge: "\<forall>p. receivedChrist p \<longrightarrow> washedByJesus p"
    and observance: "\<forall>p. owesChrist p \<longrightarrow> receivedChrist p"
  shows "johnsRite apostle \<and> \<not> receivedChrist apostle \<and> \<not> (\<forall>p. johnsRite p \<longrightarrow> owesChrist p)"
  using assms by blast

lemma silence_about_john_can_reach_an_exemption_for_his_recipients_only_under_the_objectors_two_bridges:
  fixes john recipient :: "'person"
    and lesser :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and recorded needsRite :: "'person \<Rightarrow> bool"
  assumes silence: "\<not> recorded john"
    and rank: "lesser recipient john"
    and completeness: "needsRite john \<longrightarrow> recorded john"
    and transfer: "\<forall>p q. lesser p q \<longrightarrow> needsRite p \<longrightarrow> needsRite q"
  shows "\<not> needsRite john \<and> \<not> needsRite recipient"
  using assms by blast

lemma the_argument_from_one_faith_requires_identifying_rites_by_the_object_of_faith:
  fixes johns christian :: "'rite"
    and christ :: "'object"
    and objectOfFaith :: "'rite \<Rightarrow> 'object"
    and cleanses needsWhole :: "'rite \<Rightarrow> bool"
  assumes acts: "objectOfFaith johns = christ"
    and church: "objectOfFaith christian = christ"
    and gift: "cleanses christian"
    and sufficiency: "\<forall>x y. objectOfFaith x = objectOfFaith y \<longrightarrow> cleanses y \<longrightarrow> cleanses x"
    and noRepetition: "\<forall>x. cleanses x \<longrightarrow> \<not> needsWhole x"
  shows "objectOfFaith johns = objectOfFaith christian \<and> cleanses johns \<and> \<not> needsWhole johns"
  using assms by metis

lemma augustines_asymmetry_requires_the_lords_baptism_after_john_but_no_baptism_of_john_after_the_lords:
  fixes prior later :: "'person"
    and johnOnly receivedLord owesLord owesJohn :: "'person \<Rightarrow> bool"
  assumes earlier: "johnOnly prior"
    and christian: "receivedLord later"
    and servant: "\<forall>p. johnOnly p \<longrightarrow> \<not> receivedLord p"
    and lord: "\<forall>p. \<not> receivedLord p \<longrightarrow> owesLord p"
    and endOfPreparation: "\<forall>p. receivedLord p \<longrightarrow> \<not> owesJohn p"
  shows "owesLord prior \<and> \<not> owesJohn later \<and> \<not> (\<forall>p. johnOnly p \<longrightarrow> \<not> owesLord p)"
proof -
 have due: "owesLord prior" by (rule receiving_water_without_christian_baptism_leaves_the_whole_rite_due[where johnsWater=johnOnly and receivedChristianBaptism=receivedLord, OF earlier servant lord])
 show ?thesis using due earlier christian endOfPreparation by blast
qed

lemma peter_and_a_hypothetical_judas_can_give_the_same_baptism_while_philips_recipients_receive_hands:
  fixes peters philips :: "'act"
    and christ :: "'agent"
    and principal minister :: "'act \<Rightarrow> 'agent"
    and quality :: "'act \<Rightarrow> 'quality"
    and sourceQuality :: "'agent \<Rightarrow> 'quality"
    and receivedHands needsWashing :: "'act \<Rightarrow> bool"
    and judasAct :: "'act \<Rightarrow> bool"
  assumes peter: "principal peters = christ"
    and philip: "principal philips = christ"
    and different: "minister peters \<noteq> minister philips"
    and source: "\<forall>x. quality x = sourceQuality (principal x)"
    and samaria: "receivedHands philips"
    and valid: "\<forall>x. principal x = christ \<longrightarrow> \<not> needsWashing x"
    and conditional: "\<forall>x. judasAct x \<longrightarrow> principal x = christ"
  shows "(quality peters = quality philips \<and> receivedHands philips \<and> \<not> needsWashing philips) \<and> (\<forall>x. judasAct x \<longrightarrow> quality x = quality peters \<and> \<not> needsWashing x)"
proof -
 note equal = one_principal_gives_equal_sacramental_quality_through_unequal_ministers[where firstAct=peters and secondAct=philips and christ=christ and principal=principal and minister=minister and sacramental=quality and sourceQuality=sourceQuality, OF peter philip different source]
 have hypothetical: "\<And>x. judasAct x \<Longrightarrow> quality x = quality peters \<and> \<not> needsWashing x"
  using conditional source peter valid by metis
 show ?thesis using equal samaria valid philip hypothetical by blast
qed

lemma the_disciples_ministering_baptism_can_be_previously_baptized_even_when_jesus_does_not_wash_the_later_multitude:
  fixes servant laterRecipient :: "'person"
    and ministerTo receivedLordFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and receivedLord washedByJesus washedBefore :: "'person \<Rightarrow> bool"
  assumes narrative: "ministerTo servant laterRecipient \<and> \<not> washedByJesus laterRecipient"
    and act: "\<forall>p q. ministerTo p q \<longrightarrow> receivedLordFrom q p"
    and ownership: "\<forall>q p. receivedLordFrom q p \<longrightarrow> receivedLord q"
    and priority: "\<forall>p q. ministerTo p q \<longrightarrow> washedBefore p"
  shows "(washedBefore servant \<and> receivedLord laterRecipient) \<and> \<not> (\<forall>p. receivedLord p \<longrightarrow> washedByJesus p)"
  using assms by blast

lemma the_historical_claim_about_johns_water_baptism_and_jeromes_claim_about_the_spirit_have_distinct_warrants:
  fixes accepted suspended :: "'case"
    and waterByJohn spiritForJohn acceptsReport assertsLaterWater :: "'case \<Rightarrow> bool"
  assumes gospel: "waterByJohn accepted \<and> waterByJohn suspended"
    and jerome: "\<forall>c. waterByJohn c \<longrightarrow> spiritForJohn c"
    and witness: "acceptsReport accepted \<and> \<not> acceptsReport suspended"
    and extra: "\<forall>c. acceptsReport c \<longleftrightarrow> assertsLaterWater c"
  shows "(spiritForJohn accepted \<and> assertsLaterWater accepted) \<and> (spiritForJohn suspended \<and> \<not> assertsLaterWater suspended) \<and> \<not> (\<forall>c. spiritForJohn c \<longrightarrow> assertsLaterWater c)"
  using assms by blast

lemma johns_direction_to_the_one_to_come_distinguishes_his_rite_from_a_sign_of_grace_already_present:
  fixes johns christian :: "'rite"
    and toCome presentGrace prepares confers :: "'rite \<Rightarrow> bool"
  assumes acts: "toCome johns"
    and prospective: "\<forall>x. toCome x \<longrightarrow> prepares x \<and> \<not> presentGrace x"
    and newLaw: "presentGrace christian"
    and efficacy: "\<forall>x. confers x \<longrightarrow> presentGrace x"
  shows "(prepares johns \<and> \<not> confers johns) \<and> johns \<noteq> christian \<and> \<not> (\<forall>x. prepares x \<longrightarrow> confers x)"
proof -
 have preparation: "prepares johns" and absence: "\<not> presentGrace johns" using prospective acts by blast+
 have limit: "\<not> confers johns" using absence efficacy by blast
 note no_transfer = johns_baptism_signifies_beyond_what_it_confers[where johns=johns and preparesForRemission=prepares and confersRemission=confers, OF preparation limit]
 show ?thesis using preparation absence limit newLaw no_transfer by blast
qed

end
