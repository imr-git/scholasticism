theory Lombard_Fraction_Sacrifice_And_Minister_Arguments
  imports Lombard_Real_Presence_And_Conversion_Arguments
begin

lemma the_remaining_accidents_have_no_substantial_subject_among_the_substances_at_the_altar:
  fixes body :: "'substance"
    and there bears :: "'substance \<Rightarrow> bool"
  assumes available: "\<forall>x. bears x \<longrightarrow> there x"
    and onlySubstance: "\<forall>x. there x \<longrightarrow> x = body"
    and unaffected: "\<not> bears body"
  shows "\<not> (\<exists>x. bears x)"
  using assms by metis

lemma a_true_breaking_of_the_species_leaves_the_incorruptible_body_undivided:
  fixes species body :: "'object"
    and broken incorruptible :: "'object \<Rightarrow> bool"
  assumes fracture: "broken species"
    and risen: "incorruptible body"
    and integrity: "\<forall>x. incorruptible x \<longrightarrow> \<not> broken x"
  shows "broken species \<and> \<not> broken body \<and> species \<noteq> body"
  using assms by metis

lemma repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations:
  fixes first second :: "'memorial"
    and cross :: "'event"
    and represents :: "'memorial \<Rightarrow> 'event"
  assumes different: "first \<noteq> second"
    and one: "represents first = cross"
    and two: "represents second = cross"
  shows "\<not> (\<forall>x y. represents x = represents y \<longrightarrow> x = y)"
  using assms by metis

lemma regular_need_for_spiritual_medicine_does_not_make_every_actual_reception_beneficial:
  fixes indisposed :: "'person"
    and needsMedicine obstinate benefits :: "'person \<Rightarrow> bool"
  assumes need: "needsMedicine indisposed"
    and attachment: "obstinate indisposed"
    and obstacle: "\<forall>p. obstinate p \<longrightarrow> \<not> benefits p"
  shows "\<not> (\<forall>p. needsMedicine p \<longrightarrow> benefits p)"
  using assms by metis

lemma within_the_church_unequal_ministers_do_not_vary_the_sanctity_of_their_eucharistic_offering:
  fixes goodAct badAct :: "'act"
    and christ :: "'agent"
    and principal priest :: "'act \<Rightarrow> 'agent"
    and sanctity :: "'act \<Rightarrow> 'quality"
    and source :: "'agent \<Rightarrow> 'quality"
    and inCommunion :: "'act \<Rightarrow> bool"
  assumes firstMember: "inCommunion goodAct"
    and secondMember: "inCommunion badAct"
    and withinChurch: "\<forall>x. inCommunion x \<longrightarrow> principal x = christ"
    and unequal: "priest goodAct \<noteq> priest badAct"
    and divineSource: "\<forall>a. sanctity a = source (principal a)"
  shows "sanctity goodAct = sanctity badAct \<and> priest goodAct \<noteq> priest badAct"
proof -
  have first: "principal goodAct = christ" using withinChurch firstMember by blast
  have second: "principal badAct = christ" using withinChurch secondMember by blast
  show ?thesis by (rule one_principal_gives_equal_sacramental_quality_through_unequal_ministers[where firstAct=goodAct and secondAct=badAct and christ=christ and principal=principal and minister=priest and sacramental=sanctity and sourceQuality=source, OF first second unequal divineSource])
qed

lemma the_intention_to_perform_the_churchs_act_can_be_present_despite_a_defective_understanding:
  fixes minister :: "'priest"
    and intendsAct understands sufficientIntention :: "'priest \<Rightarrow> bool"
  assumes purpose: "intendsAct minister"
    and error: "\<not> understands minister"
    and reportedRule: "\<forall>p. intendsAct p \<longrightarrow> sufficientIntention p"
  shows "sufficientIntention minister \<and> \<not> (\<forall>p. sufficientIntention p \<longrightarrow> understands p)"
  using assms by metis

lemma sharing_the_words_of_a_text_does_not_guarantee_sharing_their_intended_meaning:
  fixes faithful perverse :: "'reading"
    and words :: "'reading \<Rightarrow> 'wording"
    and correct :: "'reading \<Rightarrow> bool"
  assumes sameWords: "words faithful = words perverse"
    and trueReading: "correct faithful"
    and distortion: "\<not> correct perverse"
  shows "\<not> (\<forall>x y. words x = words y \<longrightarrow> correct x \<longrightarrow> correct y)"
  using assms by metis

lemma the_restrictive_account_of_eucharistic_consecration_depends_on_angelic_attendance:
  fixes attempt :: "'celebration"
    and angelicAttendance trueCelebration :: "'celebration \<Rightarrow> bool"
  assumes attendance: "\<forall>c. trueCelebration c \<longrightarrow> angelicAttendance c"
    and absent: "\<not> angelicAttendance attempt"
  shows "\<not> trueCelebration attempt"
  using assms by metis

lemma the_objection_that_the_body_must_be_broken_requires_every_true_breaking_to_have_a_substantial_patient:
  fixes species body :: "'entity"
    and substantial broken :: "'entity \<Rightarrow> bool"
  assumes soleSubstance: "\<forall>x. substantial x \<longrightarrow> x = body"
    and incorruptible: "\<not> broken body"
    and visible: "broken species"
  shows "\<not> substantial species \<and> \<not> (\<forall>x. broken x \<longrightarrow> substantial x)"
  using assms by metis

lemma the_apparent_fraction_account_distinguishes_what_appears_from_the_judgment_that_would_be_false:
  fixes traveler fraction :: "'appearance"
    and presentsMoreThanActual affirmAsActual fallaciousJudgment :: "'appearance \<Rightarrow> bool"
  assumes exampleCase: "presentsMoreThanActual traveler"
    and noAssent: "\<not> affirmAsActual traveler"
    and criterion: "\<forall>x. fallaciousJudgment x \<longrightarrow> affirmAsActual x"
    and dispute: "presentsMoreThanActual fraction"
  shows "\<not> fallaciousJudgment traveler \<and> \<not> (\<forall>x. presentsMoreThanActual x \<longrightarrow> fallaciousJudgment x) \<and> presentsMoreThanActual fraction"
  using assms by metis

lemma the_two_real_fraction_accounts_disagree_over_assigning_the_division_to_the_essential_body:
  fixes subjectless essential sacramental :: "'account"
    and realFraction bodyBroken speciesBroken :: "'account \<Rightarrow> bool"
  assumes first: "realFraction subjectless \<and> \<not> bodyBroken subjectless"
    and second: "realFraction essential \<and> bodyBroken essential"
    and determination: "realFraction sacramental \<and> speciesBroken sacramental \<and> \<not> bodyBroken sacramental"
  shows "subjectless \<noteq> essential \<and> essential \<noteq> sacramental \<and> (realFraction sacramental \<and> speciesBroken sacramental)"
  using assms by metis

lemma berengars_description_of_handling_and_of_breaking_does_not_require_identical_subjects_of_all_the_predicates:
  fixes body species :: "'subject"
    and trulyHandled trulyBroken :: "'subject \<Rightarrow> bool"
  assumes handling: "trulyHandled body"
    and incorruptibility: "\<not> trulyBroken body"
    and fraction: "trulyBroken species"
  shows "(\<exists>x. trulyHandled x \<and> \<not> trulyBroken x) \<and> (\<exists>x. trulyBroken x) \<and> body \<noteq> species"
  using assms by metis

lemma receiving_life_from_the_risen_christ_does_not_require_putting_him_to_death_again:
  fixes reception :: "'occasion"
    and eaten deathOfChrist givesLife :: "'occasion \<Rightarrow> bool"
  assumes gift: "eaten reception"
    and resurrection: "\<not> deathOfChrist reception"
    and life: "\<forall>occasion. eaten occasion \<longrightarrow> givesLife occasion"
  shows "givesLife reception \<and> \<not> (\<forall>occasion. eaten occasion \<longrightarrow> deathOfChrist occasion)"
  using assms by metis

lemma distinct_portions_can_have_distinct_figural_significations_while_each_has_the_whole_christ_as_its_referent:
  fixes dipped received remaining :: "'portion"
    and meaning :: "'portion \<Rightarrow> 'signification"
    and risen pilgrim buried :: "'signification"
    and referent :: "'portion \<Rightarrow> 'body"
    and christ :: "'body"
  assumes first: "meaning dipped = risen"
    and second: "meaning received = pilgrim"
    and third: "meaning remaining = buried"
    and different: "risen \<noteq> pilgrim"
    and whole: "\<forall>p. referent p = christ"
  shows "(meaning dipped \<noteq> meaning received \<and> referent dipped = referent received) \<and> (meaning remaining = buried \<and> referent remaining = christ)"
  using assms by metis

lemma distinct_altars_can_offer_one_victim_because_the_victim_is_identified_by_the_body_offered:
  fixes first second :: "'place"
    and bodyAt :: "'place \<Rightarrow> 'body"
    and oneBody :: "'body"
    and victimOf :: "'body \<Rightarrow> 'victim"
  assumes sites: "first \<noteq> second"
    and firstAltar: "bodyAt first = oneBody"
    and secondAltar: "bodyAt second = oneBody"
  shows "\<exists>a b. a \<noteq> b \<and> victimOf (bodyAt a) = victimOf (bodyAt b)"
proof -
  obtain a b where distinct: "a \<noteq> b" and body: "bodyAt a = bodyAt b" using the_number_of_consecrations_at_distinct_places_does_not_count_distinct_bodies[where first=first and second=second and bodyAt=bodyAt and oneBody=oneBody, OF sites firstAltar secondAltar] by blast
  with body show ?thesis by metis
qed

lemma the_counsel_to_communicate_on_sundays_is_qualified_by_the_condition_of_the_recipient:
  fixes penitent attached :: "'person"
    and dailyWeakness intendsSin graverFault penance readyForReception :: "'person \<Rightarrow> bool"
  assumes ordinary: "dailyWeakness penitent"
    and amendment: "\<not> intendsSin penitent"
    and clear: "\<not> graverFault penitent"
    and conversion: "penance penitent"
    and readiness: "\<forall>p. dailyWeakness p \<longrightarrow> \<not> intendsSin p \<longrightarrow> \<not> graverFault p \<longrightarrow> penance p \<longrightarrow> readyForReception p"
    and persistence: "intendsSin attached"
    and obstacle: "\<forall>p. intendsSin p \<longrightarrow> \<not> readyForReception p"
  shows "readyForReception penitent \<and> \<not> readyForReception attached \<and> penitent \<noteq> attached"
  using assms by metis

lemma continuing_need_for_the_remedy_can_explain_repeated_reception_without_supposing_the_historical_offering_deficient:
  fixes first later :: "'occasion"
    and needsRemedy callsForReception :: "'occasion \<Rightarrow> bool"
    and offeringDeficient :: "bool"
  assumes distinct: "first \<noteq> later"
    and earlier: "needsRemedy first"
    and current: "needsRemedy later"
    and medicine: "\<forall>occasion. needsRemedy occasion \<longrightarrow> callsForReception occasion"
    and sufficient: "\<not> offeringDeficient"
  shows "(\<exists>a b. a \<noteq> b \<and> callsForReception a \<and> callsForReception b) \<and> \<not> offeringDeficient"
  using assms by metis

lemma the_visible_sign_can_be_known_under_a_sensible_description_without_the_body_being_seen_under_that_description:
  fixes sign body :: "'object"
    and seen understood :: "'object \<Rightarrow> bool"
  assumes visible: "seen sign"
    and faith: "understood body"
    and hidden: "\<not> seen body"
  shows "sign \<noteq> body \<and> \<not> (\<forall>x. understood x \<longrightarrow> seen x)"
  using assms by metis

lemma the_plural_offering_restricts_a_severed_minister_only_on_the_premise_of_acting_in_the_person_of_the_church:
  fixes attempt other :: "'act"
    and canOffer speaksForChurch outside validOther :: "'act \<Rightarrow> bool"
  assumes severed: "outside attempt"
    and agency: "\<forall>a. canOffer a \<longrightarrow> speaksForChurch a"
    and exclusion: "\<forall>a. outside a \<longrightarrow> \<not> speaksForChurch a"
    and outsideOther: "outside other"
    and otherSacrament: "validOther other"
  shows "\<not> canOffer attempt \<and> \<not> (\<forall>a. outside a \<longrightarrow> \<not> validOther a)"
  using assms by metis

lemma the_strong_reading_of_malachis_curse_excludes_the_efficacy_of_the_blessing_under_dispute:
  fixes attempt :: "'blessing"
    and underThreat proclaimed effective :: "'blessing \<Rightarrow> bool"
  assumes speech: "proclaimed attempt"
    and included: "underThreat attempt"
    and priority: "\<forall>b. underThreat b \<longrightarrow> \<not> effective b"
  shows "\<not> effective attempt \<and> \<not> (\<forall>b. proclaimed b \<longrightarrow> effective b)"
  using assms by metis

lemma a_gloss_restricting_malachis_threat_to_flattery_requires_a_further_premise_to_reach_other_blessings:
  fixes target other :: "'blessing"
    and flatters threatened :: "'blessing \<Rightarrow> bool"
  assumes indulgent: "flatters target"
    and restricted: "\<forall>b. threatened b \<longleftrightarrow> flatters b"
    and differentCase: "\<not> flatters other"
  shows "threatened target \<and> \<not> threatened other \<and> \<not> (\<forall>b. threatened b)"
  using assms by metis

lemma the_reported_account_of_intention_leaves_priestly_order_and_form_as_independent_requirements:
  fixes orderedAct layAttempt :: "'act"
    and correctForm hasOrders intendsAct understands actual :: "'act \<Rightarrow> bool"
  assumes requirements: "\<forall>a. actual a \<longrightarrow> correctForm a \<and> hasOrders a \<and> intendsAct a"
    and caseOne: "actual orderedAct"
    and mistake: "\<not> understands orderedAct"
    and purpose: "intendsAct layAttempt"
    and unordained: "\<not> hasOrders layAttempt"
  shows "(correctForm orderedAct \<and> hasOrders orderedAct \<and> intendsAct orderedAct \<and> \<not> understands orderedAct) \<and> \<not> actual layAttempt \<and> \<not> (\<forall>a. intendsAct a \<longrightarrow> actual a)"
  using assms by metis

lemma unequal_ministerial_merit_cannot_measure_the_sanctity_of_each_rite_whose_principal_is_the_same_spirit:
  fixes a b :: "'act"
    and spirit :: "'agent"
    and source minister :: "'act \<Rightarrow> 'agent"
    and merit :: "'agent \<Rightarrow> 'merit"
    and sanctity :: "'act \<Rightarrow> 'quality"
    and sacredPower :: "'agent \<Rightarrow> 'quality"
  assumes divineFirst: "source a = spirit"
    and divineSecond: "source b = spirit"
    and samePower: "\<forall>x. sanctity x = sacredPower (source x)"
    and differentMerit: "merit (minister a) \<noteq> merit (minister b)"
  shows "sanctity a = sanctity b \<and> \<not> (\<forall>x y. sanctity x = sanctity y \<longrightarrow> merit (minister x) = merit (minister y))"
proof -
  have distinct: "minister a \<noteq> minister b" using differentMerit by auto
  have shared: "sanctity a = sanctity b \<and> minister a \<noteq> minister b"
    by (rule one_principal_gives_equal_sacramental_quality_through_unequal_ministers[OF divineFirst divineSecond distinct samePower])
  show ?thesis using shared differentMerit by blast
qed

lemma a_name_with_a_sound_marital_sense_can_still_be_unsuitable_in_worship_because_it_can_recall_an_idol:
  fixes issi baali :: "'name"
    and canMeanHusband canRecallIdol permissibleInWorship :: "'name \<Rightarrow> bool"
  assumes sound: "canMeanHusband issi \<and> canMeanHusband baali"
    and contrast: "\<not> canRecallIdol issi \<and> canRecallIdol baali"
    and permission: "\<forall>n. canMeanHusband n \<longrightarrow> \<not> canRecallIdol n \<longrightarrow> permissibleInWorship n"
    and avoidance: "\<forall>n. canRecallIdol n \<longrightarrow> \<not> permissibleInWorship n"
  shows "(permissibleInWorship issi \<and> \<not> permissibleInWorship baali) \<and> \<not> (\<forall>n. canMeanHusband n \<longrightarrow> permissibleInWorship n)"
  using assms by blast

lemma hilarys_warning_about_interpreters_and_the_hosea_gloss_about_utterance_concern_different_directions_of_error:
  fixes faithful perverse :: "'reading"
    and words :: "'reading \<Rightarrow> 'name"
    and correct :: "'reading \<Rightarrow> bool"
    and issi baali :: "'name"
    and canMeanHusband canRecallIdol permissible :: "'name \<Rightarrow> bool"
  assumes sameWords: "words faithful = words perverse"
    and faithfulSense: "correct faithful"
    and perverseSense: "\<not> correct perverse"
    and marital: "canMeanHusband issi \<and> canMeanHusband baali"
    and contrast: "\<not> canRecallIdol issi \<and> canRecallIdol baali"
    and permission: "\<forall>n. canMeanHusband n \<longrightarrow> \<not> canRecallIdol n \<longrightarrow> permissible n"
    and avoidance: "\<forall>n. canRecallIdol n \<longrightarrow> \<not> permissible n"
  shows "\<not> (\<forall>x y. words x = words y \<longrightarrow> correct x \<longrightarrow> correct y) \<and> \<not> (\<forall>n. canMeanHusband n \<longrightarrow> permissible n)"
proof -
 note receptions = sharing_the_words_of_a_text_does_not_guarantee_sharing_their_intended_meaning[where faithful=faithful and perverse=perverse and words=words and correct=correct, OF sameWords faithfulSense perverseSense]
 note speech = a_name_with_a_sound_marital_sense_can_still_be_unsuitable_in_worship_because_it_can_recall_an_idol[where issi=issi and baali=baali and canMeanHusband=canMeanHusband and canRecallIdol=canRecallIdol and permissibleInWorship=permissible, OF marital contrast permission avoidance]
 show ?thesis using receptions speech by blast
qed

lemma an_utterance_that_admits_a_wrong_sense_can_be_corrected_without_abandoning_the_speakers_sound_intention:
  fixes amends persists :: "'speaker"
    and usedAmbiguity soundIntention retracts adheresToError erroneousSense mustAmend :: "'speaker \<Rightarrow> bool"
  assumes cases: "usedAmbiguity amends \<and> usedAmbiguity persists"
    and correction: "soundIntention amends \<and> retracts amends"
    and adherence: "adheresToError persists"
    and fault: "\<forall>p. adheresToError p \<longrightarrow> erroneousSense p"
    and intent: "\<forall>p. soundIntention p \<longrightarrow> \<not> erroneousSense p"
    and wording: "\<forall>p. usedAmbiguity p \<longrightarrow> mustAmend p"
  shows "(mustAmend amends \<and> retracts amends \<and> \<not> erroneousSense amends) \<and> (mustAmend persists \<and> erroneousSense persists) \<and> \<not> (\<forall>p. usedAmbiguity p \<longrightarrow> erroneousSense p)"
  using assms by blast

lemma the_easter_day_can_take_the_name_of_the_day_it_represents_without_repeating_the_death:
  fixes feast original :: "'day"
    and designation :: "'day \<Rightarrow> 'name"
    and represents :: "'day \<Rightarrow> 'day \<Rightarrow> bool"
    and bodilyDeathOn :: "'day \<Rightarrow> bool"
  assumes different: "feast \<noteq> original"
    and memorial: "represents feast original"
    and naming: "\<forall>x y. represents x y \<longrightarrow> designation x = designation y"
    and once: "\<forall>t. bodilyDeathOn t \<longleftrightarrow> t = original"
  shows "(designation feast = designation original \<and> feast \<noteq> original) \<and> (bodilyDeathOn original \<and> \<not> bodilyDeathOn feast) \<and> \<not> (\<forall>x y. designation x = designation y \<longrightarrow> x = y)"
proof -
 note names = a_sign_can_take_its_objects_name_without_becoming_a_second_visible_body[where species=feast and body=original and designation=designation and pointsTo=represents, OF different memorial naming]
 show ?thesis using names once by blast
qed

lemma augustines_spectator_and_believer_can_be_moved_by_one_passion_under_different_responses:
  fixes believer mocker :: "'person"
    and passion :: "'event"
    and respondsTo :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
    and believes mocks :: "'person \<Rightarrow> bool"
  assumes memorial: "respondsTo believer passion"
    and atCross: "respondsTo mocker passion"
    and response: "believes believer \<and> \<not> mocks believer"
    and derision: "mocks mocker"
  shows "(respondsTo believer passion \<and> respondsTo mocker passion \<and> believer \<noteq> mocker) \<and> \<not> (\<forall>p q. respondsTo p passion \<longrightarrow> respondsTo q passion \<longrightarrow> (mocks p \<longleftrightarrow> mocks q))"
  using assms by metis

lemma a_change_of_sheep_in_successive_offerings_and_the_identity_of_christs_offering_have_different_counts:
  fixes today tomorrow :: "'day"
    and animal eucharistic :: "'day \<Rightarrow> 'victim"
    and christ :: "'victim"
  assumes substitution: "animal today \<noteq> animal tomorrow"
    and first: "eucharistic today = christ"
    and second: "eucharistic tomorrow = christ"
  shows "(today \<noteq> tomorrow \<and> animal today \<noteq> animal tomorrow) \<and> (eucharistic today = eucharistic tomorrow \<and> \<not> (\<forall>x y. eucharistic x = eucharistic y \<longrightarrow> x = y))"
proof -
 have days: "today \<noteq> tomorrow" using substitution by auto
 note memorials = repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations[where first=today and second=tomorrow and cross=christ and represents=eucharistic, OF days first second]
 have sameVictim: "eucharistic today = eucharistic tomorrow" using first second by simp
 show ?thesis using days substitution sameVictim memorials by blast
qed

lemma shared_frequency_of_communion_does_not_determine_the_disposition_of_the_two_recipients:
  fixes pure unrepentant :: "'recipient"
    and receptions :: "'recipient \<Rightarrow> nat"
    and contrite intendsToPersist permitted :: "'recipient \<Rightarrow> bool"
  assumes sameCount: "receptions pure = receptions unrepentant"
    and clean: "contrite pure"
    and sincere: "\<not> intendsToPersist pure"
    and persists: "intendsToPersist unrepentant"
    and approach: "\<forall>p. contrite p \<longrightarrow> \<not> intendsToPersist p \<longrightarrow> permitted p"
    and boundary: "\<forall>p. intendsToPersist p \<longrightarrow> \<not> permitted p"
  shows "(permitted pure \<and> \<not> permitted unrepentant) \<and> \<not> (\<forall>x y. receptions x = receptions y \<longrightarrow> (permitted x \<longleftrightarrow> permitted y))"
  using assms by metis

lemma the_two_ends_of_the_eucharistic_memorial_concern_the_present_recipient_and_the_same_once_offered_christ:
  fixes first later :: "'occasion"
    and needsRemedy callsForReception remembersPassion charityStrengthened :: "'occasion \<Rightarrow> bool"
    and offeringDeficient :: "bool"
  assumes distinct: "first \<noteq> later"
    and earlier: "needsRemedy first"
    and current: "needsRemedy later"
    and medicine: "\<forall>t. needsRemedy t \<longrightarrow> callsForReception t"
    and sufficient: "\<not> offeringDeficient"
    and recall: "remembersPassion later"
    and love: "\<forall>t. remembersPassion t \<longrightarrow> charityStrengthened t"
  shows "((\<exists>a b. a \<noteq> b \<and> callsForReception a \<and> callsForReception b) \<and> \<not> offeringDeficient) \<and> charityStrengthened later"
proof -
 note medicineResult = continuing_need_for_the_remedy_can_explain_repeated_reception_without_supposing_the_historical_offering_deficient[where first=first and later=later and needsRemedy=needsRemedy and callsForReception=callsForReception and offeringDeficient=offeringDeficient, OF distinct earlier current medicine sufficient]
 show ?thesis using medicineResult recall love by blast
qed

lemma the_equality_of_what_is_consecrated_extends_to_the_gift_offered_to_the_faithful_through_different_ministers:
  fixes first second :: "'act"
    and spirit :: "'agent"
    and source minister :: "'act \<Rightarrow> 'agent"
    and merit :: "'agent \<Rightarrow> 'merit"
    and sanctity giftOffered :: "'act \<Rightarrow> 'quality"
    and sacredPower :: "'agent \<Rightarrow> 'quality"
  assumes divineFirst: "source first = spirit"
    and divineSecond: "source second = spirit"
    and samePower: "\<forall>x. sanctity x = sacredPower (source x)"
    and differentMerit: "merit (minister first) \<noteq> merit (minister second)"
    and transmission: "\<forall>x. giftOffered x = sanctity x"
  shows "(sanctity first = sanctity second \<and> giftOffered first = giftOffered second) \<and> \<not> (\<forall>x y. giftOffered x = giftOffered y \<longrightarrow> merit (minister x) = merit (minister y))"
proof -
 note equal = unequal_ministerial_merit_cannot_measure_the_sanctity_of_each_rite_whose_principal_is_the_same_spirit[where a=first and b=second and spirit=spirit and source=source and minister=minister and merit=merit and sanctity=sanctity and sacredPower=sacredPower, OF divineFirst divineSecond samePower differentMerit]
 have same: "sanctity first = sanctity second" by (rule conjunct1[OF equal])
 have offered: "giftOffered first = giftOffered second" using transmission[rule_format, of first] transmission[rule_format, of second] same by simp
 have limit: "\<not> (\<forall>x y. giftOffered x = giftOffered y \<longrightarrow> merit (minister x) = merit (minister y))"
 proof
   assume universal: "\<forall>x y. giftOffered x = giftOffered y \<longrightarrow> merit (minister x) = merit (minister y)"
   have equality: "merit (minister first) = merit (minister second)" by (rule universal[rule_format, OF offered])
   show False using differentMerit equality by contradiction
 qed
 show ?thesis by (rule conjI[OF conjI[OF same offered] limit])
qed

lemma the_planter_and_the_one_who_waters_can_both_minister_without_being_the_principal_giver_of_growth:
  fixes paul apollos god :: "'agent"
    and plants waters ministers givesGrowth :: "'agent \<Rightarrow> bool"
  assumes planting: "plants paul"
    and watering: "waters apollos"
    and firstService: "\<forall>x. plants x \<longrightarrow> ministers x"
    and secondService: "\<forall>x. waters x \<longrightarrow> ministers x"
    and divine: "givesGrowth god"
    and principal: "\<forall>x. givesGrowth x \<longrightarrow> x = god"
    and pauline: "paul \<noteq> god"
    and apollonian: "apollos \<noteq> god"
  shows "(ministers paul \<and> ministers apollos \<and> givesGrowth god) \<and> (\<not> givesGrowth paul \<and> \<not> givesGrowth apollos) \<and> \<not> (\<forall>x. ministers x \<longrightarrow> givesGrowth x)"
  using assms by blast

lemma naming_the_sacrifice_for_what_is_consecrated_in_memory_of_the_passion_preserves_one_historical_event:
  fixes first second :: "'act"
    and passion :: "'event"
    and represents :: "'act \<Rightarrow> 'event"
    and consecrated calledSacrifice :: "'act \<Rightarrow> bool"
  assumes distinct: "first \<noteq> second"
    and firstMemory: "represents first = passion"
    and secondMemory: "represents second = passion"
    and prayer: "consecrated first \<and> consecrated second"
    and useOfName: "\<forall>a. consecrated a \<longrightarrow> represents a = passion \<longrightarrow> calledSacrifice a"
  shows "(calledSacrifice first \<and> calledSacrifice second \<and> first \<noteq> second) \<and> (represents first = represents second) \<and> \<not> (\<forall>x y. represents x = represents y \<longrightarrow> x = y)"
proof -
 note counting = repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations[where first=first and second=second and cross=passion and represents=represents, OF distinct firstMemory secondMemory]
 have firstName: "calledSacrifice first" by (rule useOfName[rule_format, OF conjunct1[OF prayer] firstMemory])
 have secondName: "calledSacrifice second" by (rule useOfName[rule_format, OF conjunct2[OF prayer] secondMemory])
 have common: "represents first = represents second" by (rule trans[OF firstMemory sym[OF secondMemory]])
 show ?thesis by (rule conjI[OF conjI[OF firstName conjI[OF secondName distinct]] conjI[OF common counting]])
qed

lemma the_preface_joins_different_communicants_to_one_body_through_receiving_one_undiminished_christ_in_their_distinct_portions:
  fixes first second :: "'person"
    and left right :: "'portion"
    and christ assembly :: "'body"
    and receives :: "'person \<Rightarrow> 'portion"
    and wholeAt :: "'portion \<Rightarrow> 'body"
    and joins :: "'person \<Rightarrow> 'body \<Rightarrow> bool"
    and praysWithAssembly :: "'person \<Rightarrow> bool"
  assumes assign: "receives first = left \<and> receives second = right"
    and division: "left \<noteq> right"
    and presence: "wholeAt left = christ \<and> wholeAt right = christ"
    and speakers: "praysWithAssembly first \<and> praysWithAssembly second"
    and communion: "\<forall>p. praysWithAssembly p \<longrightarrow> wholeAt (receives p) = christ \<longrightarrow> joins p assembly"
  shows "(\<exists>x y. x \<noteq> y \<and> wholeAt x = wholeAt y) \<and> (first \<noteq> second \<and> joins first assembly \<and> joins second assembly) \<and> wholeAt (receives first) = wholeAt (receives second)"
proof -
 note portions = whole_presence_is_shared_by_distinct_portions[where left=left and right=right and christ=christ and wholeAt=wholeAt, OF division presence[THEN conjunct1] presence[THEN conjunct2]]
 have firstWhole: "wholeAt (receives first) = christ" using assign presence by simp
 have secondWhole: "wholeAt (receives second) = christ" using assign presence by simp
 have different: "first \<noteq> second" using assign division by auto
 show ?thesis using portions different firstWhole secondWhole speakers communion by auto
qed

lemma testimony_about_actual_distributed_portions_requires_a_further_premise_to_reach_every_merely_possible_subdivision:
  fixes wholeHost potential :: "'portion"
    and actual possible :: "'portion \<Rightarrow> bool"
    and leftReading rightReading :: "'portion \<Rightarrow> bool"
  assumes given: "actual wholeHost"
    and included: "\<forall>x. actual x \<longrightarrow> possible x"
    and potentialOnly: "possible potential \<and> \<not> actual potential"
    and first: "\<forall>x. possible x \<longrightarrow> leftReading x"
    and second: "\<forall>x. rightReading x \<longleftrightarrow> actual x"
  shows "(\<forall>x. actual x \<longrightarrow> leftReading x \<and> rightReading x) \<and> (possible potential \<and> leftReading potential \<and> \<not> rightReading potential) \<and> wholeHost \<noteq> potential"
  using assms by metis

lemma the_debtors_petition_states_a_condition_for_the_recipients_confidence_which_saying_the_words_alone_does_not_fulfil:
  fixes merciful withholding :: "'person"
    and prays forgives speaksTruly freeOfMortal secure deceivesGod :: "'person \<Rightarrow> bool"
  assumes petitions: "prays merciful \<and> prays withholding"
    and forgivesDebt: "forgives merciful"
    and unforgiving: "\<not> forgives withholding"
    and daily: "freeOfMortal merciful"
    and words: "\<forall>p. prays p \<longrightarrow> (speaksTruly p \<longleftrightarrow> forgives p)"
    and confidence: "\<forall>p. freeOfMortal p \<longrightarrow> forgives p \<longrightarrow> secure p"
    and knows: "\<forall>p. \<not> deceivesGod p"
  shows "(speaksTruly merciful \<and> secure merciful) \<and> (prays withholding \<and> \<not> speaksTruly withholding \<and> \<not> deceivesGod withholding) \<and> \<not> (\<forall>p. prays p \<longrightarrow> forgives p)"
  using assms by metis

lemma ritual_departure_from_the_institution_and_a_recipients_mortal_fault_supply_different_grounds_for_unworthy_approach:
  fixes minister communicant :: "'person"
    and departsFromRite hasMortalFault unworthy :: "'person \<Rightarrow> bool"
  assumes failure: "departsFromRite minister"
    and ritual: "\<forall>p. departsFromRite p \<longrightarrow> unworthy p"
    and caseOfConscience: "hasMortalFault communicant \<and> \<not> departsFromRite communicant"
    and moral: "\<forall>p. hasMortalFault p \<longrightarrow> unworthy p"
  shows "(unworthy minister \<and> unworthy communicant) \<and> minister \<noteq> communicant \<and> \<not> (\<forall>p. unworthy p \<longrightarrow> departsFromRite p)"
  using assms by metis

lemma persevering_intent_at_reception_increases_the_burden_while_a_penitents_existing_weakness_can_coexist_with_readiness:
  fixes penitent attached :: "'person"
    and dailyWeakness intendsSin mortalFault makesSatisfaction readyForReception receives burdensMoreThanPurifies :: "'person \<Rightarrow> bool"
  assumes weak: "dailyWeakness penitent"
    and amendment: "\<not> intendsSin penitent"
    and clear: "\<not> mortalFault penitent"
    and penance: "makesSatisfaction penitent"
    and counsel: "\<forall>p. dailyWeakness p \<longrightarrow> \<not> intendsSin p \<longrightarrow> \<not> mortalFault p \<longrightarrow> makesSatisfaction p \<longrightarrow> readyForReception p"
    and attachment: "intendsSin attached"
    and obstacle: "\<forall>p. intendsSin p \<longrightarrow> \<not> readyForReception p"
    and communion: "receives attached"
    and effect: "\<forall>p. receives p \<longrightarrow> intendsSin p \<longrightarrow> burdensMoreThanPurifies p"
  shows "readyForReception penitent \<and> \<not> readyForReception attached \<and> burdensMoreThanPurifies attached \<and> penitent \<noteq> attached"
proof -
 note readyCases = the_counsel_to_communicate_on_sundays_is_qualified_by_the_condition_of_the_recipient[where penitent=penitent and attached=attached and dailyWeakness=dailyWeakness and intendsSin=intendsSin and graverFault=mortalFault and penance=makesSatisfaction and readyForReception=readyForReception, OF weak amendment clear penance counsel attachment obstacle]
 show ?thesis using readyCases communion attachment effect by blast
qed

lemma the_sunday_counsel_and_the_warning_about_remaining_intent_govern_different_cases_in_the_two_forms_of_gennadiuss_text:
  fixes freeFromAttachment attached :: "'person"
    and persists eligibleOnSundays receives burdened :: "'person \<Rightarrow> bool"
  assumes negative: "\<not> persists freeFromAttachment"
    and positive: "persists attached"
    and invitation: "\<forall>p. \<not> persists p \<longrightarrow> eligibleOnSundays p"
    and qualification: "\<forall>p. eligibleOnSundays p \<longrightarrow> \<not> persists p"
    and actual: "receives attached"
    and warning: "\<forall>p. persists p \<longrightarrow> receives p \<longrightarrow> burdened p"
  shows "(eligibleOnSundays freeFromAttachment \<and> \<not> eligibleOnSundays attached \<and> burdened attached) \<and> \<not> (\<forall>p. receives p \<longrightarrow> eligibleOnSundays p)"
  using assms by metis

lemma the_rule_for_ministers_at_the_altar_does_not_by_itself_impose_communion_at_every_consecration_upon_every_lay_recipient:
  fixes minister lay :: "'person"
    and consecration :: "'occasion"
    and serves :: "'person \<Rightarrow> 'occasion \<Rightarrow> bool"
    and coversMinister :: "'person \<Rightarrow> 'occasion \<Rightarrow> bool"
    and impeded annualNorm :: "'person \<Rightarrow> bool"
  assumes ministers: "\<forall>p e. coversMinister p e \<longleftrightarrow> serves p e"
    and service: "serves minister consecration"
    and outside: "\<not> serves lay consecration"
    and unimpeded: "\<not> impeded lay"
    and feasts: "\<forall>p. \<not> impeded p \<longrightarrow> annualNorm p"
  shows "(coversMinister minister consecration \<and> \<not> coversMinister lay consecration \<and> annualNorm lay) \<and> \<not> (\<forall>p. annualNorm p \<longrightarrow> coversMinister p consecration)"
  using assms by metis

lemma the_remission_of_earlier_sins_in_baptism_is_compatible_with_the_need_for_a_remedy_against_later_daily_faults:
  fixes first later :: "'occasion"
    and oldFault newFault :: "'fault"
    and atBaptism pardoned :: "'fault \<Rightarrow> bool"
    and incurs :: "'occasion \<Rightarrow> 'fault \<Rightarrow> bool"
    and needsRemedy callsForReception :: "'occasion \<Rightarrow> bool"
    and offeringDeficient :: "bool"
  assumes forgiven: "\<forall>f. atBaptism f \<longrightarrow> pardoned f"
    and prior: "atBaptism oldFault"
    and newer: "\<not> atBaptism newFault"
    and laterFault: "incurs later newFault"
    and ailment: "\<forall>t f. incurs t f \<longrightarrow> needsRemedy t"
    and priorNeed: "needsRemedy first"
    and days: "first \<noteq> later"
    and remedy: "\<forall>t. needsRemedy t \<longrightarrow> callsForReception t"
    and sufficient: "\<not> offeringDeficient"
  shows "(pardoned oldFault \<and> oldFault \<noteq> newFault \<and> needsRemedy later) \<and> (\<exists>x y. x \<noteq> y \<and> callsForReception x \<and> callsForReception y) \<and> \<not> offeringDeficient"
proof -
 have need: "needsRemedy later" using ailment laterFault by blast
 note daysWithRemedy = continuing_need_for_the_remedy_can_explain_repeated_reception_without_supposing_the_historical_offering_deficient[where first=first and later=later and needsRemedy=needsRemedy and callsForReception=callsForReception and offeringDeficient=offeringDeficient, OF days priorNeed need remedy sufficient]
 show ?thesis using daysWithRemedy forgiven prior newer need by blast
qed

lemma receiving_the_same_living_body_on_two_days_does_not_consume_it_in_the_sense_of_ending_its_life:
  fixes first later :: "'occasion"
    and christ :: "'body"
    and received :: "'occasion \<Rightarrow> 'body"
    and livingAfter :: "'occasion \<Rightarrow> 'body \<Rightarrow> bool"
    and naturallyDestroyedBy :: "'body \<Rightarrow> 'occasion \<Rightarrow> bool"
  assumes days: "first \<noteq> later"
    and firstGift: "received first = christ"
    and laterGift: "received later = christ"
    and endures: "livingAfter first christ \<and> livingAfter later christ"
    and death: "\<forall>b t. naturallyDestroyedBy b t \<longrightarrow> \<not> livingAfter t b"
  shows "(first \<noteq> later \<and> received first = received later) \<and> (\<not> naturallyDestroyedBy christ first \<and> \<not> naturallyDestroyedBy christ later) \<and> \<not> (\<forall>t. naturallyDestroyedBy (received t) t)"
  using assms by metis

lemma the_fraction_of_what_is_seen_does_not_divide_the_living_reality_apprehended_by_faith_in_the_mass_commentary:
  fixes appearance body :: "'object"
    and broken incorruptible seen confessedAsSalvific :: "'object \<Rightarrow> bool"
  assumes fraction: "broken appearance"
    and risen: "incorruptible body"
    and integrity: "\<forall>x. incorruptible x \<longrightarrow> \<not> broken x"
    and sight: "seen appearance"
    and faith: "confessedAsSalvific body"
  shows "(seen appearance \<and> broken appearance \<and> appearance \<noteq> body) \<and> (confessedAsSalvific body \<and> \<not> broken body) \<and> \<not> (\<forall>x. confessedAsSalvific x \<longrightarrow> broken x)"
proof -
 note difference = a_true_breaking_of_the_species_leaves_the_incorruptible_body_undivided[where species=appearance and body=body and broken=broken and incorruptible=incorruptible, OF fraction risen integrity]
 show ?thesis using difference sight faith by blast
qed

lemma failure_to_intend_the_effect_as_correctly_believed_and_the_complete_absence_of_intention_receive_different_answers:
  fixes mistaken empty :: "'act"
    and intendsAct understands sufficient actual :: "'act \<Rightarrow> bool"
  assumes practice: "intendsAct mistaken"
    and error: "\<not> understands mistaken"
    and reported: "\<forall>x. intendsAct x \<longrightarrow> sufficient x"
    and noIntention: "\<not> sufficient empty"
    and requiresIntent: "\<forall>x. actual x \<longrightarrow> sufficient x"
  shows "(sufficient mistaken \<and> \<not> understands mistaken) \<and> \<not> actual empty \<and> \<not> (\<forall>x. \<not> understands x \<longrightarrow> \<not> sufficient x)"
proof -
 note earlier = the_intention_to_perform_the_churchs_act_can_be_present_despite_a_defective_understanding[where minister=mistaken and intendsAct=intendsAct and understands=understands and sufficientIntention=sufficient, OF practice error reported]
 show ?thesis using earlier error requiresIntent noIntention by blast
qed

lemma the_appearance_of_the_mouse_eating_does_not_identify_what_was_eaten_in_the_masters_reservation:
  fixes first second :: "'answer"
    and body :: "'food"
    and food :: "'answer \<Rightarrow> 'food"
    and observation :: "'answer \<Rightarrow> 'observation"
  assumes appearance: "observation first = observation second"
    and excluded: "food first \<noteq> body \<and> food second \<noteq> body"
    and different: "food first \<noteq> food second"
  shows "(food first \<noteq> body \<and> food second \<noteq> body) \<and> first \<noteq> second \<and> \<not> (\<forall>x y. observation x = observation y \<longrightarrow> food x = food y)"
  using assms by metis

lemma aquinas_allows_two_readings_of_lombards_denial_which_agree_on_sacramental_use_and_differ_on_presence:
  fixes properOnly departure :: "'reading"
    and takesSpecies receivesAsSacrament bodyRemains :: "'reading \<Rightarrow> bool"
  assumes contact: "takesSpecies properOnly \<and> takesSpecies departure"
    and lack: "\<not> receivesAsSacrament properOnly \<and> \<not> receivesAsSacrament departure"
    and difference: "bodyRemains properOnly \<and> \<not> bodyRemains departure"
  shows "(takesSpecies properOnly \<and> \<not> receivesAsSacrament properOnly \<and> bodyRemains properOnly) \<and> (takesSpecies departure \<and> \<not> receivesAsSacrament departure \<and> \<not> bodyRemains departure) \<and> properOnly \<noteq> departure \<and> \<not> (\<forall>r. \<not> receivesAsSacrament r \<longrightarrow> \<not> bodyRemains r)"
  using assms by metis

lemma the_possible_recovery_of_the_species_and_the_distinction_between_use_and_existence_answer_two_premises_of_the_departure_account:
  fixes recoverable unavailable :: "'case"
    and swallowed canStillUse existsHere :: "'case \<Rightarrow> bool"
  assumes recovery: "swallowed recoverable \<and> canStillUse recoverable"
    and independent: "\<not> canStillUse unavailable \<and> existsHere unavailable"
  shows "\<not> (\<forall>x. swallowed x \<longrightarrow> \<not> canStillUse x) \<and> \<not> (\<forall>x. \<not> canStillUse x \<longrightarrow> \<not> existsHere x) \<and> recoverable \<noteq> unavailable"
  using assms by metis

lemma the_two_conjectures_in_the_pauline_gloss_agree_with_the_exclusion_of_christs_body_and_disagree_about_whether_anything_was_eaten:
  fixes empty restored :: "'account"
    and nothing bread body :: "'outcome"
    and food :: "'account \<Rightarrow> 'outcome"
    and visible :: "'account \<Rightarrow> 'observation"
    and something :: "'outcome \<Rightarrow> bool"
  assumes first: "food empty = nothing"
    and second: "food restored = bread"
    and negative: "\<not> something nothing"
    and positive: "something bread"
    and christ: "something body"
    and breadIsDistinct: "bread \<noteq> body"
    and sameSight: "visible empty = visible restored"
  shows "(food empty \<noteq> body \<and> food restored \<noteq> body) \<and> (\<not> something (food empty) \<and> something (food restored)) \<and> empty \<noteq> restored \<and> \<not> (\<forall>x y. visible x = visible y \<longrightarrow> food x = food y)"
proof -
 have noFood: "\<not> something (food empty)" using first negative by simp
 have yesFood: "something (food restored)" using second positive by simp
 have exclude: "food empty \<noteq> body \<and> food restored \<noteq> body" using noFood christ second breadIsDistinct by auto
 have distinct: "food empty \<noteq> food restored" using noFood yesFood by metis
 note readings = the_appearance_of_the_mouse_eating_does_not_identify_what_was_eaten_in_the_masters_reservation[where first=empty and second=restored and body=body and food=food and observation=visible, OF sameSight exclude distinct]
 show ?thesis using readings noFood yesFood by blast
qed

lemma the_two_readings_of_the_portion_in_the_cup_differ_about_its_mystical_meaning_while_preserving_its_sacramental_referent:
  fixes dipped eaten reserved :: "'portion"
    and first second :: "'portion \<Rightarrow> 'meaning"
    and risen pilgrim departed :: "'meaning"
    and received :: "'portion \<Rightarrow> 'body"
    and christ :: "'body"
  assumes cup: "first dipped = risen"
    and earth: "first eaten = pilgrim"
    and grave: "first reserved = departed"
    and states: "risen \<noteq> pilgrim"
    and whole: "\<forall>p. received p = christ"
    and undergoing: "second dipped = pilgrim"
  shows "(first dipped \<noteq> second dipped \<and> first dipped \<noteq> first eaten) \<and> (received dipped = received eaten \<and> received reserved = christ) \<and> \<not> (\<forall>p. first p = second p)"
proof -
 note distinct = distinct_portions_can_have_distinct_figural_significations_while_each_has_the_whole_christ_as_its_referent[where dipped=dipped and received=eaten and remaining=reserved and meaning=first and risen=risen and pilgrim=pilgrim and buried=departed and referent=received and christ=christ, OF cup earth grave states whole]
 have swap: "first dipped \<noteq> second dipped" using cup undergoing states by simp
 show ?thesis using distinct swap by blast
qed

lemma the_benefit_received_from_the_one_death_and_the_command_of_remembrance_explain_the_obligation_at_distinct_meals:
  fixes recipient :: "'person"
    and earlier later :: "'meal"
    and cross :: "'event"
    and receives :: "'person \<Rightarrow> 'meal \<Rightarrow> bool"
    and memorial :: "'meal \<Rightarrow> 'event"
    and liberates :: "'event \<Rightarrow> 'person \<Rightarrow> bool"
    and oughtRemember :: "'person \<Rightarrow> 'meal \<Rightarrow> 'event \<Rightarrow> bool"
  assumes first: "receives recipient earlier"
    and second: "receives recipient later"
    and different: "earlier \<noteq> later"
    and institution: "memorial earlier = cross \<and> memorial later = cross"
    and redemption: "liberates cross recipient"
    and obligation: "\<forall>p m e. receives p m \<longrightarrow> memorial m = e \<longrightarrow> liberates e p \<longrightarrow> oughtRemember p m e"
  shows "(oughtRemember recipient earlier cross \<and> oughtRemember recipient later cross) \<and> \<not> (\<forall>x y. memorial x = memorial y \<longrightarrow> x = y)"
proof -
 note memorials = repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations[where first=earlier and second=later and cross=cross and represents=memorial, OF different institution[THEN conjunct1] institution[THEN conjunct2]]
 show ?thesis using memorials obligation first second institution redemption by blast
qed

lemma the_life_giving_food_in_augustines_sermon_can_be_received_repeatedly_without_diminishing_what_remains_to_be_received:
  fixes receives givesLife deathOfChrist :: "nat \<Rightarrow> bool"
    and available :: "nat \<Rightarrow> nat"
  assumes firstAvailable: "0 < available 0"
    and meals: "\<forall>n. receives n"
    and nourishment: "\<forall>n. receives n \<longrightarrow> givesLife n"
    and risen: "\<forall>n. \<not> deathOfChrist n"
    and preserved: "\<forall>n. receives n \<longrightarrow> available (n + 1) = available n"
  shows "(\<forall>n. available n = available 0 \<and> 0 < available n \<and> givesLife n) \<and> \<not> (\<forall>n. receives n \<longrightarrow> deathOfChrist n)"
proof -
 have amount: "\<And>n. available n = available 0"
 proof -
  fix n
  have step: "\<And>k. available (Suc k) = available k"
  proof -
   fix k
   have "available (k + 1) = available k" using preserved meals by blast
   then show "available (Suc k) = available k" by simp
  qed
  show "available n = available 0" by (induction n) (simp_all add: step)
 qed
 have alive: "\<not> (\<forall>n. receives n \<longrightarrow> deathOfChrist n)"
  using receiving_life_from_the_risen_christ_does_not_require_putting_him_to_death_again[where reception="0::nat" and eaten=receives and deathOfChrist=deathOfChrist and givesLife=givesLife, OF meals[rule_format, of 0] risen[rule_format, of 0] nourishment] by blast
 show ?thesis using amount firstAvailable nourishment meals alive by metis
qed

end
