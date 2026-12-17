import Scholasticism.Aquinas.PropheticSightAndKnowledgeFromEffects
import Scholasticism.Aquinas.MoralOldLaw
import Scholasticism.Aquinas.ChangingConditionsCustomAndEntrustedDispensation

namespace Aquinas.TheGoodnessOfTheMosaicLawAndTheOfficeOfItsMessengers

/-- I-II.98.1, arg. 1. The objection reads Ezekiel 20:25 as denying the goodness a law must have in every one of its precepts. The reply qualifies the sense in which the rites fail to be good. -/
theorem a_non_good_precept_in_ezekiel_would_disprove_the_goodness_of_the_whole_law_if_every_kind_of_goodness_were_required_in_every_precept
    {L R : Type}
    (oldLaw : L)
    (rite : R)
    (partOf : R → L → Prop)
    (goodPrecept : R → Prop)
    (goodLaw : L → Prop)
    (member : partOf rite oldLaw)
    (ezekiel : ¬ goodPrecept rite)
    (premise : ∀ l, goodLaw l → ∀ r, partOf r l → goodPrecept r) :
    ¬ goodLaw oldLaw := fun h => ezekiel (premise oldLaw h rite member)

/-- I-II.98.1, ad 1. Aquinas reads Ezekiel 20:25–26 through ceremonial precepts and the presentation of the firstborn. Manifesting defilement and imparting cleansing are distinct effects. The proof attributes this interpretation to Aquinas. -/
theorem a_rite_that_discloses_the_worshippers_need_of_cleansing_can_fail_to_confer_the_grace_that_cleanses
    {R : Type}
    (offering : R)
    (witnessesFault confersGrace cleanses : R → Prop)
    (testimony : witnessesFault offering)
    (limitation : ¬ confersGrace offering)
    (necessity : ∀ r, cleanses r → confersGrace r) :
    (witnessesFault offering ∧ ¬ cleanses offering) ∧ ¬ (∀ r, witnessesFault r → cleanses r) := by
  have n := fun h => limitation (necessity offering h)
  exact ⟨⟨testimony,n⟩,fun all => n (all offering testimony)⟩

/-- I-II.98.1, arg. 2. The objection reads the death and increase of transgression in Romans 5 and 7 as effects attributable to the law. It adds the judgment that a law responsible for such harm cannot serve common welfare. -/
theorem the_growth_of_transgression_after_the_command_in_romans_contradicts_a_good_law_only_on_a_causal_reading
    {L : Type}
    (law : L)
    (occasionForFault causesHarm benefits good : L → Prop)
    (paul : occasionForFault law)
    (cause : ∀ l, occasionForFault l → causesHarm l)
    (harm : ∀ l, causesHarm l → ¬ benefits l)
    (criterion : ∀ l, good l → benefits l) :
    ¬ good law := fun h => harm law (cause law paul) (criterion law h)

/-- I-II.98.1, ad 2. Romans 7 makes sin the agent and the command its occasion. Aquinas reads the ut of Romans 5 consecutively. He gives two explanations of increase, added gravity of disobedience and intensified desire. The proof reconstructs the first and keeps the two causes distinct. -/
theorem sin_taking_occasion_from_a_prohibition_can_explain_increased_guilt_without_assigning_the_efficient_cause_of_sin_to_the_command
    {X : Type}
    (sin command : X)
    (takesOccasion : X → X → Prop)
    (prohibits efficientlyCauses aggravatesBreach : X → Prop)
    (paul : takesOccasion sin command)
    (precept : prohibits command)
    (gravity : ∀ x, prohibits x → aggravatesBreach x)
    (assignment : efficientlyCauses sin ∧ ¬ efficientlyCauses command) :
    (takesOccasion sin command ∧ aggravatesBreach command ∧ ¬ efficientlyCauses command) ∧ sin ≠ command := ⟨⟨paul,gravity command precept,assignment.2⟩,fun e => assignment.2 (e ▸ assignment.1)⟩

/-- I-II.98.1, arg. 3. The objection joins the demand for an observable law to Peter’s statement at the dispute over requiring Gentile believers to bear the yoke in Acts 15. -/
theorem peters_unbearable_yoke_would_refute_the_laws_goodness_if_the_required_possibility_meant_fulfilment_without_assistance
    {L : Type}
    (yoke : L)
    (good possibleUnaided : L → Prop)
    (peter : ¬ possibleUnaided yoke)
    (meaning : ∀ l, good l → possibleUnaided l) :
    ¬ good yoke := fun h => peter (meaning yoke h)

/-- I-II.98.1, ad 3. Aquinas joins Romans 9:16 with Psalm 118:32. The widening of the heart is read as grace and charity. Receiving that aid and being commanded by the written rule do not make the rule the giver. -/
theorem the_runner_in_the_psalm_can_keep_the_precepts_with_aid_which_the_written_rule_does_not_itself_impart
    {P : Type}
    (runner : P)
    (instructed aided canKeep receivesFromText : P → Prop)
    (command : instructed runner)
    (enlargement : aided runner)
    (fulfillment : ∀ p, instructed p → aided p → canKeep p)
    (distinctGift : ¬ receivesFromText runner) :
    (aided runner ∧ canKeep runner ∧ ¬ receivesFromText runner) ∧ ¬ (∀ p, canKeep p → receivesFromText p) := by
  have h := fulfillment runner command enlargement
  exact ⟨⟨enlargement,h,distinctGift⟩,fun all => distinctGift (all runner h)⟩

/-- I-II.98.1, s. c.. Romans 7:12 calls the law holy and the command good. Aquinas supplies the distinct end-relative criterion of perfection. Its absence leaves Paul’s assertion of holiness and goodness intact. -/
theorem pauls_praise_of_the_command_in_romans_is_compatible_with_the_limit_on_what_the_old_law_can_confer
    {L : Type}
    (law : L)
    (holy consonant good confersGrace perfect : L → Prop)
    (paul : holy law)
    (rectitude : consonant law)
    (norm : ∀ l, consonant l → good l)
    (limitation : ¬ confersGrace law)
    (endOfLaw : ∀ l, perfect l → confersGrace l) :
    (holy law ∧ good law ∧ ¬ perfect law) ∧ ¬ (∀ l, good l → perfect l) := by
  have h := Aquinas.MoralOldLaw.the_old_law_can_be_good_and_incomplete consonant good confersGrace perfect law rectitude norm limitation endOfLaw
  exact ⟨⟨paul,h⟩,fun all => h.2 (all law h.1)⟩

/-- I-II.98.2, arg. 1. The objection takes Deuteronomy 32:4 to assert the absolute perfection of every divine work at each stage. -/
theorem a_failure_of_absolute_perfection_excludes_a_divine_work_only_under_an_absolute_reading_of_deuteronomy
    {L : Type}
    (law : L)
    (divine finished : L → Prop)
    (imperfect : ¬ finished law)
    (reading : ∀ l, divine l → finished l) :
    ¬ divine law := fun h => imperfect (reading law h)

/-- I-II.98.2, ad 1. The schoolmaster of Galatians 3 can have a perfectly fitting task for a child. The child still has a later end. Aquinas applies that distinction of respects to the Law. -/
theorem perfection_in_a_pedagogical_stage_need_not_include_the_perfection_of_the_end_of_education
    {S : Type}
    (childhood : S)
    (fitsStage readyForEnd perfectAtStage perfectAbsolutely : S → Prop)
    (proportion : fitsStage childhood)
    (development : ¬ readyForEnd childhood)
    (measure : ∀ s, fitsStage s → perfectAtStage s)
    (finalMeasure : ∀ s, perfectAbsolutely s → readyForEnd s) :
    (perfectAtStage childhood ∧ ¬ perfectAbsolutely childhood) ∧ ¬ (∀ s, perfectAtStage s → perfectAbsolutely s) := by
  have y := measure childhood proportion
  have n := fun h => development (finalMeasure childhood h)
  exact ⟨⟨y,n⟩,fun all => n (all childhood y)⟩

/-- I-II.98.2, arg. 2. The objector joins Ecclesiastes 3:14 and Hebrews 7:18. The contradiction depends on making everlasting duration an unqualified requirement of any divine institution. -/
theorem the_end_of_the_earlier_command_in_hebrews_would_exclude_divine_origin_if_every_divine_institution_had_to_endure_perpetually
    {R : Type}
    (earlier : R)
    (fromGod enduring : R → Prop)
    (hebrews : ¬ enduring earlier)
    (reading : ∀ r, fromGod r → enduring r) :
    ¬ fromGod earlier := fun h => hebrews (reading earlier h)

/-- I-II.98.2, ad 2. Galatians 3:25 and Hebrews 7 distinguish a temporary office from a defective appointment. The objector’s appeal to duration is answered by the intention attached to the institution. -/
theorem ceasing_to_be_under_a_tutor_after_reaching_the_intended_stage_is_compatible_with_the_tutors_previous_usefulness
    {T : Type}
    (preparation arrival : T)
    (underTutor suitedToTime : T → Prop)
    (before : underTutor preparation)
    (onceUseful : ∀ t, underTutor t → suitedToTime t)
    (after : ¬ underTutor arrival) :
    (suitedToTime preparation ∧ ¬ underTutor arrival) ∧ ¬ (∀ t, underTutor t) := ⟨⟨onceUseful preparation before,after⟩,fun all => after (all arrival)⟩

/-- I-II.98.2, arg. 3. The objection identifies permitting a situation in which a fault is taken with a failure to exercise legislative wisdom. -/
theorem the_command_as_an_occasion_of_sin_would_exclude_a_wise_lawgiver_if_every_such_occasion_had_to_be_removed
    {L : Type}
    (command : L)
    (occasion permittedByWise : L → Prop)
    (occasionExists : occasion command)
    (exclusion : ∀ l, permittedByWise l → ¬ occasion l) :
    ¬ permittedByWise command := fun h => exclusion command h occasionExists

/-- I-II.98.2, ad 3. Aquinas gives humiliation and recourse to grace as a possible end of permitting the discovery of sin. The conditional argument leaves open whether a given person actually responds. -/
theorem discovering_ones_inability_to_meet_a_known_command_can_turn_self_confidence_toward_a_request_for_grace
    {P : Type}
    (learner : P)
    (presumes discoversFailure humbled seeksAid : P → Prop)
    (selfTrust : presumes learner)
    (discovery : ∀ p, presumes p → discoversFailure p → humbled p)
    (recourse : ∀ p, humbled p → seeksAid p) :
    (discoversFailure learner → seeksAid learner) ∧ (¬ seeksAid learner → ¬ discoversFailure learner) := by
  have h := fun x => recourse learner (discovery learner selfTrust x)
  exact ⟨h,fun n x => n (h x)⟩

/-- I-II.98.2, arg. 4. The objection invokes 1 Timothy 2:4. It requires a further identification of what is given alongside the law with what the law supplies by itself. -/
theorem the_universal_will_to_save_excludes_an_insufficient_law_only_if_it_has_to_be_the_whole_saving_provision
    {L : Type}
    (law : L)
    (givenByGod sufficientAlone : L → Prop)
    (willsSalvation : Prop)
    (will : willsSalvation)
    (alone : ¬ sufficientAlone law)
    (inference : ∀ l, willsSalvation → givenByGod l → sufficientAlone l) :
    ¬ givenByGod law := fun h => alone (inference law will h)

/-- I-II.98.2, ad 4. The reply grants that the law is insufficient by itself and appeals to the fathers justified by faith in the mediator. It expressly extends that same mode of justification to Christians. -/
theorem faith_in_the_mediator_supplies_the_fathers_with_a_saving_aid_alongside_an_insufficient_law
    {P : Type}
    (father disciple : P)
    (trustsMediator receivesAid justified byTextAlone : P → Prop)
    (witnesses : trustsMediator father ∧ trustsMediator disciple)
    (provision : ∀ p, trustsMediator p → receivesAid p)
    (faith : ∀ p, trustsMediator p → justified p)
    (limit : ¬ byTextAlone father) :
    (receivesAid father ∧ justified father ∧ justified disciple) ∧ ¬ (∀ p, justified p → byTextAlone p) := by
  have h := faith father witnesses.1
  exact ⟨⟨provision father witnesses.1,h,faith disciple witnesses.2⟩,fun all => limit (all father h)⟩

/-- I-II.98.2, s. c.. Matthew 15 quotes the Mosaic precept about parents as God’s. The proof records the authority of this precept. Aquinas’s inference about the entire institution also depends on the unity of the saving design. -/
theorem christs_identification_of_honoring_ones_parents_as_gods_command_supplies_an_instance_of_divine_legislation_in_the_mosaic_text
    {P : Type}
    (honor : P)
    (mosaic calledDivine fromGod : P → Prop)
    (exodus : mosaic honor)
    (matthew : calledDivine honor)
    (testimony : ∀ p, calledDivine p → fromGod p) :
    (∃ p, mosaic p ∧ fromGod p) ∧ ¬ (∀ p, mosaic p → ¬ fromGod p) := by
  have d := testimony honor matthew
  exact ⟨⟨honor,exodus,d⟩,fun all => all honor exodus d⟩

/-- I-II.98.3, arg. 1. The objection combines Psalm 102 on the angels’ ministry with Exodus 20 concerning the Lord who speaks. Its inference turns on identifying the person whose authority the words express with the sole mouth that announces them. -/
theorem the_divine_first_person_in_exodus_excludes_an_angelic_messenger_only_if_the_grammatical_speaker_is_the_sole_agent_of_delivery
    {P : Type}
    (god angel : P)
    (speaksAsLord delivers : P → Prop)
    (exodus : speaksAsLord god)
    (distinction : god ≠ angel)
    (immediate : ∀ p, speaksAsLord p → ∀ a, delivers a → a = p) :
    ¬ delivers angel := fun h => distinction (immediate god exodus angel h).symm

/-- I-II.98.3, ad 1. Gregory’s preface to Job uses the angel at the bush to illustrate inspired speech. Designation by the one represented is distinguished from identity with the principal speaker. -/
theorem gregorys_two_designations_of_the_messenger_can_follow_from_outward_ministry_and_the_divine_source_of_the_utterance
    {A : Type}
    (angel god : A)
    (serves speaksFor : A → A → Prop)
    (calledAngel calledLord : A → Prop)
    (outward : serves angel god)
    (inward : speaksFor angel god)
    (office : ∀ a, serves a god → calledAngel a)
    (representation : ∀ a, speaksFor a god → calledLord a)
    (distinction : angel ≠ god) :
    (calledAngel angel ∧ calledLord angel ∧ angel ≠ god) ∧ ¬ (∀ a, calledLord a → a = god) := by
  have name := representation angel inward
  exact ⟨⟨office angel outward,name,distinction⟩,fun all => distinction (all angel name)⟩

/-- I-II.98.3, arg. 2. The objector combines John 1:17 and the friendly speech of Exodus 33:11. It turns face-to-face speech at that occasion into immediacy of instruction. -/
theorem taking_face_to_face_in_exodus_as_immediate_instruction_puts_moses_in_direct_receipt_of_the_law_on_the_objectors_reading
    {P : Type}
    (moses : P)
    (receives delivers faceToFace instructedImmediately : P → Prop)
    (john : delivers moses)
    (transmitsWhatReceived : ∀ p, delivers p → receives p)
    (exodus : faceToFace moses)
    (inference : ∀ p, receives p → faceToFace p → instructedImmediately p) :
    instructedImmediately moses := inference moses (transmitsWhatReceived moses john) exodus

/-- I-II.98.3, ad 2. Aquinas joins Exodus 33:11 to the subsequent request for glory. He gives two readings of the first expression, the people’s perspective and familiar contemplation below essential vision. The proof reconstructs the representative reading. Augustine’s later reading of Numbers 12 is about a different occasion. -/
theorem the_encounter_described_as_face_to_face_can_precede_a_request_for_vision_still_desired_by_moses
    {T : Type}
    (encounter : T)
    (ordinary seesSign seesNature faceToFace desiresNature : T → Prop)
    (scene : ordinary encounter ∧ seesSign encounter)
    (limit : ∀ t, ordinary t → ¬ seesNature t)
    (speech : faceToFace encounter)
    (prayer : desiresNature encounter) :
    (∃ t, seesSign t ∧ ¬ seesNature t) ∧ (faceToFace encounter ∧ desiresNature encounter ∧ ¬ seesNature encounter) ∧ ¬ (∀ t, faceToFace t → seesNature t) := by
  have witness := Aquinas.Prima.the_gloss_on_exodus_distinguishes_mortal_apparitions_from_vision_of_the_nature T encounter ordinary seesSign seesNature scene limit
  have n := limit encounter scene.1
  exact ⟨witness,⟨speech,prayer,n⟩,fun all => n (all encounter speech)⟩

/-- I-II.98.3, arg. 3. Hebrews 1 calls the angels ministering spirits. The objection strictly reserves legislation to the prince, then applies that reservation also to the ministerial act of transmitting the law. -/
theorem reserving_the_institution_of_saving_law_to_its_prince_excludes_angelic_promulgation_only_if_every_messenger_must_be_its_prince
    {P : Type}
    (angel : P)
    (minister sovereign promulgates : P → Prop)
    (hebrews : minister angel)
    (distinction : ∀ p, minister p → ¬ sovereign p)
    (identification : ∀ p, promulgates p → sovereign p) :
    ¬ promulgates angel := fun h => distinction angel hebrews (identification angel h)

/-- I-II.98.3, ad 3. Aquinas compares the authority to give law and the office of publishing it. Applying the earlier proof of mediated delivery yields distinct agents of transmission and authorship in this case. -/
theorem the_ministers_promulgation_leaves_the_laws_institution_with_its_principal_author
    {L A : Type}
    (god angel : A)
    (law : L)
    (serves : A → A → Prop)
    (delivers authors : A → L → Prop)
    (commission : serves angel god)
    (transmission : delivers angel law)
    (mission : ∀ a p x, serves a p → delivers a x → authors p x)
    (different : angel ≠ god) :
    (delivers angel law ∧ authors god law) ∧ ¬ (∀ a p, delivers a law → authors p law → a = p) := by
  have h := Aquinas.MoralOldLaw.a_minister_can_deliver_what_derives_from_a_principal_giver serves delivers authors god angel law commission transmission mission
  exact ⟨h,fun all => different (all angel god h.1 h.2)⟩

/-- I-II.98.3, s. c.. Aquinas places Galatians 3:19 beside Stephen’s speech in Acts 7:53. Mediation recorded in the first text and the receipt of the law in the second identify successive relations of the same law. -/
theorem galatians_names_the_mediator_and_stephen_names_the_receiving_community_in_testimony_to_angelic_delivery
    {L : Type}
    (law : L)
    (throughAngels inMediatorsHand receivedByPeople : L → Prop)
    (galatians : throughAngels law ∧ inMediatorsHand law)
    (stephen : receivedByPeople law) :
    ∃ l, throughAngels l ∧ inMediatorsHand l ∧ receivedByPeople l := ⟨law,galatians.1,galatians.2,stephen⟩

end Aquinas.TheGoodnessOfTheMosaicLawAndTheOfficeOfItsMessengers
