import Scholasticism.Aquinas.OneFinalEndDifferentOfficesAndTheLimitsOfCommissionDisputed

namespace Aquinas.StudyTheCommunicationOfTruthCommonPossessionsAndSolitudeDisputed

/-- II-II.188.5, arg. 1. Psalm 70:15 in the Gallican Psalter uses litteraturam. The objection reads it as an unqualified verdict on learning. The gloss which Aquinas invokes distinguishes confidence in the letter of the old law from study as such. A learner may reject the former while engaging in the latter. -/
theorem the_litteratura_of_the_psalm_gloss_has_a_narrower_reference_than_every_form_of_literary_learning
    {P : Type}
    (studies trustsInLetter approvesRite : P → Prop)
    (reader : P)
    (learning : studies reader)
    (rejection : ¬ approvesRite reader)
    (interpretation : ∀ p, trustsInLetter p → approvesRite p) :
    studies reader ∧ ¬ (∀ p, studies p → trustsInLetter p) := ⟨learning,fun all => rejection (interpretation _ (all _ learning))⟩

/-- II-II.188.5, ad 1. The ordinary and great glosses both preserve a reading concerning the figures or letter of the law. The Great Gloss also notes the variant negotiationes. Aquinas makes the more specific application to circumcision and other ritual observances. The proof tracks the narrower referent. -/
theorem rejecting_reliance_on_the_literal_observance_leaves_room_for_the_study_of_sacred_doctrine
    {P : Type}
    (studies trustsInLetter approvesRite : P → Prop)
    (reader : P)
    (learning : studies reader)
    (rejection : ¬ approvesRite reader)
    (interpretation : ∀ p, trustsInLetter p → approvesRite p) :
    studies reader ∧ ¬ (∀ p, studies p → trustsInLetter p) := the_litteratura_of_the_psalm_gloss_has_a_narrower_reference_than_every_form_of_literary_learning studies trustsInLetter approvesRite reader learning rejection interpretation

/-- II-II.188.5, arg. 2. The objector appeals to the philosophical schools and to Jerome on Titus. Aquinas distinguishes partisan zeal in Jerome from literary study. Paul’s Corinthians can possess knowledge while being called to concord. The objection also needs a premise joining study to pride. -/
theorem jeromes_studia_of_rival_factions_do_not_identify_a_literary_study_conducted_in_charity
    {A : Type}
    (studies charitable builds divides : A → Prop)
    (inquiry : A)
    (scholarship : studies inquiry ∧ charitable inquiry)
    (useOfKnowledge : ∀ a, studies a → charitable a → builds a)
    (concord : ∀ a, builds a → ¬ divides a) :
    builds inquiry ∧ ¬ (∀ a, studies a → divides a) := by
  have h := useOfKnowledge _ scholarship.1 scholarship.2
  exact ⟨h,fun all => concord _ h (all _ scholarship.1)⟩

/-- II-II.188.5, ad 2. Knowledge pursued with charity is assigned a constructive effect. In this comparison the source of dissension is the proud or factional use of knowledge. The model exhibits a charitable study outside that class. -/
theorem pauls_recognition_of_knowledge_and_his_appeal_for_concord_can_be_addressed_to_the_same_students
    {A : Type}
    (studies charitable builds divides : A → Prop)
    (inquiry : A)
    (scholarship : studies inquiry ∧ charitable inquiry)
    (useOfKnowledge : ∀ a, studies a → charitable a → builds a)
    (concord : ∀ a, builds a → ¬ divides a) :
    builds inquiry ∧ ¬ (∀ a, studies a → divides a) := jeromes_studia_of_rival_factions_do_not_identify_a_literary_study_conducted_in_charity studies charitable builds divides inquiry scholarship useOfKnowledge concord

/-- II-II.188.5, arg. 3. The objection compares pagan philosophers and secular professors with students under religious vows. Aquinas refers other studies to sacred doctrine and cites Augustine’s explanation in De musica of taking time to address people misled by promises of knowledge. Sharing subject matter does not identify final purpose. -/
theorem using_a_secular_discipline_in_service_of_sacred_learning_can_give_that_study_a_different_ultimate_end
    {A : Type}
    (secularSubject servesDoctrine fits : A → Prop)
    (discipline : A)
    (material : secularSubject discipline)
    (useOfReason : servesDoctrine discipline)
    (rule : ∀ a, servesDoctrine a → fits a) :
    secularSubject discipline ∧ fits discipline := ⟨material,rule _ useOfReason⟩

/-- II-II.188.5, ad 3. Augustine’s reason supplies an intermediate use for a study outside the principal curriculum. From that use and the rule making such a study relevant to sacred teaching follows its place in this particular vocation. -/
theorem augustines_use_of_a_secondary_discipline_for_the_sake_of_those_he_teaches_specifies_its_vocational_relevance
    {A : Type}
    (secularSubject servesDoctrine fits : A → Prop)
    (discipline : A)
    (material : secularSubject discipline)
    (useOfReason : servesDoctrine discipline)
    (rule : ∀ a, servesDoctrine a → fits a) :
    secularSubject discipline ∧ fits discipline := using_a_secular_discipline_in_service_of_sacred_learning_can_give_that_study_a_different_ultimate_end secularSubject servesDoctrine fits discipline material useOfReason rule

/-- II-II.188.5, s. c.. Jerome invites Paulinus to learn on earth what persists in heaven and offers to inquire with him. A persistent object of knowledge and the appropriateness of its pursuit give a counterexample to a blanket exclusion of learning under a monastic vocation. -/
theorem jeromes_invitation_to_paulinus_to_learn_identifies_a_kind_of_study_appropriate_to_a_monk
    {A : Type}
    (learned endures appropriate : A → Prop)
    (matter : A)
    (invitation : learned matter)
    (continuity : endures matter)
    (monasticStudy : ∀ a, learned a → endures a → appropriate a) :
    ∃ a, learned a ∧ appropriate a := ⟨_,invitation,monasticStudy _ invitation continuity⟩

/-- II-II.188.6, arg. 1. The decretal prefers public instruction to silence in the case before it. Aquinas limits the public activity in that comparison to those works ordered to the spiritual good of others. Teaching that shares a truth already contemplated adds a further act. -/
theorem the_decretals_case_of_teaching_can_combine_contemplation_and_communication
    {A : Type}
    (considers communicates : A → Prop)
    (solitary teacher : A)
    (silence : considers solitary ∧ ¬ communicates solitary)
    (doctrine : considers teacher ∧ communicates teacher) :
    (∃ a, considers a ∧ communicates a) ∧ ¬ (∀ a, considers a → communicates a) := Aquinas.ReligiousCommunitiesAndEnds.sharing_the_fruit_of_contemplation_adds_an_act_for_the_neighbor considers communicates solitary teacher silence doctrine

/-- II-II.188.6, ad 1. The distinction concerns the kind of active work. A person can contemplate without teaching, while a teacher communicates what is contemplated. The formal result does not extend the decretal’s priority to every kind of external work. -/
theorem instruction_directed_to_anothers_spiritual_good_qualifies_the_active_work_in_the_comparison
    {A : Type}
    (considers communicates : A → Prop)
    (solitary teacher : A)
    (silence : considers solitary ∧ ¬ communicates solitary)
    (doctrine : considers teacher ∧ communicates teacher) :
    (∃ a, considers a ∧ communicates a) ∧ ¬ (∀ a, considers a → communicates a) := the_decretals_case_of_teaching_can_combine_contemplation_and_communication considers communicates solitary teacher silence doctrine

/-- II-II.188.6, arg. 2. The gloss on Hebrews 12 commends the charity of martyrs. Aquinas distinguishes the purpose for which a community exists from the witness an individual member can bear in a particular circumstance. The moral office and the personal act are different subjects. -/
theorem the_merit_of_a_martyr_in_a_particular_case_does_not_fix_the_common_end_of_an_entire_institution
    {P : Type}
    (member witness : P → Prop)
    (one another : P)
    (exceptional : member one ∧ witness one)
    (ordinaryCase : member another ∧ ¬ witness another) :
    (∃ p, member p ∧ witness p) ∧ ¬ (∀ p, member p → witness p) := ⟨⟨_,exceptional⟩,fun all => ordinaryCase.2 (all _ ordinaryCase.1)⟩

/-- II-II.188.6, ad 2. A person in an active community can receive the merit of such witness. Its occurrence does not make every member or every work of the institution an instance of martyrdom. -/
theorem the_possible_personal_merit_of_a_witness_does_not_make_that_act_the_universal_description_of_the_communitys_work
    {P : Type}
    (member witness : P → Prop)
    (one another : P)
    (exceptional : member one ∧ witness one)
    (ordinaryCase : member another ∧ ¬ witness another) :
    (∃ p, member p ∧ witness p) ∧ ¬ (∀ p, member p → witness p) := the_merit_of_a_martyr_in_a_particular_case_does_not_fix_the_common_end_of_an_entire_institution member witness one another exceptional ordinaryCase

/-- II-II.188.6, arg. 3. The objection measures a rule by strictness. Aquinas invokes Antony on discretion and Isaiah 58 on the end of a fast. Comparing exercises for one end requires a further comparison of suitability to that end. -/
theorem greater_severity_alone_does_not_establish_a_better_proportion_of_an_exercise_to_its_end
    {A : Type}
    (stricter fitter : A → A → Prop)
    (first second : A)
    (severity : stricter first second)
    (proportion : ¬ fitter first second) :
    ¬ (∀ a d, stricter a d → fitter a d) := fun all => proportion (all _ _ severity)

/-- II-II.188.6, ad 3. The proof represents two exercises ordered in opposite directions by two distinct comparisons. It isolates the mistake of inferring a ranking by suitability merely from the ranking by strictness. -/
theorem antonys_criterion_of_discernment_calls_for_a_comparison_of_fitness_to_the_end_in_addition_to_strictness
    {A : Type}
    (stricter fitter : A → A → Prop)
    (first second : A)
    (severity : stricter first second)
    (proportion : ¬ fitter first second) :
    ¬ (∀ a d, stricter a d → fitter a d) := greater_severity_alone_does_not_establish_a_better_proportion_of_an_exercise_to_its_end stricter fitter first second severity proportion

/-- II-II.188.6, s. c.. Aquinas again invokes Luke 10. The prior result on Luke and Augustine supplies the comparative measure of permanence. Applying its first conclusion explicitly retrieves a ranking used here without comparing it to the distinct work of communicating contemplated truth.. -/
theorem the_earlier_comparison_of_the_sisters_supplies_the_permanence_measure_for_marys_part
:
    Aquinas.TheTwoSistersTheMeasureOfMeritAndTheOrderOfLearningDisputed.greaterByPermanence .hearing .hospitality :=
  Aquinas.TheTwoSistersTheMeasureOfMeritAndTheOrderOfLearningDisputed.marys_good_part_can_be_ranked_by_its_permanence_while_the_goodness_of_both_parts_alone_gives_no_strict_order.1

/-- II-II.188.7, arg. 1. Matthew 19 addresses what the individual possesses. The earlier result on Acts supplies a good distributed by need and held in common where the individual has no private title. This limits a general inference from the command to sell. -/
theorem the_command_to_sell_ones_goods_does_not_eliminate_the_possibility_of_a_common_fund_distributed_by_need
    {G : Type}
    (common owned byNeed : G → Prop)
    (fund : G)
    (community : common fund)
    (distribution : byNeed fund)
    (title : ¬ owned fund) :
    ∃ g, common g ∧ byNeed g ∧ ¬ owned g := Aquinas.ReligiousCommunitiesAndEnds.renunciation_of_private_ownership_can_coexist_with_goods_held_for_common_needs common owned byNeed fund community distribution title

/-- II-II.188.7, ad 1. Aquinas’s analogy with a physician concerns the proportion of an instrument to its end. A quantity can increase beyond what has been judged suitable. The point here is a mathematical counterexample to the universal rule, without specifying any treatment. -/
theorem a_greater_degree_of_an_instrumental_practice_does_not_necessarily_make_it_better_for_a_particular_end
    (level : Nat → Nat)
    (target first higher : Nat)
    (position : level first = target)
    (larger : target < level higher) :
    level first = target ∧ level higher ≠ target := ⟨position, Nat.ne_of_gt larger⟩

/-- II-II.188.7, arg. 2. The objection reads Matthew 6 as forbidding all retention of supplies for tomorrow. Augustine observes that persons withdrawn for extended prayer depend on provisions over that interval. Antony warns about undertakings that cannot be completed. Those examples qualify the reading of anxiety. -/
theorem ordinary_provision_for_a_later_day_can_serve_prayer_without_the_anxiety_forbidden_in_matthew
    {A : Type}
    (reserved necessaryForInterval anxious : A → Prop)
    (stores : A)
    (future : reserved stores)
    (retreat : necessaryForInterval stores)
    (prudence : ∀ a, necessaryForInterval a → ¬ anxious a) :
    reserved stores ∧ ¬ (∀ a, reserved a → anxious a) := ⟨future,fun all => prudence _ retreat (all _ future)⟩

/-- II-II.188.7, ad 2. A reserve necessary for a determinate interval of prayer provides a counterexample to identifying all provision with disordered anxiety. The result leaves Aquinas’s cautions about excess in place. -/
theorem provision_for_a_period_of_prayer_exposes_the_overbreadth_of_identifying_every_reserve_with_disordered_care
    {A : Type}
    (reserved necessaryForInterval anxious : A → Prop)
    (stores : A)
    (future : reserved stores)
    (retreat : necessaryForInterval stores)
    (prudence : ∀ a, necessaryForInterval a → ¬ anxious a) :
    reserved stores ∧ ¬ (∀ a, reserved a → anxious a) := ordinary_provision_for_a_later_day_can_serve_prayer_without_the_anxiety_forbidden_in_matthew reserved necessaryForInterval anxious stores future retreat prudence

/-- II-II.188.7, arg. 3. Jerome objects to personal poverty in a wealthy monastery where the members enjoy excess in common. Aquinas distinguishes a stock adequate for shared subsistence. To apply the objection, it matters how the common property is used. -/
theorem jeromes_warning_about_a_rich_community_does_not_apply_on_the_same_ground_to_a_common_store_of_necessities
    {G : Type}
    (common excessive abused underWarning : G → Prop)
    (necessities : G)
    (store : common necessities)
    (modest : ¬ excessive necessities ∧ ¬ abused necessities)
    (grounds : ∀ g, underWarning g → excessive g ∨ abused g) :
    common necessities ∧ ¬ underWarning necessities := ⟨store,fun h => (grounds _ h).elim modest.1 modest.2⟩

/-- II-II.188.7, ad 3. Distributing moderate resources to meet needs differs from treating collective abundance as an avenue for personal excess. The proof separates a necessary common good from the grounds of the cited warning. -/
theorem moderate_resources_for_the_needs_of_all_fall_outside_the_objection_to_individuals_enjoying_collective_excess
    {G : Type}
    (common excessive abused underWarning : G → Prop)
    (necessities : G)
    (store : common necessities)
    (modest : ¬ excessive necessities ∧ ¬ abused necessities)
    (grounds : ∀ g, underWarning g → excessive g ∨ abused g) :
    common necessities ∧ ¬ underWarning necessities := jeromes_warning_about_a_rich_community_does_not_apply_on_the_same_ground_to_a_common_store_of_necessities common excessive abused underWarning necessities store modest grounds

/-- II-II.188.7, arg. 4. Gregory’s Dialogues reports Isaac’s refusal of possessions. Aquinas reads that refusal in light of Isaac’s concern about accumulation. His reasoning concerns what may be inferred from the report, not proof that Isaac received a specified commodity. -/
theorem isaacs_refusal_of_possessions_for_fear_of_excess_is_not_a_refusal_of_every_provision_for_necessity
    {G : Type}
    (receivedOffer recordedRefusal : G → Prop)
    (estate necessities : G)
    (offer : receivedOffer estate)
    (refusal : recordedRefusal estate)
    (sourceLimit : ¬ recordedRefusal necessities) :
    (∃ g, receivedOffer g ∧ recordedRefusal g) ∧ ¬ (∀ g, recordedRefusal g) := ⟨⟨_,offer,refusal⟩,fun all => sourceLimit (all _)⟩

/-- II-II.188.7, ad 4. The reply distinguishes what is recorded as refused from goods not recorded as refused. Lack of a report of refusal does not establish an actual acceptance. -/
theorem the_scope_of_gregorys_report_does_not_supply_a_universal_statement_about_what_isaac_declined
    {G : Type}
    (receivedOffer recordedRefusal : G → Prop)
    (estate necessities : G)
    (offer : receivedOffer estate)
    (refusal : recordedRefusal estate)
    (sourceLimit : ¬ recordedRefusal necessities) :
    (∃ g, receivedOffer g ∧ recordedRefusal g) ∧ ¬ (∀ g, recordedRefusal g) := isaacs_refusal_of_possessions_for_fear_of_excess_is_not_a_refusal_of_every_provision_for_necessity receivedOffer recordedRefusal estate necessities offer refusal sourceLimit

/-- II-II.188.7, arg. 5. Jerome argues from the sending of the disciples. Aquinas compares bread and money via Aristotle’s distinction of natural and artificial wealth. A categorical reading about all communal resources also needs to identify what goes on a journey with what is retained for common use. -/
theorem a_prohibition_on_what_travelers_carry_does_not_itself_exclude_reserves_held_by_the_community
    {G : Type}
    (carried stored forbiddenForJourney : G → Prop)
    (provision : G)
    (common : stored provision)
    (remains : ¬ carried provision)
    (scope : ∀ g, forbiddenForJourney g → carried g) :
    stored provision ∧ ¬ forbiddenForJourney provision := ⟨common,fun h => remains (scope _ h)⟩

/-- II-II.188.7, ad 5. Aquinas preserves a restriction in the setting of the mission. The common provision for another occasion falls outside its quantified domain. His comparison of bread and money blocks an inference based only on the medium of support. -/
theorem the_scope_of_the_disciples_travel_instruction_distinguishes_common_storage_from_what_is_carried
    {G : Type}
    (carried stored forbiddenForJourney : G → Prop)
    (provision : G)
    (common : stored provision)
    (remains : ¬ carried provision)
    (scope : ∀ g, forbiddenForJourney g → carried g) :
    stored provision ∧ ¬ forbiddenForJourney provision := a_prohibition_on_what_travelers_carry_does_not_itself_exclude_reserves_held_by_the_community carried stored forbiddenForJourney provision common remains scope

/-- II-II.188.7, s. c.. Aquinas cites a text transmitted under Prosper’s name through Gratian. Julianus Pomerius, De vita contemplativa II.9, describes Paulinus selling his own estates and later faithfully administering church resources as bishop. The example supplies the distinction between ownership and stewardship underlying the rule quoted in the Summa. -/
theorem paulinuss_renunciation_of_his_estates_and_subsequent_administration_of_church_goods_distinguish_two_titles
    {P G : Type}
    (relinquished administers owns : P → G → Prop)
    (paulinus : P)
    (estates commonFund : G)
    (priorGift : relinquished paulinus estates)
    (episcopalCharge : administers paulinus commonFund)
    (churchTitle : ¬ owns paulinus commonFund) :
    (∃ g, relinquished paulinus g) ∧ (∃ g, administers paulinus g ∧ ¬ owns paulinus g) ∧ ¬ (∀ g, administers paulinus g → owns paulinus g) := ⟨⟨_,priorGift⟩,⟨_,episcopalCharge,churchTitle⟩,fun all => churchTitle (all _ episcopalCharge)⟩

/-- II-II.188.8, arg. 1. Ecclesiastes 4 prefers two for the assistance one gives another. The reply construes this comparison in terms of a needed aid. A person who has undergone training may no longer stand in the same need. -/
theorem the_help_offered_by_a_companion_can_be_needed_during_training_and_already_possessed_afterward
    {P : Type}
    (needsHelp benefitsFromHelp mature : P → Prop)
    (beginner trained : P)
    (formation : needsHelp beginner)
    (benefit : ∀ p, needsHelp p → benefitsFromHelp p)
    (maturity : mature trained ∧ ¬ needsHelp trained) :
    benefitsFromHelp beginner ∧ mature trained ∧ ¬ (∀ p, needsHelp p) := ⟨benefit _ formation,maturity.1,fun all => maturity.2 (all _)⟩

/-- II-II.188.8, ad 1. The scope is the specified assistance to lift or sustain a learner. The proof distinguishes needing that help from the continued good of friendship or charity. -/
theorem solomons_argument_from_mutual_assistance_retains_its_force_for_a_person_who_needs_that_assistance
    {P : Type}
    (needsHelp benefitsFromHelp mature : P → Prop)
    (beginner trained : P)
    (formation : needsHelp beginner)
    (benefit : ∀ p, needsHelp p → benefitsFromHelp p)
    (maturity : mature trained ∧ ¬ needsHelp trained) :
    benefitsFromHelp beginner ∧ mature trained ∧ ¬ (∀ p, needsHelp p) := the_help_offered_by_a_companion_can_be_needed_during_training_and_already_possessed_afterward needsHelp benefitsFromHelp mature beginner trained formation benefit maturity

/-- II-II.188.8, arg. 2. Matthew 18 promises Christ’s presence among those gathered in his name. First John 4 speaks of indwelling in one who remains in charity. The first statement cannot be used to deny the latter in a solitary person. -/
theorem matthews_promise_to_the_gathered_and_johns_promise_of_indwelling_can_hold_together
    {P : Type}
    (gathered charity present : P → Prop)
    (member hermit : P)
    (assembly : gathered member)
    (love : charity hermit)
    (matthew : ∀ p, gathered p → present p)
    (john : ∀ p, charity p → present p) :
    present member ∧ present hermit := ⟨matthew _ assembly,john _ love⟩

/-- II-II.188.8, ad 2. The reply distinguishes fellowship in love of neighbor and the contemplative’s love of God. These yield two cases of the presence invoked in the objection. -/
theorem divine_indwelling_in_the_solitary_person_in_charity_is_compatible_with_the_promise_in_matthew_to_those_gathered
    {P : Type}
    (gathered charity present : P → Prop)
    (member hermit : P)
    (assembly : gathered member)
    (love : charity hermit)
    (matthew : ∀ p, gathered p → present p)
    (john : ∀ p, charity p → present p) :
    present member ∧ present hermit := matthews_promise_to_the_gathered_and_johns_promise_of_indwelling_can_hold_together gathered charity present member hermit assembly love matthew john

/-- II-II.188.8, arg. 3. The objector invokes Jerome’s counsel to Rusticus about the risk of pride in solitude. Aquinas distinguishes the learner needing current direction from the trained person retaining obedience as a disposition. A present act and preparedness for it have distinct conditions. -/
theorem readiness_to_obey_can_persist_when_an_actual_training_command_is_absent
    {P : Type}
    (ready obeyingNow mature : P → Prop)
    (hermit : P)
    (habit : ready hermit)
    (occasion : ¬ obeyingNow hermit)
    (formation : mature hermit) :
    mature hermit ∧ ¬ (∀ p, ready p → obeyingNow p) := ⟨formation,fun all => occasion (all _ habit)⟩

/-- II-II.188.8, ad 3. The claim concerns a particular mature person as Aquinas describes one. It does not remove church authority over a hermit, which was addressed separately in the question on obedience. -/
theorem the_readiness_of_the_trained_person_is_distinct_from_the_learner_currently_exercising_obedience
    {P : Type}
    (ready obeyingNow mature : P → Prop)
    (hermit : P)
    (habit : ready hermit)
    (occasion : ¬ obeyingNow hermit)
    (formation : mature hermit) :
    mature hermit ∧ ¬ (∀ p, ready p → obeyingNow p) := readiness_to_obey_can_persist_when_an_actual_training_command_is_absent ready obeyingNow mature hermit habit occasion formation

/-- II-II.188.8, arg. 4. The objection identifies withdrawing from public notice with making no contribution. Aquinas assigns placing the lamp to a superior. He also cites Augustine on a solitary person’s contribution through prayer and example. A public appointment and benefit to others are separate. -/
theorem the_lamp_image_in_luke_does_not_assign_the_power_to_confer_a_public_office_to_the_person_who_might_hold_it
    {P : Type}
    (prays benefits appointed : P → Prop)
    (hermit : P)
    (prayer : prays hermit)
    (augustine : ∀ p, prays p → benefits p)
    (quiet : ¬ appointed hermit) :
    benefits hermit ∧ ¬ (∀ p, benefits p → appointed p) := ⟨augustine _ prayer,fun all => quiet (all _ (augustine _ prayer))⟩

/-- II-II.188.8, ad 4. A person can benefit others without being the authority who appoints a public teacher and without presently receiving that commission. This leaves the question of how superiors judge assignments open. -/
theorem augustines_account_of_prayer_gives_a_form_of_service_that_does_not_require_holding_a_public_teaching_office
    {P : Type}
    (prays benefits appointed : P → Prop)
    (hermit : P)
    (prayer : prays hermit)
    (augustine : ∀ p, prays p → benefits p)
    (quiet : ¬ appointed hermit) :
    benefits hermit ∧ ¬ (∀ p, benefits p → appointed p) := the_lamp_image_in_luke_does_not_assign_the_power_to_confer_a_public_office_to_the_person_who_might_hold_it prays benefits appointed hermit prayer augustine quiet

/-- II-II.188.8, arg. 5. Politics I describes human beings as naturally social. Aquinas distinguishes alienation caused by hostility from solitude wholly directed to contemplation. The common external condition does not identify these motives. -/
theorem the_external_condition_of_being_alone_can_have_opposite_explanations_in_the_reading_of_aristotle
    {P : Type}
    (alone hostile contemplative : P → Prop)
    (misanthrope hermit : P)
    (first : alone misanthrope ∧ hostile misanthrope)
    (second : alone hermit ∧ contemplative hermit ∧ ¬ hostile hermit) :
    (∃ p, alone p ∧ hostile p) ∧ (∃ p, alone p ∧ contemplative p) ∧ ¬ (∀ p, alone p → hostile p) := ⟨⟨_,first⟩,⟨_,second.1,second.2.1⟩,fun all => second.2.2 (all _ second.1)⟩

/-- II-II.188.8, ad 5. Aquinas reads Aristotle’s contrast between a beast and a god as one between antisocial ferocity and a life humanly described as divine. The formal witness concerns different explanations for living apart. -/
theorem aristotles_exception_for_a_life_above_ordinary_society_is_distinct_from_the_rejection_of_others_through_hostility
    {P : Type}
    (alone hostile contemplative : P → Prop)
    (misanthrope hermit : P)
    (first : alone misanthrope ∧ hostile misanthrope)
    (second : alone hermit ∧ contemplative hermit ∧ ¬ hostile hermit) :
    (∃ p, alone p ∧ hostile p) ∧ (∃ p, alone p ∧ contemplative p) ∧ ¬ (∀ p, alone p → hostile p) := the_external_condition_of_being_alone_can_have_opposite_explanations_in_the_reading_of_aristotle alone hostile contemplative misanthrope hermit first second

/-- II-II.188.8, s. c.. In De opere monachorum Augustine describes persons given to sustained prayer apart from others. His praise applies to solitude under that description. A solitary person lacking the described intention would not enter into the comparison on the cited grounds. -/
theorem augustines_praise_is_attached_to_intensity_of_prayer_in_the_solitary_people_he_describes
    {P : Type}
    (solitary intent praisedAsHere : P → Prop)
    (contemplative other : P)
    (augustine : solitary contemplative ∧ intent contemplative)
    (contrastingCase : solitary other ∧ ¬ intent other)
    (scope : ∀ p, praisedAsHere p ↔ solitary p ∧ intent p) :
    praisedAsHere contemplative ∧ ¬ praisedAsHere other := ⟨(scope _).2 augustine,fun h => contrastingCase.2 ((scope _).1 h).2⟩

end Aquinas.StudyTheCommunicationOfTruthCommonPossessionsAndSolitudeDisputed
