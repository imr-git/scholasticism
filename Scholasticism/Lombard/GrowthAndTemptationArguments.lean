import Scholasticism.Lombard.RibAndImmortalityArguments
namespace Lombard

/-- II.20.1–2. SCTA pl-l2d20c1-d1e114, pl-l2d20c1-d1e118, pl-l2d20c2-d1e108. The two accounts of nonexercise are compatible with the shared capacity Augustine defends. -/
theorem the_unused_power_to_generate_is_compatible_with_either_reason_for_delay {Course : Type}
    (garden : Course)
    (capable used expelled waits : Course → Prop)
    (power : capable garden)
    (reasons : expelled garden ∨ waits garden)
    (ends : ∀ c, expelled c → ¬ used c)
    (delay : ∀ c, waits c → ¬ used c) :
    capable garden ∧ ¬ used garden := by
  refine ⟨power, ?_⟩
  rcases reasons with e | w
  · exact ends garden e
  · exact delay garden w

/-- II.20.4 §§4–7. SCTA pl-l2d20c4-d1e123, pl-l2d20c4-d1e126, pl-l2d20c4-d1e132, pl-l2d20c4-d1e138, pl-l2d20c4-d1e144. A moderate appetite can be satisfied before distress occurs. -/
theorem experience_of_painful_hunger_is_unnecessary_for_a_natural_need_for_food {State : Type}
    (innocence : State)
    (moderate needsFood timely distress : State → Prop)
    (appetite : moderate innocence)
    (need : ∀ s, moderate s → needsFood s)
    (obedience : timely innocence)
    (prevention : ∀ s, timely s → ¬ distress s) :
    needsFood innocence ∧ ¬ (∀ s, needsFood s → distress s) := by
  have food := need innocence appetite
  exact ⟨food, fun rule => prevention innocence obedience (rule innocence food)⟩

/-- II.20.5 §§2–4. SCTA pl-l2d20c5-d1e111, pl-l2d20c5-d1e114, pl-l2d20c5-d1e118. An absence of knowledge in a child is not penal ignorance unless the knowledge is due. -/
theorem ignorance_as_a_penalty_requires_lack_of_knowledge_that_is_due {Subject Truth : Type}
    (child : Subject)
    (lesson : Truth)
    (knows due penal : Subject → Truth → Prop)
    (unlearned : ¬ knows child lesson)
    (development : ¬ due child lesson)
    (privation : ∀ p t, penal p t → due p t ∧ ¬ knows p t) :
    ¬ penal child lesson ∧ ¬ (∀ p t, ¬ knows p t → penal p t) := by
  have innocent : ¬ penal child lesson := fun h => development (privation child lesson h).1
  exact ⟨innocent, fun all => innocent (all child lesson unlearned)⟩

/-- II.21.2–4. SCTA pl-l2d21c2-d1e108, pl-l2d21c3-d1e108, pl-l2d21c4-d1e108, pl-l2d21c4-d1e111. Speech through the serpent does not confer rational authorship on it. -/
theorem the_permitted_instrument_of_a_temptation_need_not_be_its_rational_author {Being : Type}
    (devil serpent : Being)
    (speaksThrough : Being → Being → Prop)
    (rational authors : Being → Prop)
    (instrument : speaksThrough devil serpent)
    (animal : ¬ rational serpent)
    (authorship : ∀ x, authors x → rational x) :
    speaksThrough devil serpent ∧ ¬ authors serpent := by
  exact ⟨instrument, fun h => animal (authorship serpent h)⟩

/-- II.21.6 §§1–3. SCTA pl-l2d21c6-d1e108, pl-l2d21c6-d1e114. External suggestion and unconsented hostile interior suggestion must be distinguished from culpable assent. -/
theorem an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted {Person : Type}
    (hearer : Person)
    (suggested consents guiltyOfAssent : Person → Prop)
    (enemy : suggested hearer)
    (resists : ¬ consents hearer)
    (rule : ∀ p, guiltyOfAssent p → consents p) :
    ¬ guiltyOfAssent hearer ∧ ¬ (∀ p, suggested p → guiltyOfAssent p) := by
  have noGuilt : ¬ guiltyOfAssent hearer := fun h => resists (rule hearer h)
  exact ⟨noGuilt, fun all => noGuilt (all hearer enemy)⟩

/-- II.21.7 §1. SCTA pl-l2d21c7-d1e108. Lombard’s argument on the angel requires both the lack of external help and the inability to restore himself. -/
theorem an_unassisted_fall_without_either_mode_of_recovery_is_irremediable {Being : Type}
    (devil : Being)
    (repaired selfRepair aided : Being → Prop)
    (ways : ∀ x, repaired x → selfRepair x ∨ aided x)
    (powerless : ¬ selfRepair devil)
    (unaided : ¬ aided devil) :
    ¬ repaired devil := by
  intro restored
  exact (ways devil restored).elim powerless unaided

/-- Two goods and one command (II.20, final chapter). SCTA pl-l2d20c6-d1e108. The final paragraph distinguishes the good already given and the one promised on obedience. -/
theorem an_obedient_choice_unites_preservation_of_a_present_good_with_attainment_of_a_promised_good {Good : Type}
    (present future : Good)
    (possessed retained attained : Good → Prop)
    (obeys : Prop)
    (given : possessed present)
    (promised : ¬ possessed future)
    (keeping : obeys → retained present)
    (reward : obeys → attained future) :
    present ≠ future ∧ (obeys → retained present ∧ attained future) := by
  exact ⟨fun h => promised (h ▸ given), fun act => ⟨keeping act, reward act⟩⟩

/-- II.21, pl-l2d21c7-d1e111. Augustine appeals to the continued existence of steadfast angels and to the universal loss of humanity. -/
theorem surviving_angels_and_universal_human_loss_give_different_conditions_for_restoration {Creature : Type}
    (standing : Creature)
    (angel human lost : Creature → Prop)
    (persevered : angel standing ∧ ¬ lost standing)
    (fallenRace : ∀ p, human p → lost p) :
    ¬ (∀ p, angel p → lost p) ∧ ¬ (∃ p, human p ∧ ¬ lost p) := by
  constructor
  · exact fun universal => persevered.2 (universal standing persevered.1)
  · rintro ⟨p, member, survives⟩
    exact survives (fallenRace p member)

/-- II.21 c.5 §4. Lombard traces affirmation, hesitation and denial in the cited voices. SCTA pl-l2d21c5-d1e119. -/
theorem doubting_the_divine_warning_relinquishes_assent_before_explicit_denial {Utterance : Type}
    (warning hesitation denial : Utterance)
    (affirms rejects : Utterance → Prop)
    (divine : affirms warning)
    (doubts : ¬ affirms hesitation)
    (openQuestion : ¬ rejects hesitation)
    (serpent : rejects denial) :
    warning ≠ hesitation ∧ hesitation ≠ denial ∧ (∃ u, ¬ affirms u ∧ ¬ rejects u) := by
  exact ⟨fun same => doubts (same ▸ divine), fun same => openQuestion (same.symm ▸ serpent), ⟨hesitation, doubts, openQuestion⟩⟩

/-- II.20 c.4 §3. Augustine uses an animal counterexample to separate stature from the immediate use of the limbs. SCTA pl-l2d20c4-d1e114. -/
theorem small_newborn_animals_with_immediate_use_of_limbs_defeat_an_inference_from_size_alone {Creature : Type}
    (young : Creature)
    (small walksAtBirth : Creature → Prop)
    (size : small young)
    (motion : walksAtBirth young) :
    (∃ x, small x ∧ walksAtBirth x) ∧ ¬ (∀ x, small x → ¬ walksAtBirth x) := by
  exact ⟨⟨young, size, motion⟩, fun limit => limit young size motion⟩

/-- II.21 c.4. The fuller parallel text distinguishes the hearer’s conjecture from the narrative account of the agent. SCTA pl-l2d21c4-d1e114. -/
theorem the_womans_belief_in_a_created_power_of_speech_does_not_identify_the_serpents_actual_speaker {Cause : Type}
    (createdVoice tempter : Cause)
    (considered actual : Cause → Prop)
    (expectation : considered createdVoice)
    (account : actual tempter)
    (different : createdVoice ≠ tempter)
    (unique : ∀ a b, actual a → actual b → a = b) :
    ¬ actual createdVoice ∧ ¬ (∀ a, considered a → actual a) := by
  have mistaken : ¬ actual createdVoice := fun h => different (unique createdVoice tempter h account)
  exact ⟨mistaken, fun infallible => mistaken (infallible createdVoice expectation)⟩

/-- II.21. Augustine answers how the first pair could speak before being taught by other humans. Divine endowment supplies capacity to speak and the disposition to learn from a teacher if one were present. SCTA pl-l2d21c8-d1e111. -/
theorem the_first_human_speakers_can_learn_without_having_first_learned_from_a_human_teacher {Person : Type}
    (first : Person)
    (hasSpeech canSpeak : Person → Prop)
    (alreadyTaught teacherAvailable canLearn : Person → Prop)
    (created : hasSpeech first)
    (expression : ∀ p, hasSpeech p → canSpeak p)
    (education : ∀ p, hasSpeech p → teacherAvailable p → canLearn p)
    (firstPair : ¬ alreadyTaught first) :
    canSpeak first ∧ (teacherAvailable first → canLearn first) ∧ ¬ (∀ p, canSpeak p → alreadyTaught p) := by
  have utters := expression first created
  exact ⟨utters, education first created, fun rule => firstPair (rule first utters)⟩

/-- II.20. Augustine compares a change after each generation’s work is complete with a common change after the children reach the corresponding state. Both accounts exclude the parents being succeeded because of death. Compare pl-l2d20c3-d1e111 and pl-l2d20c3-d1e116. SCTA pl-l2d20c3-d1e108. -/
theorem translation_by_change_without_death_leaves_successive_and_simultaneous_dates_open
    (parentReady childReady : Nat)
    (parentChange childChange diesParent diesChild : Nat → Prop)
    (maturity : parentReady < childReady)
    (early : parentChange parentReady)
    (waiting : parentChange childReady)
    (children : childChange childReady)
    (parentLife : ∀ n, parentChange n → ¬ diesParent n)
    (childLife : ∀ n, childChange n → ¬ diesChild n) :
    (∃ m n, m < n ∧ parentChange m ∧ childChange n ∧ ¬ diesParent m ∧ ¬ diesChild n) ∧ (∃ n, parentChange n ∧ childChange n ∧ ¬ diesParent n ∧ ¬ diesChild n) := by
  exact ⟨⟨parentReady, childReady, maturity, early, children, parentLife parentReady early, childLife childReady children⟩, ⟨childReady, waiting, children, parentLife childReady waiting, childLife childReady children⟩⟩

/-- II.21. The adversary envies the human prospect of attaining by humble obedience the state from which he fell by pride. The thing envied is a prospective good. SCTA pl-l2d21c1-d1e108. -/
theorem the_good_envied_in_humanity_is_an_attainable_good_even_before_its_attainment {Good : Type}
    (endState : Good)
    (attainable alreadyHeld envied lostByPride : Good → Prop)
    (ascent : attainable endState)
    (prospect : ¬ alreadyHeld endState)
    (fall : lostByPride endState)
    (comparison : ∀ g, lostByPride g → attainable g → envied g) :
    (lostByPride endState ∧ envied endState ∧ ¬ alreadyHeld endState) ∧ ¬ (∀ g, envied g → alreadyHeld g) := by
  have envy := comparison endState fall ascent
  exact ⟨⟨fall, envy, prospect⟩, fun all => prospect (all endState envy)⟩

/-- II.21. The serpent asks a question and hears a qualified warning. Lombard interprets the qualification as his occasion for the subsequent denial, which belongs to the serpent alone. SCTA pl-l2d21c5-d1e108. -/
theorem the_womans_qualified_warning_is_an_occasion_for_the_serpents_denial_without_itself_making_the_denial {Utterance : Type}
    (warning hesitation denial : Utterance)
    (affirms rejects heard givesOccasion : Utterance → Prop)
    (divine : affirms warning)
    (hesitant : ¬ affirms hesitation)
    (undecided : ¬ rejects hesitation)
    (negation : rejects denial)
    (response : heard hesitation)
    (premise : ∀ u, heard u → ¬ affirms u → givesOccasion u) :
    (givesOccasion hesitation ∧ ¬ rejects hesitation) ∧ warning ≠ hesitation ∧ hesitation ≠ denial ∧ ¬ (∀ u, givesOccasion u → rejects u) := by
  have voices := doubting_the_divine_warning_relinquishes_assent_before_explicit_denial warning hesitation denial affirms rejects divine hesitant undecided negation
  have occasion := premise hesitation response hesitant
  exact ⟨⟨occasion, undecided⟩, voices.1, voices.2.1, fun all => undecided (all hesitation occasion)⟩

/-- II.21. Hugh and Lombard distinguish removing the threatened consequence in the speech from offering two rewards. The offers are about the same proposed eating. SCTA pl-l2d21c5-d1e122. -/
theorem the_denial_of_the_threat_and_the_two_promises_concern_three_different_claims_about_one_eating {Act Outcome : Type}
    (eating : Act)
    (death likeness knowledge : Outcome)
    (denied promised : Act → Outcome → Prop)
    (threat : denied eating death)
    (first : promised eating likeness)
    (second : promised eating knowledge)
    (different : likeness ≠ knowledge)
    (contrary : ∀ act item, denied act item → ¬ promised act item) :
    (death ≠ likeness ∧ death ≠ knowledge ∧ likeness ≠ knowledge) ∧ (∃ x y, x ≠ y ∧ promised eating x ∧ promised eating y) ∧ ¬ promised eating death := by
  have withheld := contrary eating death threat
  have one : death ≠ likeness := fun same => withheld (same.symm ▸ first)
  have two : death ≠ knowledge := fun same => withheld (same.symm ▸ second)
  exact ⟨⟨one, two, different⟩, ⟨likeness, knowledge, different, first, second⟩, withheld⟩

/-- II.21. One eating is recommended through appetite for food and two additional prospects. Avarice is extended to a disordered appetite for a possession other than money. SCTA pl-l2d21c5-d1e122. -/
theorem the_three_inducements_at_genesis_do_not_require_three_outward_acts_or_a_monetary_object_for_avarice {Act Object : Type}
    (eating : Act)
    (food rank knowledge : Object)
    (proposed : Act → Object → Prop)
    (gluttonous vainglorious excessiveAcquisition avaricious monetary : Object → Prop)
    (three : proposed eating food ∧ proposed eating rank ∧ proposed eating knowledge)
    (appetite : gluttonous food)
    (glory : vainglorious rank)
    (acquisition : excessiveAcquisition knowledge)
    (wide : ∀ item, excessiveAcquisition item → avaricious item)
    (immaterial : ¬ monetary knowledge) :
    (∃ x, proposed eating x ∧ gluttonous x) ∧ (∃ x, proposed eating x ∧ vainglorious x) ∧ (∃ x, proposed eating x ∧ avaricious x ∧ ¬ monetary x) ∧ ¬ (∀ x, avaricious x → monetary x) := by
  have greed := wide knowledge acquisition
  exact ⟨⟨food, three.1, appetite⟩, ⟨rank, three.2.1, glory⟩, ⟨knowledge, three.2.2, greed, immaterial⟩, fun all => immaterial (all knowledge greed)⟩

/-- II.21. Lombard joins a comparison of the gravity of a fall under a slight inducement with the fittingness of restoration through another when there was an external inducement. SCTA pl-l2d21c7-d1e108. -/
theorem the_lightness_of_the_external_impulse_is_consistent_with_a_fittingness_for_aid_from_another {Person : Type}
    (first other : Person)
    (severity : Person → Nat)
    (slighter : Person → Person → Prop)
    (externallyPrompted fittingAid : Person → Prop)
    (lesser : slighter first other)
    (comparison : ∀ p q, slighter p q → severity q < severity p)
    (occasion : externallyPrompted first)
    (remedy : ∀ p, externallyPrompted p → fittingAid p) :
    (severity other < severity first ∧ fittingAid first) ∧ ¬ (∀ p q, severity q < severity p → ¬ fittingAid p) := by
  have greater := comparison first other lesser
  have fitting := remedy first occasion
  exact ⟨⟨greater, fitting⟩, fun excludes => excludes first other greater fitting⟩

/-- II.21. Augustine distinguishes the continuing loss of the fallen angels from the accession of restored human beings to their society and argues from the promise of angelic equality. SCTA pl-l2d21c7-d1e116. -/
theorem restoration_of_some_humans_can_replenish_the_company_of_angels_without_restoring_the_fallen_angels {Creature : Type}
    (standing restored fallen : Creature)
    (angel human lost repaired joinsCompany : Creature → Prop)
    (faithful : angel standing ∧ ¬ lost standing)
    (humanFall : ∀ x, human x → lost x)
    (recipient : human restored ∧ repaired restored)
    (desertion : angel fallen ∧ lost fallen)
    (sentence : ∀ x, angel x → lost x → ¬ repaired x)
    (promise : ∀ x, human x → repaired x → joinsCompany x) :
    (¬ (∀ x, angel x → lost x) ∧ ¬ (∃ x, human x ∧ ¬ lost x)) ∧ (lost restored ∧ joinsCompany restored ∧ ¬ repaired fallen) ∧ restored ≠ fallen := by
  have populations := surviving_angels_and_universal_human_loss_give_different_conditions_for_restoration standing angel human lost faithful humanFall
  have remains := sentence fallen desertion.1 desertion.2
  have other : restored ≠ fallen := fun same => remains (same ▸ recipient.2)
  exact ⟨populations, ⟨humanFall restored recipient.1, promise restored recipient.1 recipient.2, remains⟩, other⟩

/-- II.20. The objection requires every bodily act of generation to involve a stain. The proposed alternative is ordered and free of the condition the objection requires. SCTA pl-l2d20c1-d1e111. -/
theorem the_objection_to_innocent_generation_requires_that_disorder_accompany_every_possible_exercise_of_the_power {Course : Type}
    (garden : Course)
    (generation ordered disordered stain : Course → Prop)
    (proposed : generation garden ∧ ordered garden)
    (obedience : ∀ c, ordered c → ¬ disordered c)
    (stainRequires : ∀ c, stain c → disordered c) :
    (generation garden ∧ ¬ disordered garden ∧ ¬ stain garden) ∧ ¬ (∀ c, generation c → stain c) := by
  have freedom := obedience garden proposed.2
  have innocence : ¬ stain garden := fun marked => freedom (stainRequires garden marked)
  exact ⟨⟨proposed.1,freedom,innocence⟩,fun objection => innocence (objection garden proposed.1)⟩

/-- II.20. The Master explicitly leaves three hypotheses undecided: rapid growth to full stature and function, immediate function while still small, and gradual acquisition of both. The animal example tests the alleged implication from smallness to functional incapacity. SCTA pl-l2d20c4-d1e111. -/
theorem smallness_at_birth_does_not_choose_between_immediate_function_and_later_development {Course Creature : Type}
    (rapid smallActive gradual : Course)
    (young : Creature)
    (small uses : Creature → Prop)
    (adultSoon functionalSoon : Course → Prop)
    (youngSize : small young)
    (motion : uses young)
    (firstReading : adultSoon rapid ∧ functionalSoon rapid)
    (secondReading : ¬ adultSoon smallActive ∧ functionalSoon smallActive)
    (thirdReading : ¬ adultSoon gradual ∧ ¬ functionalSoon gradual) :
    (rapid ≠ smallActive ∧ smallActive ≠ gradual ∧ rapid ≠ gradual) ∧ ¬ (∀ c, ¬ adultSoon c → ¬ functionalSoon c) ∧ ¬ (∀ x, small x → ¬ uses x) := by
  have animal := small_newborn_animals_with_immediate_use_of_limbs_defeat_an_inference_from_size_alone young small uses youngSize motion
  exact ⟨⟨fun same => secondReading.1 (same ▸ firstReading.1),fun same => thirdReading.2 (same ▸ secondReading.2),fun same => thirdReading.1 (same ▸ firstReading.1)⟩, fun rule => rule smallActive secondReading.1 secondReading.2,animal.2⟩

/-- II.20. Aquinas reads the Augustinian example of a hungry infant and a breast placed nearby as concerning actions appropriate to the infant’s age. Rectitude of the body with respect to rightly ordered will does not entail immediate capacity for the actions of every age. SCTA pl-l2d20c4-d1e120. -/
theorem an_age_appropriate_action_can_be_available_to_a_newborn_without_unrestricted_use_of_its_limbs {Act : Type}
    (feeding adultTask : Act)
    (fitting ordered feasible : Act → Prop)
    (sustenance : fitting feeding)
    (willing : ∀ x, fitting x → ordered x)
    (rectitude : ∀ x, ordered x → feasible x)
    (laterTask : ¬ feasible adultTask) :
    (feasible feeding ∧ ¬ feasible adultTask) ∧ ¬ fitting adultTask ∧ feeding ≠ adultTask ∧ ¬ (∀ x, feasible x) := by
  have meal := rectitude feeding (willing feeding sustenance)
  exact ⟨⟨meal,laterTask⟩,fun fits => laterTask (rectitude adultTask (willing adultTask fits)),fun same => laterTask (same ▸ meal),fun all => laterTask (all adultTask)⟩

/-- II.20. Hugh’s distinction, adopted by Lombard, measures culpable or penal ignorance by what ought already to be known. An earlier age can possess its appropriate knowledge and later learn more. John 4 provides Hugh with an additional interpretation absent from the Master’s abridgment. SCTA pl-l2d20c5-d1e111. -/
theorem the_earlier_stage_can_lack_a_later_lesson_without_the_obscuration_of_knowledge_due_at_its_own_time {Stage Truth : Type}
    (infant later : Stage)
    (lesson : Truth)
    (knows due penal : Stage → Truth → Prop)
    (newborn : ¬ knows infant lesson)
    (measure : ¬ due infant lesson)
    (laterLearning : knows later lesson)
    (demand : due later lesson)
    (privation : ∀ p t, penal p t → due p t ∧ ¬ knows p t) :
    (¬ penal infant lesson ∧ ¬ penal later lesson) ∧ infant ≠ later ∧ (∃ t, ¬ due infant t ∧ due later t) ∧ ¬ (∀ p t, ¬ knows p t → penal p t) := by
  have early := ignorance_as_a_penalty_requires_lack_of_knowledge_that_is_due infant lesson knows due penal newborn measure privation
  exact ⟨⟨early.1,fun fault => (privation later lesson fault).2 laterLearning⟩,fun same => newborn (same.symm ▸ laterLearning),⟨lesson,measure,demand⟩,early.2⟩

/-- II.20. The present temporal good is received and entrusted to care. A higher good is promised. Hugh distinguishes rational care for the first from testing love of the giver in an additional command, which Lombard places alongside natural discernment. SCTA pl-l2d20c6-d1e108. -/
theorem the_care_of_a_received_good_and_the_obedient_pursuit_of_a_promised_good_have_distinct_objects {Good : Type}
    (present promised : Good)
    (possessed retained attained : Good → Prop)
    (obeys prudentOnly : Prop)
    (gift : possessed present)
    (promise : ¬ possessed promised)
    (care : obeys → retained present)
    (reward : obeys → attained promised)
    (naturalCare : prudentOnly → retained present)
    (limit : prudentOnly → ¬ attained promised) :
    present ≠ promised ∧ (obeys → retained present ∧ attained promised) ∧ (prudentOnly → retained present ∧ ¬ attained promised) ∧ (prudentOnly → ¬ obeys) := by
  have two := an_obedient_choice_unites_preservation_of_a_present_good_with_attainment_of_a_promised_good present promised possessed retained attained obeys gift promise care reward
  exact ⟨two.1,two.2,fun prudent => ⟨naturalCare prudent,limit prudent⟩,fun prudent obedience => limit prudent (two.2 obedience).2⟩

/-- II.21. Hugh I.7.3 expressly quotes Ecclesiastes on two resisting an adversary and the solitude of the first hearer. The historical account gives one contemplated sequence of approaches, with success at the first as a condition of the second. SCTA pl-l2d21c1-d1e108. -/
theorem the_plan_to_approach_the_second_person_through_the_first_requires_more_than_finding_the_first_person_alone {Person : Type}
    (first second : Person)
    (alone initiallyAddressed : Person → Prop)
    (confidenceForLater successAtFirst : Prop)
    (solitude : alone first)
    (attempt : initiallyAddressed first)
    (notYet : ¬ initiallyAddressed second)
    (success : successAtFirst)
    (confidence : successAtFirst → confidenceForLater) :
    (first ≠ second ∧ alone first ∧ initiallyAddressed first ∧ ¬ initiallyAddressed second) ∧ confidenceForLater ∧ ¬ (confidenceForLater → initiallyAddressed second) := by
  have separate : first ≠ second := fun eq => notYet (eq ▸ attempt)
  have later := confidence success
  exact ⟨⟨separate,solitude,attempt,notYet⟩,later,fun all => notYet (all later)⟩

/-- II.21. Hugh and Lombard distinguish asking in order to learn the hearer’s position, the qualified answer, and the direct denial which follows. The answer gives an occasion without yet asserting the denial. SCTA pl-l2d21c5-d1e108. -/
theorem the_question_before_the_denial_distinguishes_learning_the_hearers_stance_from_having_already_obtained_her_assent {Utterance : Type}
    (inquiry warning hesitation denial : Utterance)
    (affirms rejects heard givesOccasion asks : Utterance → Prop)
    (time : Utterance → Nat)
    (divine : affirms warning)
    (uncertain : ¬ affirms hesitation)
    (uncommitted : ¬ rejects hesitation)
    (negation : rejects denial)
    (answer : heard hesitation)
    (occasion : ∀ u, heard u → ¬ affirms u → givesOccasion u)
    (probe : asks inquiry)
    (first : time inquiry < time hesitation)
    (afterReply : time hesitation < time denial) :
    (asks inquiry ∧ time inquiry < time denial ∧ givesOccasion hesitation ∧ ¬ rejects hesitation) ∧ hesitation ≠ denial ∧ ¬ (∀ u, givesOccasion u → rejects u) := by
  have response := the_womans_qualified_warning_is_an_occasion_for_the_serpents_denial_without_itself_making_the_denial warning hesitation denial affirms rejects heard givesOccasion divine uncertain uncommitted negation answer occasion
  exact ⟨⟨probe,Nat.lt_trans first afterReply,response.1⟩,response.2.2.1,response.2.2.2⟩

end Lombard
