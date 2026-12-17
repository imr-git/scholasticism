import Scholasticism.Aquinas.EnactedFiguresAndTheSignsOfRising
import Scholasticism.Aquinas.SharedSightAndTheBodyThroughWhichAMessengerAppears

namespace Aquinas.Prima

/-- ST I. 51.3, arg. 1 What would make the appearance deceptive. -/
theorem a_truthful_messengers_visible_performance_proves_life_if_the_performance_asserts_literally_that_its_body_lives
    (Kind : Type)
    (sign : Kind)
    (appearsAlive assertsLife lives : Kind → Prop)
    (appearance : appearsAlive sign)
    (literalUse : ∀ x, appearsAlive x → assertsLife x)
    (truthfulness : ∀ x, assertsLife x → lives x)
    : assertsLife sign ∧ lives sign := by
  have h := literalUse _ appearance
  exact ⟨h,truthfulness _ h⟩

/-- ST I. 51.3, arg. 2 The functions attributed to visible organs. -/
theorem the_nonredundancy_of_eyes_and_nostrils_implies_sensation_only_if_sensing_is_the_only_available_purpose
    (Kind : Type)
    (eyes nostrils : Kind)
    (formed purposeful senses : Kind → Prop)
    (organs : formed eyes ∧ formed nostrils)
    (noWaste : ∀ organ, formed organ → purposeful organ)
    (exclusive : ∀ organ, purposeful organ → senses organ)
    : senses eyes ∧ senses nostrils := by
  exact ⟨exclusive _ (noWaste _ organs.1),exclusive _ (noWaste _ organs.2)⟩

/-- ST I. 51.3, arg. 3 Walking with Abraham and knowing the routes to Media. -/
theorem the_travels_reported_in_genesis_and_tobit_support_vital_walking_if_both_scenes_involve_a_mover_informing_the_body
    (Kind : Type)
    (mamre media : Kind)
    (travels internal livingMotion : Kind → Prop)
    (narratives : travels mamre ∧ travels media)
    (reading : ∀ x, travels x → internal x)
    (vital : ∀ x, travels x → internal x → livingMotion x)
    : livingMotion mamre ∧ livingMotion media := by
  exact ⟨vital _ narratives.1 (reading _ narratives.1),vital _ narratives.2 (reading _ narratives.2)⟩

/-- ST I. 51.3, arg. 4 Voice in the biological definition. -/
theorem attributing_aristotles_animal_voice_to_every_scriptural_report_of_angelic_speech_would_imply_an_animate_bodily_organ
    (Kind : Type)
    (announcement : Kind)
    (narratedSpeaking biologicalVoice animateOrgan : Kind → Prop)
    (witness : narratedSpeaking announcement)
    (interpretation : ∀ s, narratedSpeaking s → biologicalVoice s)
    (definition : ∀ s, biologicalVoice s → animateOrgan s)
    : biologicalVoice announcement ∧ (∃ s, animateOrgan s) := by
  have h := interpretation _ witness
  exact ⟨h,⟨announcement,definition _ h⟩⟩

/-- ST I. 51.3, arg. 5 Two scriptural reports of a meal. -/
theorem transferring_the_sign_from_christs_meal_to_the_visitors_at_mamre_requires_the_same_sense_of_eating_in_both
    (Kind : Type)
    (risen visitors : Kind)
    (reportedMeal nutritive alive : Kind → Prop)
    (luke : reportedMeal risen)
    (genesis : reportedMeal visitors)
    (commonSense : ∀ x, reportedMeal x → nutritive x)
    (animalAct : ∀ x, nutritive x → alive x)
    : alive risen ∧ alive visitors := by
  exact ⟨animalAct _ (commonSense _ luke),animalAct _ (commonSense _ genesis)⟩

/-- ST I. 51.3, arg. 6 The two identifications required by Genesis 6. -/
theorem a_birth_in_genesis_would_establish_an_angelic_vital_act_if_the_sons_of_god_were_angels_and_were_the_generative_subjects
    (Kind : Type)
    (father : Kind)
    (sonOfGod angel generates exercisesLife : Kind → Prop)
    (text : sonOfGod father ∧ generates father)
    (referent : ∀ x, sonOfGod x → angel x)
    (act : ∀ x, generates x → exercisesLife x)
    : ∃ x, angel x ∧ exercisesLife x := by
  exact ⟨father,referent _ text.1,act _ text.2⟩

/-- ST I. 51.3, s. c. Whose operation is at issue. -/
theorem the_denial_of_life_to_the_assumed_body_excludes_proper_vital_operations_of_that_body
    (Kind : Type)
    (body messenger : Kind)
    (alive actsVitally : Kind → Prop)
    (lifeless : ¬ alive body)
    (spirit : alive messenger)
    (proper : ∀ x, actsVitally x → alive x)
    : body ≠ messenger ∧ ¬ actsVitally body := by
  exact ⟨fun e => lifeless (e ▸ spirit),fun h => lifeless (proper _ h)⟩

/-- ST I. 51.3, co. The subject of perception. -/
theorem aristotles_rule_about_act_and_potency_applied_to_an_assumed_body_excludes_its_exercise_of_sense
    (Kind : Type)
    (body : Kind)
    (sensed senses sensoryPower : Kind → Prop)
    (manifest : sensed body)
    (noPower : ¬ sensoryPower body)
    (actPotency : ∀ x, senses x → sensoryPower x)
    : (sensed body ∧ ¬ senses body) ∧ ¬ (∀ x, sensed x → senses x) := by
  have no := fun h => noPower (actPotency _ h)
  exact ⟨⟨manifest,no⟩,fun all => no (all _ manifest)⟩

/-- ST I. 51.3, co. What is common to living and nonliving actions. -/
theorem real_displacement_and_real_sound_can_occur_in_the_absence_of_organic_walking_and_speech
    (Kind : Type)
    (body : Kind)
    (sound moves alive voices walks : Kind → Prop)
    (heard : sound body)
    (displaced : moves body)
    (lifeless : ¬ alive body)
    (speech : ∀ x, voices x → alive x)
    (locomotive : ∀ x, walks x → alive x)
    : (sound body ∧ moves body) ∧ (¬ voices body ∧ ¬ walks body) := by
  have h := bodily_motion_without_a_vital_operation Kind body sound alive voices heard lifeless speech
  exact ⟨⟨h.1,displaced⟩,h.2,fun w => lifeless (locomotive _ w)⟩

/-- ST I. 51.3, ad 1 What the sign says and what it shows. -/
theorem a_bodily_figure_can_truthfully_designate_an_intellectual_operation_without_asserting_that_the_figure_is_a_living_human
    (Kind : Type)
    (likeness human : Kind)
    (pointsToMessenger pointsToHuman assertsHuman fulfilled : Kind → Prop)
    (figure : pointsToMessenger likeness ∧ ¬ assertsHuman likeness)
    (signified : ∀ x, pointsToMessenger x → fulfilled x)
    (naturalReading : pointsToHuman human ∧ ¬ pointsToMessenger human)
    : (fulfilled likeness ∧ ¬ assertsHuman likeness) ∧ (likeness ≠ human ∧ ¬ (∀ x, fulfilled x → assertsHuman x)) := by
  have h := signified _ figure.1
  exact ⟨⟨h,figure.2⟩,fun e => naturalReading.2 (e ▸ figure.1),fun all => figure.2 (all _ h)⟩

/-- ST I. 51.3, ad 2 Eyes and nostrils in the Celestial Hierarchy. -/
theorem the_eye_and_nostrils_of_an_angelic_figure_can_have_different_significations_without_either_being_an_organ_of_sensation
    (Person Kind : Type)
    (eyes nostrils : Person)
    (knowledge discernment : Kind)
    (signifies : Person → Kind → Prop)
    (senses hasPurpose : Person → Prop)
    (pairs : signifies eyes knowledge ∧ signifies nostrils discernment)
    (spiritual : ∀ x k, signifies x k → hasPurpose x)
    (lifeless : ¬ senses eyes ∧ ¬ senses nostrils)
    : ((hasPurpose eyes ∧ ¬ senses eyes) ∧ (hasPurpose nostrils ∧ ¬ senses nostrils)) ∧ ¬ (∀ x, hasPurpose x → senses x) := by
  have p := spiritual _ _ pairs.1
  exact ⟨⟨⟨p,lifeless.1⟩,spiritual _ _ pairs.2,lifeless.2⟩,fun all => lifeless.1 (all _ p)⟩

/-- ST I. 51.3, ad 3 Local accompaniment and unlimited presence. -/
theorem a_messenger_whose_presence_follows_one_moving_body_changes_place_by_accident_while_an_omnipresent_agent_need_not
    (Person Kind : Type)
    (angel god : Person)
    (start finish : Kind)
    (here there : Person → Kind → Prop)
    (localStart : here angel start ∧ ¬ there angel start)
    (localEnd : there angel finish ∧ ¬ here angel finish)
    (ubiquitous : ∀ t, here god t ∧ there god t)
    : (start ≠ finish ∧ angel ≠ god) ∧ ((here angel start ∧ ¬ here angel finish) ∧ (here god start ∧ here god finish)) := by
  exact ⟨⟨fun e => localStart.2 (e ▸ localEnd.1),fun e => localStart.2 (e ▸ (ubiquitous start).2)⟩,⟨localStart.1,localEnd.2⟩,(ubiquitous start).1,(ubiquitous finish).1⟩

/-- ST I. 51.3, ad 3 The eastern site and the turning sphere. -/
theorem rotation_of_a_marked_part_does_not_carry_a_power_indexed_to_the_same_site_at_each_stage
    (Person Kind : Type)
    (initial later : Person)
    (east west : Kind)
    (movingPart operativeSite : Person → Kind)
    (rotation : movingPart initial = east ∧ movingPart later = west)
    (fixedSite : ∀ t, operativeSite t = east)
    (directions : east ≠ west)
    : (movingPart initial = operativeSite initial ∧ movingPart later ≠ operativeSite later) ∧ initial ≠ later := by
  have n : movingPart later ≠ operativeSite later := fun e => directions ((fixedSite later).symm.trans (e.symm.trans rotation.2))
  exact ⟨⟨rotation.1.trans (fixedSite initial).symm,n⟩,fun e => n (e ▸ (rotation.1.trans (fixedSite initial).symm))⟩

/-- ST I. 51.3, ad 4 The source of the produced sound. -/
theorem a_sound_like_a_human_voice_can_communicate_a_message_without_being_animal_voice_in_aristotles_sense
    (Kind : Type)
    (sign : Kind)
    (audible intelligible animated voice : Kind → Prop)
    (hearing : audible sign ∧ intelligible sign)
    (instrument : ¬ animated sign)
    (voiceRule : ∀ x, voice x → animated x)
    : (audible sign ∧ intelligible sign ∧ ¬ voice sign) ∧ ¬ (∀ x, audible x → intelligible x → voice x) := by
  have no := fun v => instrument (voiceRule _ v)
  exact ⟨⟨hearing.1,hearing.2,no⟩,fun all => no (all _ hearing.1 hearing.2)⟩

/-- ST I. 51.3, ad 5 A bodily capacity present in one meal. -/
theorem actual_assimilation_of_the_food_and_capacity_for_nourishment_make_different_contributions_to_aquinass_two_meals
    (Kind : Type)
    (christ angel : Kind)
    (received capable assimilated ate needsFood : Kind → Prop)
    (receivedBoth : received christ ∧ received angel)
    (capacity : capable christ ∧ ¬ capable angel)
    (noConversion : ¬ assimilated christ ∧ ¬ assimilated angel)
    (criterion : ∀ x, ate x ↔ received x ∧ capable x)
    (glory : ¬ needsFood christ)
    : ((ate christ ∧ ¬ assimilated christ) ∧ (¬ ate angel ∧ ¬ assimilated angel)) ∧ ((capable christ ∧ ¬ needsFood christ) ∧ angel ≠ christ) := by
  have c := (criterion christ).2 ⟨receivedBoth.1,capacity.1⟩
  have a : ¬ ate angel := fun h => capacity.2 ((criterion _).1 h).2
  have distinction := Aquinas.EnactedFiguresAndTheSignsOfRising.christs_ability_to_eat_and_his_freedom_from_need_are_consistent_with_the_difference_between_his_meal_and_the_angels christ angel ate needsFood capable c (fun x h => ((criterion x).1 h).2) glory a
  exact ⟨⟨⟨c,noConversion.1⟩,a,noConversion.2⟩,distinction⟩

/-- ST I. 51.3, ad 5 What Augustine leaves open about the visitors. -/
theorem a_real_outward_meal_without_nutritional_need_leaves_open_whether_the_assumed_body_has_its_own_nutritive_power
    (Kind : Type)
    (nutritive figurative : Kind)
    (outward needs hasPower : Kind → Prop)
    (firstReading : outward nutritive ∧ ¬ needs nutritive ∧ hasPower nutritive)
    (secondReading : outward figurative ∧ ¬ needs figurative ∧ ¬ hasPower figurative)
    : (nutritive ≠ figurative ∧ (∃ x, outward x ∧ ¬ needs x ∧ hasPower x)) ∧ ¬ (∀ x, outward x → ¬ needs x → hasPower x) := by
  exact ⟨⟨fun e => secondReading.2.2 (e ▸ firstReading.2.2),⟨nutritive,firstReading⟩⟩,fun all => secondReading.2.2 (all _ secondReading.1 secondReading.2.1)⟩

/-- ST I. 51.3, ad 5 Raphael’s two explanations of apparent eating. -/
theorem the_latin_tobit_ascribes_invisible_food_while_the_greek_calls_the_spectacle_a_vision_and_both_qualify_the_ordinary_meal
    (Kind : Type)
    (latin greek : Kind)
    (qualifiesMeal mentionsInvisibleFood callsVision : Kind → Prop)
    (vulgate : qualifiesMeal latin ∧ mentionsInvisibleFood latin)
    (longGreek : qualifiesMeal greek ∧ callsVision greek ∧ ¬ mentionsInvisibleFood greek)
    : (qualifiesMeal latin ∧ qualifiesMeal greek) ∧ (latin ≠ greek ∧ ¬ (∀ x, qualifiesMeal x → mentionsInvisibleFood x)) := by
  exact ⟨⟨vulgate.1,longGreek.1⟩,fun e => longGreek.2.2 (e ▸ vulgate.2),fun all => longGreek.2.2 (all _ longGreek.1)⟩

/-- ST I. 51.3, ad 6 Testimony and the identity of the biblical actors. -/
theorem reports_about_incubi_do_not_identify_the_sons_of_god_in_genesis_with_holy_angels
    (Kind : Type)
    (sethite reported : Kind)
    (calledSon holyAngel subjectOfReport : Kind → Prop)
    (genesis : calledSon sethite)
    (humanReading : ¬ holyAngel sethite)
    (testimony : subjectOfReport reported)
    (noIdentification : ¬ subjectOfReport sethite)
    : (sethite ≠ reported ∧ ¬ (∀ x, calledSon x → holyAngel x)) ∧ ¬ (∀ x, calledSon x → subjectOfReport x) := by
  exact ⟨⟨fun e => noIdentification (e ▸ testimony),fun all => humanReading (all _ genesis)⟩,fun all => noIdentification (all _ genesis)⟩

/-- ST I. 51.3, ad 6 What the mention of giants can establish. -/
theorem augustines_roman_family_supplies_a_counterexample_to_inferring_nonhuman_parentage_from_great_stature
    (Kind : Type)
    (woman mother father : Kind)
    (tall human : Kind → Prop)
    (parent : Kind → Kind → Prop)
    (womanCase : tall woman)
    (parents : parent mother woman ∧ parent father woman)
    (ordinary : ¬ tall mother ∧ ¬ tall father)
    (humans : human mother ∧ human father)
    : (∃ x, tall x ∧ (∃ y, parent y x ∧ human y ∧ ¬ tall y)) ∧ ¬ (∀ x, tall x → (∀ y, parent y x → tall y)) := by
  exact ⟨⟨woman,womanCase,mother,parents.1,humans.1,ordinary.1⟩,fun all => ordinary.2 (all _ womanCase _ parents.2)⟩

/-- ST I. 51.3, ad 6 A conditional about paternity. -/
theorem the_agent_transferring_a_material_principle_is_distinct_from_its_originator_in_the_supposed_case
    (Person Kind : Type)
    (human intermediary child : Person)
    (seed : Kind)
    (originates carries : Person → Kind → Prop)
    (fromSeed : Person → Kind → Prop)
    (fatherOf : Person → Person → Prop)
    (source : originates human seed)
    (service : carries intermediary seed ∧ ¬ originates intermediary seed)
    (originChild : fromSeed child seed)
    (criterion : ∀ p c s, fromSeed c s → (fatherOf p c ↔ originates p s))
    : (fatherOf human child ∧ ¬ fatherOf intermediary child) ∧ ¬ (∀ p, carries p seed → fatherOf p child) := by
  have h := (criterion human child seed originChild).2 source
  have no := fun f => service.2 ((criterion intermediary child seed originChild).1 f)
  exact ⟨⟨h,no⟩,fun all => no (all _ service.1)⟩

end Aquinas.Prima
