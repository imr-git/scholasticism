import Scholasticism.Aquinas.TheMirrorTheDreamerTheInterpreterAndTheSayingOfCaiaphasDisputed
import Scholasticism.Aquinas.WarningsAboutTemptationAndTheJudgmentOfAnAppearance
import Scholasticism.Aquinas.TheHeardWordTheOccasionOfPassionAndTheDirectionOfConsent

namespace Aquinas.Prima

/-- ST I. 111.3, arg. 1 The first cause and the present occasion of an image. -/
theorem an_impression_originating_in_an_actual_sensation_can_recur_when_the_original_object_is_absent
    (Object : Type)
    (absent : Object)
    (previouslySensed imagined present : Object → Prop)
    (origin : previouslySensed absent)
    (dream : imagined absent ∧ ¬ present absent)
    : (previouslySensed absent ∧ imagined absent ∧ ¬ present absent) ∧ ¬ (∀ x, imagined x → present x) := by
  exact ⟨⟨origin,dream⟩,an_image_retained_in_absence_cannot_by_itself_establish_the_presence_of_its_original Object absent imagined present dream⟩

/-- ST I. 111.3, arg. 2 The proposed comparison of forms. -/
theorem activating_a_sensory_trace_and_imparting_a_new_form_to_matter_are_different_operations_even_if_images_have_the_nobler_status
    (Act : Type)
    (activation : Act)
    (movesOrgan reactivates givesNewForm : Act → Prop)
    (present : movesOrgan activation)
    (trace : ∀ a, movesOrgan a → reactivates a)
    (old : ¬ givesNewForm activation)
    : (reactivates activation ∧ ¬ givesNewForm activation) ∧ ¬ (∀ a, reactivates a → givesNewForm a) := by
  have h := trace _ present
  exact ⟨⟨h,old⟩,fun f => old (f _ h)⟩

/-- ST I. 111.3, arg. 3 What another spirit can communicate. -/
theorem pharaoh_receiving_the_images_and_joseph_understanding_their_sense_can_require_two_recipients_for_one_message
    (Person Image : Type)
    (pharaoh joseph : Person)
    (dream : Image)
    (sees interprets : Person → Image → Prop)
    (newImage : Person → Prop)
    (dreamer : sees pharaoh dream)
    (reader : interprets joseph dream)
    (received : ¬ newImage joseph)
    (uncomprehending : ¬ interprets pharaoh dream)
    : (sees pharaoh dream ∧ interprets joseph dream ∧ pharaoh ≠ joseph) ∧ ¬ (∀ p, interprets p dream → newImage p) := by
  have h := Aquinas.TheMirrorTheDreamerTheInterpreterAndTheSayingOfCaiaphasDisputed.augustines_priority_of_understanding_distinguishes_receiving_pharaohs_dream_from_josephs_judgment sees interprets newImage pharaoh joseph dream dreamer reader received
  exact ⟨⟨h.1,reader,fun e => uncomprehending (e ▸ reader)⟩,h.2⟩

/-- ST I. 111.3, arg. 4 Appearance and judgment across waking and sleep. -/
theorem an_apparent_sensible_property_can_be_corrected_and_a_dream_image_can_be_received_without_an_imputable_false_judgment
    (Stage : Type)
    (waking dream : Stage)
    (images judges imputed small accepts corrects : Stage → Prop)
    (awake : images waking ∧ judges waking ∧ small waking)
    (check : corrects waking)
    (discrimination : ∀ t, corrects t → ¬ accepts t)
    (asleep : images dream ∧ ¬ judges dream)
    (criterion : ∀ t, imputed t → judges t)
    : (small waking ∧ ¬ accepts waking ∧ corrects waking) ∧ (images dream ∧ ¬ imputed dream) ∧ ¬ (∀ t, images t → imputed t) := by
  have h := Aquinas.WarningsAboutTemptationAndTheJudgmentOfAnAppearance.an_emotion_colored_appearance_can_be_corrected_while_awake_or_occur_in_sleep_without_an_imputable_judgment waking dream images judges imputed small accepts corrects awake check discrimination asleep criterion
  exact ⟨⟨h.1.1,h.1.2,check⟩,h.2.1,h.2.2.2⟩

/-- ST I. 111.3, s. c. Joseph’s dream instructions in Matthew. -/
theorem the_two_instructions_to_joseph_in_dreams_concern_different_actions_under_one_mode_of_revelation
    (Message Action : Type)
    (marriage flight : Message)
    (takeMary leaveForEgypt : Action)
    (instruction : Message → Action)
    (dream communicated imagined obeyed : Message → Prop)
    (commands : instruction marriage = takeMary ∧ instruction flight = leaveForEgypt)
    (distinct : takeMary ≠ leaveForEgypt)
    (descent : dream marriage ∧ dream flight)
    (message : communicated marriage ∧ communicated flight)
    (response : obeyed marriage ∧ obeyed flight)
    (mode : ∀ m, dream m → imagined m)
    : marriage ≠ flight ∧ (imagined marriage ∧ communicated marriage ∧ obeyed marriage) ∧ (imagined flight ∧ communicated flight ∧ obeyed flight) := by
  have d : marriage ≠ flight := fun h => distinct (commands.1.symm.trans ((congrArg instruction h).trans commands.2))
  exact ⟨d,⟨mode _ descent.1,message.1,response.1⟩,⟨mode _ descent.2,message.2,response.2⟩⟩

/-- ST I. 111.3, co. One retained trace and several causes of its activation. -/
theorem angelic_or_human_causation_of_a_bodily_motion_does_not_change_the_sensory_origin_of_the_trace_reactivated_in_an_image
    (Agent Image : Type)
    (good fallen : Agent)
    (trace : Image)
    (canMove activates : Agent → Image → Prop)
    (bodily originallySensed : Image → Prop)
    (organ : bodily trace)
    (power : canMove good trace ∧ canMove fallen trace)
    (mechanism : ∀ a i, bodily i → canMove a i → activates a i)
    (firstSense : originallySensed trace)
    : originallySensed trace ∧ activates good trace ∧ activates fallen trace := by
  have goodCase := the_angelic_account_of_imagination_works_through_bodily_movement Agent Image good trace canMove activates bodily organ power.1 mechanism
  have fallenCase := the_angelic_account_of_imagination_works_through_bodily_movement Agent Image fallen trace canMove activates bodily organ power.2 mechanism
  exact ⟨firstSense,goodCase,fallenCase⟩

/-- ST I. 111.3, ad 1 Imagination draws on a whole or its parts. -/
theorem a_new_whole_can_be_imagined_by_combining_previously_sensed_parts_even_when_the_whole_was_never_seen
    (Part Figure : Type)
    (first second colour : Part)
    (whole : Figure)
    (sensed : Part → Prop)
    (seenWhole imagined : Figure → Prop)
    (partOf : Part → Figure → Prop)
    (composition : ∀ p, partOf p whole ↔ (p = first ∨ p = second))
    (materials : sensed first ∧ sensed second)
    (novel : ¬ seenWhole whole)
    (combine : ∀ f, (∀ p, partOf p f → sensed p) → imagined f)
    (unavailable : ¬ sensed colour)
    : (imagined whole ∧ ¬ seenWhole whole) ∧ ¬ partOf colour whole := by
  have available : ∀ p, partOf p whole → sensed p := by
    intro p hp
    rcases (composition _).1 hp with rfl | rfl
    · exact materials.1
    · exact materials.2
  exact ⟨⟨combine _ available,novel⟩,fun h => unavailable (available _ h)⟩

/-- ST I. 111.3, ad 2 The limit imposed by birth blindness. -/
theorem moving_the_organ_cannot_supply_the_missing_sensory_origin_of_a_colour_image_to_one_blind_from_birth
    (Person Colour : Type)
    (blind : Person)
    (saw imagines : Person → Colour → Prop)
    (history : ∀ c, ¬ saw blind c)
    (prerequisite : ∀ p c, imagines p c → saw p c)
    : (∀ c, ¬ imagines blind c) ∧ ¬ (∃ c, imagines blind c) := by
  have n : ∀ c, ¬ imagines blind c := fun c h => history c (prerequisite _ _ h)
  exact ⟨n,fun ⟨c,h⟩ => n c h⟩

/-- ST I. 111.3, ad 3 The sense of the mixing of spirits. -/
theorem the_knower_and_the_learner_can_refer_to_one_truth_in_different_modes_without_a_merger_of_their_essences
    (Agent Truth Mode : Type)
    (teacher pupil : Agent)
    (truth : Truth)
    (mode : Agent → Mode)
    (grasps : Agent → Truth → Prop)
    (causesImage : Agent → Agent → Prop)
    (shared : grasps teacher truth ∧ grasps pupil truth)
    (effect : causesImage teacher pupil)
    (difference : mode teacher ≠ mode pupil)
    : (causesImage teacher pupil ∧ teacher ≠ pupil) ∧ ¬ (∀ a b t, grasps a t → grasps b t → mode a = mode b) := by
  exact ⟨⟨effect,fun e => difference (congrArg mode e)⟩,fun f => difference (f _ _ _ shared.1 shared.2)⟩

/-- ST I. 111.3, ad 4 The parable and its explanation. -/
theorem the_same_teaching_in_parables_can_supply_an_image_to_a_crowd_and_its_explanation_to_other_hearers
    (Recipient Sign : Type)
    (crowd pupils : Recipient)
    (parable : Sign)
    (receives understands : Recipient → Sign → Prop)
    (explainedTo : Recipient → Prop)
    (public : receives crowd parable ∧ receives pupils parable)
    (privateLesson : explainedTo pupils ∧ ¬ explainedTo crowd)
    (explanation : ∀ p, receives p parable → explainedTo p → understands p parable)
    (possibleError : ¬ understands crowd parable)
    : (receives crowd parable ∧ ¬ understands crowd parable) ∧ understands pupils parable ∧ ¬ (∀ p s, receives p s → understands p s) := by
  exact ⟨⟨public.1,possibleError⟩,explanation _ public.2 privateLesson.1,fun f => possibleError (f _ _ public.1)⟩

end Aquinas.Prima
