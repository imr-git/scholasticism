import Scholasticism.Aquinas.MoralCommand

namespace Aquinas.TheReachOfCommandInAnEmbodiedAgent

/-- I-II.17.7 co., s.c., ad 1. The desire or anger can respond to an image ordered by universal reason. Its organ also has a condition of its own. Political rather than absolute rule accounts for the two influences on one sensitive movement. -/
theorem regulating_a_particular_presentation_can_leave_an_organic_condition_outside_direct_command {Input : Type}
    (image body : Input)
    (governed organic affects : Input → Prop)
    (presentation : governed image)
    (organ : organic body)
    (limit : ∀ x, organic x → ¬ governed x)
    (sensitive : affects image ∧ affects body) :
    (governed image ∧ ¬ governed body ∧ image ≠ body) ∧ ¬ (∀ x, affects x → governed x) := by
  have partialRule := Aquinas.MoralCommand.sensitive_appetite_partially_governable governed organic image body presentation organ limit
  exact ⟨partialRule,fun all => partialRule.2.1 (all _ sensitive.2)⟩

/-- I-II.17.7 arg.1, co., ad 1. The gloss of Rom 7 concerns an unwanted desire. Compare the actual surprise with a guarded case in which the movement was foreseen. Conditional preventability does not imply present prevention. -/
theorem a_sudden_movement_can_escape_an_actual_direction_even_when_foresight_could_have_prevented_it {Occasion : Type}
    (actual guarded : Occasion)
    (desires foreseen restrains : Occasion → Prop)
    (surprise : desires actual ∧ ¬ foreseen actual)
    (forethought : foreseen guarded ∧ restrains guarded)
    (remedy : ∀ t, foreseen t → restrains t → ¬ desires t) :
    desires actual ∧ ¬ desires guarded ∧ actual ≠ guarded := by
  have absent := remedy _ forethought.1 forethought.2
  exact ⟨surprise.1,absent,fun same => absent (same ▸ surprise.1)⟩

/-- I-II.17.7 arg.2, ad 2. A prior disposition of the body and heat following anger occupy opposite places in the causal analysis Aquinas gives. A consequent effect can follow indirectly even when the antecedent disposition cannot immediately be changed. -/
theorem a_bodily_quality_can_follow_a_directed_passion_without_an_earlier_disposition_being_chosen {Quality : Type}
    (before after : Quality)
    (directlyChanged followsPassion indirectlyAffected : Quality → Prop)
    (antecedent : ¬ directlyChanged before)
    (effect : followsPassion after)
    (throughMotion : ∀ q, followsPassion q → indirectlyAffected q)
    (distinction : ¬ followsPassion before) :
    indirectlyAffected after ∧ before ≠ after ∧ ¬ directlyChanged before := by
  exact ⟨throughMotion _ effect,fun eq => distinction (eq ▸ effect),antecedent⟩

/-- I-II.17.7 arg.3, ad 3. External sensation requires a present sensible object. Imagination is limited both by what admits an image and by the condition of the organ. Separate exclusions explain why an order to attend need not produce the requested apprehension. -/
theorem a_direction_to_imagine_or_sense_requires_the_appropriate_object_and_capacity {Object : Type}
    (absent immaterial impeded : Object)
    (sensed present imagined imaginable organReady : Object → Prop)
    (sensation : ∀ x, sensed x → present x)
    (image : ∀ x, imagined x → imaginable x ∧ organReady x)
    (missing : ¬ present absent)
    (unpictured : ¬ imaginable immaterial)
    (organ : ¬ organReady impeded) :
    ¬ sensed absent ∧ ¬ imagined immaterial ∧ ¬ imagined impeded := by
  exact ⟨fun h => missing (sensation _ h),fun h => unpictured (image _ h).1,fun h => organ (image _ h).2⟩

/-- I-II.17.8 arg.3, s.c., co., ad 3. Sensitive and intellectual action follows apprehension. Digestion and bodily formation issue from natural appetite. Praise and blame can attach to taking pleasure and choosing its use while remaining inapplicable to the organic process itself. -/
theorem directing_the_choice_of_food_need_not_direct_the_digestive_act_to_which_it_is_ordered {Act : Type}
    (chooseFood digestion : Act)
    (vegetative apprehensive commandable morallyAppraised : Act → Prop)
    (natural : ∀ x, vegetative x → ¬ apprehensive x)
    (rational : ∀ x, commandable x → apprehensive x)
    (organic : vegetative digestion)
    (action : commandable chooseFood ∧ morallyAppraised chooseFood)
    (praise : ∀ x, morallyAppraised x → commandable x) :
    (commandable chooseFood ∧ morallyAppraised chooseFood) ∧ ¬ commandable digestion ∧ ¬ morallyAppraised digestion := by
  have noCommand := Aquinas.MoralCommand.vegetative_action_outside_command vegetative apprehensive commandable digestion natural rational organic
  exact ⟨action,noCommand,fun h => noCommand (praise _ h)⟩

/-- I-II.17.8 arg.1 and ad 1. On Aquinas’s premises a power more independent of matter can be amenable to reason in a way that a lower operation is not. A greater-to-lesser inference needs a direction of implication that fails here. -/
theorem ranking_sensitive_power_above_nutrition_does_not_extend_command_down_the_order {Power : Type}
    (sensitive nutritive : Power)
    (higher : Power → Power → Prop)
    (followsIdea governable : Power → Prop)
    (ranked : higher sensitive nutritive)
    (rational : ∀ p, governable p → followsIdea p)
    (contrast : governable sensitive ∧ ¬ followsIdea nutritive) :
    ¬ (∀ x y, higher x y → governable x → governable y) := by
  exact fun down => contrast.2 (rational _ (down _ _ ranked contrast.1))

/-- I-II.17.8 arg.2 and ad 2. Comparing God in the world with the soul in the body preserves the moving relation. Creation from nothing, on which the further claim of universal subjection depends, is specific to the first comparison. -/
theorem a_shared_relation_of_moving_does_not_transfer_creation_or_total_governance_to_the_soul {Being : Type}
    (god soul world body : Being)
    (moves creates totallyDirects : Being → Being → Prop)
    (creator : moves god world ∧ creates god world)
    (soulMoves : moves soul body ∧ ¬ creates soul body)
    (creationOrder : ∀ x y, creates x y → totallyDirects x y) :
    totallyDirects god world ∧ ¬ (∀ x y, moves x y → creates x y) := by
  exact ⟨creationOrder _ _ creator.2,fun all => soulMoves.2 (all _ _ soulMoves.1)⟩

/-- I-II.17.9 arg.1–2, s.c., co., ad 1. Augustine’s hand can promptly follow a directive. The pulse belongs to a natural vital power. The instrument borrows its relation to command from the faculty that moves it. -/
theorem the_commandability_of_a_hand_motion_and_the_involuntary_pulse_track_different_powers {Movement Power : Type}
    (sensory vital : Power)
    (hand pulse : Movement)
    (faculty : Movement → Power)
    (governable : Power → Prop)
    (directable : Movement → Prop)
    (instrument : ∀ m, directable m ↔ governable (faculty m))
    (handPower : faculty hand = sensory)
    (pulsePower : faculty pulse = vital)
    (control : governable sensory)
    (automatic : ¬ governable vital) :
    (directable hand ∧ ¬ directable pulse) ∧ ¬ (∀ m, ¬ directable m) := by
  have reach := Aquinas.MoralCommand.limb_obedience_tracks_its_power faculty governable directable sensory vital hand pulse instrument handPower pulsePower control automatic
  exact ⟨reach,fun rule => rule hand reach.1⟩

/-- I-II.17.9 arg.2 and ad 2. Aquinas compares bodily life with a first known principle in inference and a naturally desired end in choice. What proceeds from an uncontrolled starting point may itself be chosen. -/
theorem the_natural_start_of_a_bodily_movement_does_not_exclude_a_voluntary_later_use {Movement : Type}
    (pulse gesture : Movement)
    (grounds : Movement → Movement → Prop)
    (subjectToChoice : Movement → Prop)
    (origin : grounds pulse gesture)
    (natural : ¬ subjectToChoice pulse)
    (chosen : subjectToChoice gesture) :
    ¬ (∀ x y, grounds x y → ¬ subjectToChoice x → ¬ subjectToChoice y) := by
  exact fun rule => rule _ _ origin natural chosen

/-- I-II.17.9 arg.3 and ad 3. The two cases in Augustine are occurrence without desire and absence in spite of desire. In the natural account a represented object can arouse a passion, while an involuntary bodily condition also enters into the movement. -/
theorem an_image_can_provoke_a_bodily_response_without_putting_its_occurrence_under_command {Occasion : Type}
    (unsought frustrated : Occasion)
    (wants responds : Occasion → Prop)
    (unexpected : ¬ wants unsought ∧ responds unsought)
    (failure : wants frustrated ∧ ¬ responds frustrated) :
    (¬ (∀ t, wants t → responds t) ∧ ¬ (∀ t, responds t → wants t)) ∧ unsought ≠ frustrated := by
  exact ⟨⟨fun all => failure.2 (all _ failure.1),fun all => unexpected.1 (all _ unexpected.2)⟩,fun eq => unexpected.1 (eq ▸ failure.1)⟩

/-- I-II.17.9 ad 3. Augustine supplies a theological explanation from the loss of a gift through sin. Aquinas adds a natural explanation for the particular organ. Under the loss and the absence of the enabling condition, desire alone does not produce the movement. -/
theorem loss_of_a_gift_of_subjection_can_expose_a_natural_condition_already_required_for_movement {State : Type}
    (fallen : State)
    (gift bodilyReady wishes moves : State → Prop)
    (loss : ¬ gift fallen)
    (naturalOrder : ∀ s, ¬ gift s → moves s → bodilyReady s)
    (blockage : ¬ bodilyReady fallen)
    (desire : wishes fallen) :
    ¬ moves fallen ∧ ¬ (∀ s, wishes s → moves s) := by
  have noMovement := fun h => blockage (naturalOrder _ loss h)
  exact ⟨noMovement,fun all => noMovement (all _ desire)⟩

end Aquinas.TheReachOfCommandInAnEmbodiedAgent
