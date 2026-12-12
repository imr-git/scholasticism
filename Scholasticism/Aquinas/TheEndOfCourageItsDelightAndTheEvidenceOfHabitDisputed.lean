import Scholasticism.Aquinas.DegreesOfDifficultyAndThePriorityOfEnduranceDisputed

namespace Aquinas.TheEndOfCourageItsDelightAndTheEvidenceOfHabitDisputed

/-- II-II.123.7, arg. 1. The objection distinguishes first in intention from later in execution. If the habit is already present before its exercise and the end produced by exercise follows it, the habit cannot simply be that later result. Natural numbers model only the order. -/
theorem an_already_present_habit_cannot_be_the_same_as_a_subsequently_produced_end_of_its_exercise
    (habitTime actTime endTime : Nat)
    (habitFirst : habitTime < actTime)
    (endFollows : actTime ≤ endTime) :
    habitTime ≠ endTime := by omega

/-- II-II.123.7, arg. 2. The objector cites On the Trinity XIII. If every virtue is loved for the sake of beatitude and love under that description entails reference to beatitude, fortitude too has that reference. This leaves open an end internal to a particular act. -/
theorem augustines_ordering_of_the_virtues_to_happiness_denies_that_the_habit_alone_is_the_final_end
    {V : Type}
    (virtue lovedForBeatitude refersToBeatitude : V → Prop)
    (courage : V)
    (moral : virtue courage)
    (augustine : ∀ v, virtue v → lovedForBeatitude v)
    (endRule : ∀ v, lovedForBeatitude v → refersToBeatitude v) :
    refersToBeatitude courage := endRule courage (augustine courage moral)

/-- II-II.123.7, arg. 3. The objector cites Augustine on endurance for God and distinguishes the habit from God. If the ultimate end is unique, the habit cannot occupy the same ultimate position. -/
theorem endurance_for_god_does_not_make_the_habit_of_fortitude_identical_with_its_ultimate_end
    {E : Type}
    (final : E → Prop)
    (god habit : E)
    (ultimate : final god)
    (distinct : habit ≠ god)
    (unique : ∀ a b, final a → final b → a = b) :
    ¬ final habit := fun h => distinct (unique habit god h ultimate)

/-- II-II.123.7, s. c.. Aristotle identifies what is good to the courageous person with the end. Aquinas interprets this at the proximate level, an act expressing the habit. The two-level reconstruction accommodates the Augustinian account of the ultimate end. -/
theorem the_good_of_the_courageous_act_can_be_its_proximate_end_while_beatitude_remains_a_further_end
    {A E : Type}
    (proximateEnd finalEnd : A → E → Prop)
    (act : A)
    (expression beatitude : E)
    (proximate : proximateEnd act expression)
    (finality : finalEnd act beatitude)
    (levels : expression ≠ beatitude) :
    ∃ a x y, proximateEnd a x ∧ finalEnd a y ∧ x ≠ y := Aquinas.CourageAndReason.a_proximate_virtuous_end_is_compatible_with_a_further_end_in_beatitude proximateEnd finalEnd act expression beatitude proximate finality levels

/-- II-II.123.7, ad 1. Aquinas distinguishes the essence of an existing habit from its likeness expressed in an act. In the illustration the prior principle and its later expression differ, and the latter can be the aim of practice. -/
theorem the_proximate_end_can_be_an_expression_of_an_existing_habit_in_action
    {E : Type}
    (aimedAt : E → Prop)
    (existsAt : E → Nat)
    (habit expression : E)
    (earlier : existsAt habit < existsAt expression)
    (purpose : aimedAt expression) :
    aimedAt expression ∧ habit ≠ expression := ⟨purpose,fun h => Nat.lt_irrefl _ (h ▸ earlier)⟩

/-- II-II.123.7, ad 2. The single Latin reply assigns the second and third objections together to the ultimate end. Their conclusion is consistent with an act also having an immediate end. A witness refutes the inference that a final end leaves no proximate end. -/
theorem the_two_augustinian_objections_characterize_finality_without_excluding_an_order_of_nearer_ends
    {A E : Type}
    (proximate ultimate : A → E → Prop)
    (act : A)
    (expression beatitude : E)
    (proximal : proximate act expression)
    (finality : ultimate act beatitude) :
    ¬ (∀ a e, ultimate a e → ¬ (∃ p, proximate a p)) := fun h => h act beatitude finality ⟨expression,proximal⟩

/-- II-II.123.8, arg. 1. The objection cites Ethics X on unimpeded operation according to habit. The proof records both conditions needed to conclude pleasure. The reply examines what pain can impede. -/
theorem a_habit_can_ground_pleasure_under_the_objections_definition_only_if_its_operation_is_unimpeded
    {A : Type}
    (naturalToHabit unimpeded pleasurable : A → Prop)
    (act : A)
    (connatural : naturalToHabit act)
    (free : unimpeded act)
    (criterion : ∀ a, naturalToHabit a → unimpeded a → pleasurable a) :
    pleasurable act := criterion act connatural free

/-- II-II.123.8, arg. 2. The gloss on Galatians 5 calls acts of virtue fruits insofar as they refresh the mind. The objector draws an inference about spiritual joy in courageous action. Bodily pleasure does not occur among its predicates. -/
theorem ambroses_reading_of_the_fruit_of_the_spirit_locates_the_pleasure_in_the_mind
    {A : Type}
    (actOfVirtue fruit refreshesMind : A → Prop)
    (act : A)
    (courage : actOfVirtue act)
    (commentary : ∀ a, actOfVirtue a → fruit a)
    (refreshment : ∀ a, fruit a → refreshesMind a) :
    refreshesMind act := refreshment act (commentary act courage)

/-- II-II.123.8, arg. 3. The objector supposes that preference for the rational good over the body removes pain. The inference requires a premise connecting the ordering of goods chosen to what the acting person feels. -/
theorem a_stronger_preference_for_virtue_removes_physical_pain_only_if_preference_determines_sensation
    {A : Type}
    (prefersVirtue physicallyPained : A → Prop)
    (act : A)
    (preference : prefersVirtue act)
    (transfer : ∀ a, prefersVirtue a → ¬ physicallyPained a) :
    ¬ physicallyPained act := transfer act preference

/-- II-II.123.8, s. c.. The contrary cites Ethics III. The reply to the question invokes Eleazar in 2 Maccabees 6 to distinguish bodily suffering from willingness concerning the good for which he endures it. The inference is conditional upon the scriptural description. -/
theorem aristotles_observation_about_delight_is_consistent_with_eleazars_choice_of_a_good_under_bodily_pain
    {A : Type}
    (feelsBodilyPain choosesReasonedGood : A → Prop)
    (endurance : A)
    (body : feelsBodilyPain endurance)
    (choice : choosesReasonedGood endurance) :
    ¬ (∀ a, feelsBodilyPain a → ¬ choosesReasonedGood a) := Aquinas.CourageAndReason.bodily_pain_can_coexist_with_adherence_to_a_virtuous_good feelsBodilyPain choosesReasonedGood endurance body choice

/-- II-II.123.8, ad 1. Aquinas says that intense operation or passion in one power can impede another. The earlier attention argument about pain and learning also applies when attending to the good is necessary for consciously enjoying the act. This treats one possible interruption. -/
theorem the_attention_absorbed_by_pain_can_prevent_the_felt_delight_otherwise_proper_to_an_operation
    {P : Type}
    (absorbedByPain attendsToAct feelsDelight : P → Prop)
    (person : P)
    (pain : absorbedByPain person)
    (distraction : ∀ p, absorbedByPain p → ¬ attendsToAct p)
    (awareness : ∀ p, feelsDelight p → attendsToAct p) :
    ¬ feelsDelight person := Aquinas.MoralSorrowEffects.pain_can_prevent_learning_through_attention absorbedByPain attendsToAct feelsDelight person pain distraction awareness

/-- II-II.123.8, ad 2. The reply distinguishes the difficult character of the act from the goodness of its end. A person can find the matter grievous while valuing the end. This refutes the claim that every operation valuable for its end has pleasant material circumstances. -/
theorem what_gives_sorrow_in_the_material_act_can_be_distinct_from_what_is_loved_in_its_end
    {A : Type}
    (pleasingInEnd grievousInMatter : A → Prop)
    (endurance : A)
    (chosenGood : pleasingInEnd endurance)
    (grief : grievousInMatter endurance) :
    ¬ (∀ a, pleasingInEnd a → ¬ grievousInMatter a) := fun h => h endurance chosenGood grief

/-- II-II.123.8, ad 3. Aquinas compares sorrow in apprehension with bodily pain, which can be more immediately perceptible. Ordering the preference and enjoying the expression of that preference at this moment are different judgments. -/
theorem virtue_can_prefer_its_end_even_when_bodily_pain_prevents_the_pleasure_from_being_felt
    {A : Type}
    (prefersVirtue intensePain presentlyFeelsJoy : A → Prop)
    (act : A)
    (choice : prefersVirtue act)
    (painful : intensePain act)
    (eclipses : ∀ a, intensePain a → ¬ presentlyFeelsJoy a) :
    prefersVirtue act ∧ ¬ presentlyFeelsJoy act := ⟨choice,eclipses act painful⟩

/-- II-II.123.9, arg. 1. The objector contrasts a sudden occurrence with Cicero’s account of considered endurance. Exclusion of a sudden occurrence follows if consideration means prior notice of the very circumstance, an assumption the answer distinguishes from habitual steadiness. -/
theorem the_objection_from_considered_action_requires_every_consideration_to_be_specific_prior_notice
    {A : Type}
    (specificallyForeseen sudden considered : A → Prop)
    (act : A)
    (surprise : sudden act)
    (novelty : ∀ a, sudden a → ¬ specificallyForeseen a)
    (restrictive : ∀ a, considered a → specificallyForeseen a) :
    ¬ considered act := fun h => novelty act surprise (restrictive act h)

/-- II-II.123.9, arg. 2. The objector appeals to Ambrose’s praise of foresight. On the objector’s premise that virtue requires prior foresight of this particular event, its unexpected arrival would exclude virtue. The answer distinguishes elective preparation from signs of a habit. -/
theorem a_general_obligation_to_consider_possible_future_trials_differs_from_foreseeing_every_particular_occurrence
    {A : Type}
    (foreseen fromFortitude : A → Prop)
    (sudden : A)
    (unexpected : ¬ foreseen sudden)
    (specificRequirement : ∀ a, fromFortitude a → foreseen a) :
    ¬ fromFortitude sudden := fun h => unexpected (specificRequirement sudden h)

/-- II-II.123.9, arg. 3. The objector links Aristotle’s good hope with expectation of something future and opposes it to surprise. This reasoning would require equating hope for a good with anticipating each difficulty attached to its pursuit. -/
theorem hope_looks_to_a_future_good_without_entailing_prediction_of_each_circumstance_in_which_it_may_be_sought
    {E : Type}
    (hopedFor anticipated : E → Prop)
    (event : E)
    (surprise : ¬ anticipated event)
    (identification : ∀ e, hopedFor e → anticipated e) :
    ¬ hopedFor event := fun h => surprise (identification event h)

/-- II-II.123.9, s. c.. Aristotle singles out sudden dangers. Aquinas distinguishes the choice to prepare when possible from the evidential force of firmness without preparation. A prepared person acting steadily without the habit shows why preparedness weakens the inference from one act to stable virtue. -/
theorem the_contrast_between_preparation_and_a_sudden_occasion_concerns_the_evidence_of_stable_character
    {P : Type}
    (prepared behavesFirmly stableCourage : P → Prop)
    (person : P)
    (rehearsal : prepared person)
    (preparation : ∀ p, prepared p → behavesFirmly p)
    (unstable : ¬ stableCourage person) :
    ¬ (∀ p, behavesFirmly p → stableCourage p) := Aquinas.CourageAndReason.prior_preparation_can_produce_firm_behavior_without_an_established_habit prepared behavesFirmly stableCourage person rehearsal preparation unstable

end Aquinas.TheEndOfCourageItsDelightAndTheEvidenceOfHabitDisputed
