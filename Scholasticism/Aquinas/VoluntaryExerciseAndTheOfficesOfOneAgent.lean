import Scholasticism.Lombard.BaptismalMinistryAndConfirmationArguments
import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.TheMeasureOfDeliberationAndTheRevealedResurrection

namespace Aquinas.VoluntaryExerciseAndTheOfficesOfOneAgent

/-- I-II.74.1, co.. Physics III.3 compares the change in a learner seen from teacher and pupil. Distinct definitions do not put it in two patients. Aquinas contrasts an immanent choice, whose bearer is the chooser. -/
theorem teaching_and_learning_can_be_one_change_in_the_learner_while_a_choice_remains_in_its_own_agent
    {P E : Type}
    (teacher learner chooser : P)
    (lesson choice : E)
    (causes occursIn : E → P → Prop)
    (learnedFrom : P → P → E → Prop)
    (lessonGiven : learnedFrom learner teacher lesson)
    (changes : ∀ p q e, learnedFrom p q e → causes e q ∧ occursIn e p)
    (distinct : learner ≠ teacher)
    (unique : ∀ e p q, occursIn e p → occursIn e q → p = q)
    (immanent : causes choice chooser ∧ occursIn choice chooser) :
    (causes lesson teacher ∧ occursIn lesson learner ∧ ¬ occursIn lesson teacher) ∧ (causes choice chooser ∧ occursIn choice chooser) ∧ ¬ (∀ e p, causes e p → occursIn e p) := by
  have h := changes _ _ _ lessonGiven
  have n := fun t => distinct (unique _ _ _ h.2 t)
  exact ⟨⟨h.1,h.2,n⟩,immanent,fun all => n (all _ _ h.1)⟩

/-- I-II.74.2, arg. 3. Augustine retracts an unrestricted personal reading of his saying in On True Religion by distinguishing the infant from the voluntarily sinning ancestor. The example qualifies the reach of the maxim while leaving the analysis of voluntary actions intact. -/
theorem an_inherited_fault_referred_to_an_earlier_will_does_not_require_a_present_personal_choice_by_the_child
    {P : Type}
    (child ancestor : P)
    (carries exercises : P → Prop)
    (originatesIn : P → P → Prop)
    (burden : carries child)
    (childhood : ¬ exercises child)
    (history : originatesIn child ancestor)
    (origin : ∀ p q, originatesIn p q → exercises q) :
    (carries child ∧ ¬ exercises child ∧ (∃ q, originatesIn child q ∧ exercises q)) ∧ child ≠ ancestor ∧ ¬ (∀ p, carries p → exercises p) := by
  have h := origin _ _ history
  exact ⟨⟨burden,childhood,ancestor,history,h⟩,fun eq => childhood (eq.symm ▸ h),fun all => childhood (all _ burden)⟩

/-- I-II.74.2, ad 3. Politics I.5 distinguishes ruling the body from governing an appetite which can resist. A common command need not make an instrument and an interior power equally capable of their own contrary movement. -/
theorem the_appetite_that_can_resist_a_command_and_the_bodily_instrument_that_executes_it_have_different_roles_under_governance
    {P : Type}
    (appetite instrument : P)
    (governed movesInOwnRight resistant merelyInstrument : P → Prop)
    (command : governed appetite ∧ governed instrument)
    (conflict : resistant appetite)
    (activeResistance : ∀ p, resistant p → movesInOwnRight p)
    (serves : merelyInstrument instrument)
    (passive : ∀ p, merelyInstrument p → ¬ movesInOwnRight p) :
    (governed appetite ∧ movesInOwnRight appetite) ∧ (governed instrument ∧ ¬ resistant instrument) ∧ appetite ≠ instrument ∧ ¬ (∀ p, governed p → merelyInstrument p) := by
  have a := activeResistance _ conflict
  have i := passive _ serves
  exact ⟨⟨command.1,a⟩,⟨command.2,fun r => i (activeResistance _ r)⟩,fun eq => i (eq ▸ a),fun all => passive _ (all _ command.1) a⟩

/-- I-II.74.3, s. c.. Augustine Sermon 151 reads the inward struggle of Romans 7 beside Galatians 5:16 and distinguishes carrying out a desire from its mere occurrence. The earlier and later readings of the Pauline voice leave the latter condition compatible with grace and real good action. -/
theorem the_pauline_speaker_who_hates_the_movement_can_refuse_to_carry_it_out_while_still_failing_to_complete_the_good
    {P : Type}
    (bound faithful : P)
    (wills completes redeemed doesGood hatesMovement yields : P → Prop)
    (first : wills bound ∧ ¬ completes bound)
    (bondage : ¬ redeemed bound)
    (second : wills faithful ∧ ¬ completes faithful)
    (grace : redeemed faithful)
    (good : doesGood faithful)
    (resistance : hatesMovement faithful ∧ ¬ yields faithful) :
    (doesGood faithful ∧ hatesMovement faithful ∧ ¬ yields faithful) ∧ ¬ (∀ p, wills p → ¬ completes p → ¬ redeemed p) ∧ ¬ (∀ p, ¬ completes p → yields p) := by
  have h := Lombard.the_same_words_about_willing_and_perfecting_can_be_spoken_of_bondage_or_of_the_unfinished_healing_of_a_just_person bound faithful wills completes redeemed doesGood first bondage second grace good
  exact ⟨⟨good,resistance⟩,h.2.2.1,fun all => resistance.2 (all _ second.2)⟩

/-- I-II.74.4, s. c.. In the Retractations Augustine distinguishes the formerly proposed speaker living under law from the spiritual speaker still in mortal flesh. Resistance can be real before resurrection, when the movements will themselves be absent. -/
theorem augustines_later_reading_distinguishes_present_spiritual_resistance_from_the_absence_of_unruly_movement_in_the_resurrection
    {T : Type}
    (now risen : T)
    (spiritual fleshlyMotion resists masters : T → Prop)
    (present : spiritual now ∧ fleshlyMotion now ∧ resists now)
    (noMaster : ∀ t, resists t → ¬ masters t)
    (future : spiritual risen ∧ ¬ fleshlyMotion risen) :
    (spiritual now ∧ fleshlyMotion now ∧ ¬ masters now) ∧ (spiritual risen ∧ ¬ fleshlyMotion risen) ∧ now ≠ risen ∧ ¬ (∀ t, spiritual t → ¬ fleshlyMotion t) := by
  exact ⟨⟨present.1,present.2.1,noMaster _ present.2.2⟩,future,fun eq => future.2 (eq ▸ present.2.1),fun all => all _ present.1 present.2.1⟩

/-- I-II.74.5, ad 1. Cajetan distinguishes lacking knowledge of a triangle from endorsing a proposition about it when one could suspend judgment. He assigns an obligation to acquire some truths while separately testing responsibility for the positive error. -/
theorem ability_to_suspend_a_false_judgment_gives_an_alternative_even_when_possession_of_the_correct_geometrical_result_is_not_obligatory
    {P : Type}
    (silent assenting : P)
    (knowsGeometry obliged assentsFalse couldSuspend incursError : P → Prop)
    (shared : ¬ knowsGeometry silent ∧ ¬ knowsGeometry assenting)
    (duty : ¬ obliged silent ∧ ¬ obliged assenting)
    (choice : ¬ assentsFalse silent ∧ assentsFalse assenting)
    (option : couldSuspend assenting)
    (rule : ∀ p, incursError p ↔ assentsFalse p ∧ couldSuspend p) :
    (¬ knowsGeometry silent ∧ ¬ obliged silent ∧ ¬ incursError silent) ∧ (¬ obliged assenting ∧ incursError assenting) ∧ ¬ (∀ p, ¬ knowsGeometry p → incursError p) := by
  have n := fun h => choice.1 ((rule _).1 h).1
  exact ⟨⟨shared.1,duty.1,n⟩,⟨duty.2,(rule _).2 ⟨choice.2,option⟩⟩,fun all => n (all _ shared.1)⟩

/-- I-II.74.6, s. c.. Augustine describes one agent who indulges in thought while declining to carry an action out. The manuscript interchange of thought and delight changes the immediate grammatical head. The historical Eve and Adam and the two rational offices cannot therefore be identified person by person. -/
theorem the_two_grammatical_orders_for_thought_and_delight_do_not_divide_the_person_whose_senses_are_governed
    {O P : Type}
    (higher lower : O)
    (adam eve : P)
    (bearer : O → P)
    (attends : O → Prop)
    (judged governs : P → Prop)
    (historical : adam ≠ eve)
    (unity : bearer higher = bearer lower)
    (upper : attends higher)
    (temporal : ¬ attends lower)
    (personal : judged (bearer lower))
    (control : governs (bearer higher)) :
    (higher ≠ lower ∧ bearer higher = bearer lower ∧ adam ≠ eve) ∧ (judged (bearer higher) ∧ governs (bearer lower)) ∧ ¬ (judged (bearer lower) ∧ ¬ judged (bearer higher)) := by
  have h := Lombard.the_two_historical_persons_in_the_garden_do_not_supply_two_personal_bearers_for_the_two_offices_of_one_reason higher lower adam eve bearer attends judged historical unity upper temporal personal
  exact ⟨⟨h.1.2.1,unity,historical⟩,⟨h.2.1,unity ▸ control⟩,h.2.2⟩

/-- I-II.74.6, ad 3. Aquinas reads moral delay as voluntarily letting deliberation dwell when one could turn away. The length of time for which an unwanted thought persists cannot classify that choice. -/
theorem an_equal_elapsed_interval_can_contain_voluntary_retention_in_one_case_and_unwanted_intrusion_in_another
    {E : Type}
    (welcomes resists : E)
    (duration : E → Nat)
    (lingers plan grave entertains : E → Prop)
    (retention : lingers welcomes)
    (noPlan : ¬ plan welcomes)
    (chosen : ∀ e, lingers e → grave e)
    (rejection : ¬ entertains resists)
    (assent : ∀ e, grave e → entertains e)
    (equalTime : duration welcomes = duration resists)
    (noAct : ¬ plan resists) :
    (entertains welcomes ∧ ¬ entertains resists) ∧ (¬ plan welcomes ∧ ¬ plan resists) ∧ ¬ (∀ x y, duration x = duration y → (grave x ↔ grave y)) := by
  have h := Lombard.the_duration_of_an_unwanted_motion_and_the_choice_to_dwell_on_it_can_be_separated_while_outward_execution_is_absent welcomes resists duration lingers plan grave entertains retention noPlan chosen rejection assent equalTime noAct
  exact ⟨⟨assent _ h.1.1,rejection⟩,h.2⟩

/-- I-II.74.7, s. c.. Augustine makes the giving of food to the man figurative of the decision to execute if the power comes. Aquinas attributes the decision to higher judgment. Removing the opportunity leaves the decision already taken. -/
theorem a_resolve_to_act_if_an_opportunity_comes_can_belong_to_higher_judgment_before_it_is_executed
    {A : Type}
    (resolved : A)
    (ready decides grave imputed opportunity performs commands : A → Prop)
    (intention : ready resolved)
    (court : ∀ a, ready a → decides a)
    (weight : ∀ a, decides a → grave a)
    (account : ∀ a, decides a → imputed a)
    (obstacle : ¬ opportunity resolved)
    (needs : ∀ a, performs a → opportunity a)
    (government : ∀ a, decides a → commands a) :
    (commands resolved ∧ imputed resolved ∧ ¬ performs resolved) ∧ (∃ a, ready a ∧ ¬ performs a) ∧ ¬ (∀ a, imputed a → performs a) := by
  have h := Lombard.readiness_to_act_as_soon_as_the_opportunity_is_present_can_be_imputable_before_the_essential_outward_condition_is_met resolved ready decides grave imputed opportunity performs intention court weight account obstacle needs
  exact ⟨⟨government _ h.1.1,h.1.2.2⟩,h.2⟩

/-- I-II.74.8, arg. 6. Enchiridion 71 applies the Lord’s Prayer both to daily small faults and to graver past deeds from which a person has turned. Its use for a given fault does not itself classify that fault as venial. Augustine requires the speaker to carry out the promise of forgiving a debtor. -/
theorem augustines_account_of_the_lords_prayer_includes_former_grave_deeds_when_the_speaker_has_turned_and_forgives_another
    {P F : Type}
    (speaker : P)
    (light former : F)
    (small grave : F → Prop)
    (turned pardoned : P → F → Prop)
    (prays forgives : P → Prop)
    (prayer : prays speaker ∧ forgives speaker)
    (daily : small light)
    (greater : grave former ∧ turned speaker former)
    (difference : ∀ f, grave f → ¬ small f)
    (remedy : ∀ p f, prays p → forgives p → (small f ∨ turned p f) → pardoned p f) :
    (pardoned speaker light ∧ pardoned speaker former ∧ ¬ small former) ∧ light ≠ former ∧ ¬ (∀ f, pardoned speaker f → small f) := by
  have l := remedy _ _ prayer.1 prayer.2 (Or.inl daily)
  have g := remedy _ _ prayer.1 prayer.2 (Or.inr greater.2)
  have n := difference _ greater.1
  exact ⟨⟨l,g,n⟩,fun eq => n (eq ▸ daily),fun all => n (all _ g)⟩

/-- I-II.74.8, s. c.. Augustine allows an inward choice with no plan to act and conditions the consequence on the absence of the Mediator’s remission. Aquinas adds the premise that condemnation presupposes mortal fault. -/
theorem the_conditional_consequence_for_the_unpardoned_person_supplies_a_mortal_fault_only_with_the_further_premise_about_condemnation
    {P E : Type}
    (agent : P)
    (thought : E)
    (chosen plans : E → Prop)
    (bearer : E → P)
    (pardoned liable hasMortalFault : P → Prop)
    (inward : chosen thought ∧ ¬ plans thought)
    (subject : bearer thought = agent)
    (debt : ∀ e, chosen e → ¬ pardoned (bearer e) → liable (bearer e))
    (remission : ∀ p, pardoned p → ¬ liable p)
    (ground : ∀ p, liable p → hasMortalFault p) :
    (¬ pardoned agent → hasMortalFault agent) ∧ (pardoned agent → ¬ liable agent) ∧ (¬ liable agent ↔ pardoned agent) ∧ ¬ (∀ e, chosen e → plans e) := by
  have h := Lombard.unless_the_mediators_grace_remits_the_chosen_inward_fault_the_consequence_attaches_to_the_whole_unpardoned_person agent thought chosen plans bearer pardoned liable inward subject debt remission
  exact ⟨fun n => ground _ (h.1 n),h.2⟩

/-- I-II.74.8, arg. 3. Aristotle gives the listener who enjoys the flute while trying to follow an argument. Related pleasure can sustain its proper activity and distract from a simultaneous activity, requiring the relevant operation to be specified. -/
theorem the_pleasure_in_listening_to_music_can_assist_its_own_operation_and_interrupt_attention_to_an_argument
    {A P : Type}
    (listening reasoning : A)
    (music : P)
    (proper toHand : P → A → Prop)
    (aids impedes : P → A → Prop)
    (own : proper music listening)
    (concurrent : toHand music reasoning)
    (diversion : impedes music reasoning)
    (perfection : ∀ p a, proper p a → aids p a)
    (interference : ∀ p a, impedes p a → ¬ aids p a) :
    (aids music listening ∧ impedes music reasoning) ∧ listening ≠ reasoning ∧ ¬ (∀ p a, toHand p a → aids p a) := by
  have yes := perfection _ _ own
  have no := interference _ _ diversion
  exact ⟨⟨yes,diversion⟩,fun eq => no (eq ▸ yes),fun all => no (all _ _ concurrent)⟩

/-- I-II.74.9, co.. Two manuscript witnesses specify that the eternal grounds are contemplated as object. In consultation they measure a distinct deed. The same ground can therefore be both an object of one act and the rule of a judgment concerning another. -/
theorem contemplating_the_eternal_measure_and_consulting_it_on_another_matter_can_have_different_objects_in_one_intellect
    {A O : Type}
    (vision consultationAct : A)
    (eternal deed : O)
    (objectOf : A → O)
    (measures : O → A → Prop)
    (contemplation : objectOf vision = eternal)
    (consultation : objectOf consultationAct = deed ∧ measures eternal consultationAct)
    (distinction : eternal ≠ deed) :
    (objectOf vision = eternal ∧ measures eternal consultationAct ∧ objectOf consultationAct ≠ eternal) ∧ vision ≠ consultationAct ∧ ¬ (∀ a, measures eternal a → objectOf a = eternal) := by
  have n : objectOf consultationAct ≠ eternal := fun eq => distinction (eq.symm.trans consultation.1)
  exact ⟨⟨contemplation,consultation.2,n⟩,fun eq => n (eq ▸ contemplation),fun all => n (all _ consultation.2)⟩

/-- I-II.74.10, co.. Paul argues from the already confessed resurrection of Christ to the falsity of the claim that no dead person rises. Aquinas distinguishes first apprehension of impossibility by nature from persistence after consulting revelation. The truth of the claim and the time of the hearer’s judgment therefore play different roles. -/
theorem the_resurrection_confessed_of_christ_refutes_a_universal_denial_before_the_separate_question_about_the_hearers_deliberation_is_asked
    {P C T : Type}
    (hearer christ : P)
    (denial : C)
    (first considered : T)
    (died rises baptized : P → Prop)
    (holds : P → C → Prop)
    (correct : C → Prop)
    (consulted persists serious : T → Prop)
    (rite : baptized hearer)
    (opinion : holds hearer denial)
    (meaning : correct denial ↔ ∀ x, died x → ¬ rises x)
    (passion : died christ)
    (resurrection : rises christ)
    (initial : ¬ consulted first)
    (later : consulted considered ∧ persists considered)
    (rule : ∀ t, serious t ↔ consulted t ∧ persists t) :
    (baptized hearer ∧ holds hearer denial ∧ ¬ correct denial) ∧ (¬ serious first ∧ serious considered) ∧ first ≠ considered := by
  have h := Lombard.an_error_about_the_dead_among_the_baptized_corinthians_can_be_corrected_by_the_truth_they_already_confess_about_christ hearer christ denial died rises baptized holds correct rite opinion meaning passion resurrection
  exact ⟨h.1,⟨fun s => initial ((rule _).1 s).1,(rule _).2 later⟩,fun eq => initial (eq.symm ▸ later.1)⟩

/-- I-II.74.6, s. c.. Augustine and the running text designate delight in thought. Several witnesses instead designate thought of delight. Even if both descriptions concern one inward episode before outward execution, the principal grammatical term differs. -/
theorem reversing_the_genitive_of_thought_and_delight_changes_which_term_is_the_head_while_leaving_the_inward_scene_possible
    {W X : Type}
    (printed other : W)
    (delight thought : X)
    (head dependent : W → X)
    (inward : W → Prop)
    (first : head printed = delight ∧ dependent printed = thought)
    (second : head other = thought ∧ dependent other = delight)
    (titles : delight ≠ thought)
    (scope : inward printed ∧ inward other) :
    (head printed = dependent other ∧ dependent printed = head other) ∧ (head printed ≠ head other ∧ printed ≠ other) ∧ (inward printed ∧ inward other) := by
  have n : head printed ≠ head other := fun eq => titles (first.1.symm.trans (eq.trans second.1))
  exact ⟨⟨first.1.trans second.2.symm,first.2.trans second.1.symm⟩,⟨n,fun eq => n (congrArg head eq)⟩,scope⟩

/-- I-II.74.9, ad 2. Pa adds completely to the removal of higher reason’s order to its proper object. Aquinas’s historical analogy of the heart distinguishes disturbance of a movement from destruction of the principle supplying it. -/
theorem disturbance_of_a_directed_movement_can_preserve_the_orientation_whose_complete_loss_marks_the_graver_case
    {A : Type}
    (disturbed turnedAway : A)
    (disordered remainsDirected principleLost : A → Prop)
    (difference : disordered disturbed ∧ remainsDirected disturbed)
    (loss : principleLost turnedAway)
    (ordering : ∀ a, principleLost a ↔ ¬ remainsDirected a) :
    (disordered disturbed ∧ ¬ principleLost disturbed) ∧ (principleLost turnedAway ∧ ¬ remainsDirected turnedAway) ∧ disturbed ≠ turnedAway ∧ ¬ (∀ a, disordered a → principleLost a) := by
  have intact := fun h => (ordering _).1 h difference.2
  have lost := (ordering _).1 loss
  exact ⟨⟨difference.1,intact⟩,⟨loss,lost⟩,fun eq => lost (eq ▸ difference.2),fun all => intact (all _ difference.1)⟩

end Aquinas.VoluntaryExerciseAndTheOfficesOfOneAgent
