import Scholasticism.Lombard.GraceVirtueAndExerciseArguments
import Scholasticism.Aquinas.TheCommonGoodAndPossibilityWithAssistance

namespace Aquinas.TheGiftThatRewardsAndTheTurningThatPrepares

/-- I-II.109.5, arg. 1. Matthew 19 enjoins keeping the commandments on one who wishes to enter life. The objection treats dependence on a willing act as sufficient for unaided efficacy. -/
theorem matthews_invitation_to_enter_life_does_not_remove_the_need_to_specify_how_the_willing_agent_can_keep_the_commandments
    {P : Type}
    (agent : P)
    (willsLife addressedByPrecept canKeepAlone canMeritAlone : P → Prop)
    (choice : willsLife agent)
    (matthew : ∀ p, willsLife p → addressedByPrecept p)
    (autonomy : ∀ p, addressedByPrecept p → canKeepAlone p)
    (reward : ∀ p, canKeepAlone p → canMeritAlone p) :
    canMeritAlone agent := reward agent (autonomy agent (matthew agent choice))

/-- I-II.109.5, ad 1. The reply attributes the performance to the person and the preparation to God. Mere attribution of the act to the human will therefore need not make its origin independent. -/
theorem a_will_prepared_by_grace_remains_the_will_that_performs_the_meritorious_deed
    {P : Type}
    (agent : P)
    (actsVoluntarily merits prepared : P → Prop)
    (action : merits agent)
    (willing : ∀ p, merits p → actsVoluntarily p)
    (preparation : ∀ p, merits p → prepared p) :
    (actsVoluntarily agent ∧ prepared agent) ∧ ¬ (∀ p, actsVoluntarily p → ¬ prepared p) := by
  have w := willing agent action
  have g := preparation agent action
  exact ⟨⟨w,g⟩,fun all => all agent w g⟩

/-- I-II.109.5, arg. 2. The objection puts Matthew 5:12 and Psalm 61:13 together. Its additional autonomy premise makes a work one controls sufficient for attaining its reward without help. -/
theorem recompense_according_to_works_and_dominion_over_ones_actions_do_not_by_themselves_account_for_the_source_of_their_merit
    {A : Type}
    (deed : A)
    (governs assignedReward independent : A → Prop)
    (comparison : governs deed ∧ assignedReward deed)
    (transfer : ∀ a, governs a → assignedReward a → independent a) :
    independent deed := transfer deed comparison.1 comparison.2

/-- I-II.109.5, ad 2. The gloss on Romans 6:23 is found in Lombard’s Magna with the contrast of the good works themselves and the reward. This explains why the Pauline wording calls the outcome grace. -/
theorem the_work_for_which_life_is_rendered_can_itself_be_a_gift_so_recompense_and_grace_are_compatible
    {A : Type}
    (deed : A)
    (rewarded doneInLove gifted : A → Prop)
    (recompense : rewarded deed)
    (merit : ∀ a, rewarded a → doneInLove a)
    (grace : ∀ a, doneInLove a → gifted a) :
    (rewarded deed ∧ gifted deed) ∧ ¬ (∀ a, rewarded a → ¬ gifted a) := by
  have g := grace deed (merit deed recompense)
  exact ⟨⟨recompense,g⟩,fun all => all deed recompense g⟩

/-- I-II.109.5, arg. 3. The objector treats the last end of the human being as the sort of end every nature reaches with its own powers. -/
theorem the_rule_for_an_attainable_natural_end_covers_eternal_life_only_if_that_end_is_itself_proportionate_to_nature
    {E : Type}
    (life : E)
    (humanEnd connatural reachableByNature : E → Prop)
    (endOfLife : humanEnd life)
    (classification : ∀ e, humanEnd e → connatural e)
    (adequacy : ∀ e, connatural e → reachableByNature e) :
    reachableByNature life := adequacy life (classification life endOfLife)

/-- I-II.109.5, ad 3. The De caelo analogy compares a patient curable with medicine and a patient with no route to health. It does not imply that the first patient can heal unaided. -/
theorem capacity_to_reach_a_higher_end_with_help_exceeds_an_incapacity_to_reach_it_even_with_help
    {P : Type}
    (treatable incurable : P)
    (canWithAid canAlone : P → Prop)
    (comparison : canWithAid treatable ∧ ¬ canWithAid incurable)
    (needsRemedy : ¬ canAlone treatable) :
    (canWithAid treatable ∧ ¬ canAlone treatable) ∧ treatable ≠ incurable ∧ ¬ (∀ p, canWithAid p → canAlone p) := ⟨⟨comparison.1,needsRemedy⟩,fun h => comparison.2 (h ▸ comparison.1),fun all => needsRemedy (all treatable comparison.1)⟩

/-- I-II.109.5, s. c.. The gloss joins the reception of the end in Romans 6 with the divine mercy operating in the recipient. The inference concerns gratuitous aid in reaching life. -/
theorem calling_eternal_life_gods_grace_points_to_the_mercy_that_conducts_the_recipient_to_it
    {P : Type}
    (recipient : P)
    (receivesLife ledByMercy independent : P → Prop)
    (paul : receivesLife recipient)
    (gloss : ∀ p, receivesLife p → ledByMercy p)
    (senseOfGrace : ∀ p, ledByMercy p → ¬ independent p) :
    ledByMercy recipient ∧ ¬ independent recipient := by
  have m := gloss recipient paul
  exact ⟨m,senseOfGrace recipient m⟩

/-- I-II.109.5, co.. Aquinas names the third response to the Pelagians for labor, food, drink and friendship. The same Hypomnesticon material in Lombard II.26 c.7 provides the existential example. Proportion to the end is Aquinas’s additional premise. -/
theorem cultivating_a_field_can_be_genuinely_useful_while_its_natural_principle_is_insufficient_to_merit_the_supernatural_end
    {A : Type}
    (field : A)
    (useful merelyNatural proportionate merits aided : A → Prop)
    (farming : useful field)
    (natural : merelyNatural field)
    (ordinary : ¬ aided field)
    (qualifying : ∀ x, merits x → aided x)
    (span : ∀ x, merelyNatural x → ¬ proportionate x)
    (endRule : ∀ x, merits x → proportionate x) :
    (∃ x, useful x ∧ ¬ merits x) ∧ ¬ merits field ∧ ¬ (∀ x, useful x → merits x) := by
  have exampleAct := Lombard.acts_good_for_temporal_life_need_not_be_meritorious_acts_of_charity field useful merits aided farming ordinary qualifying
  have n := Aquinas.MoralNeedForGrace.natural_acts_alone_do_not_merit_a_supernatural_end merelyNatural proportionate merits field natural span endRule
  exact ⟨exampleAct,n,fun all => n (all field farming)⟩

/-- I-II.109.6, arg. 1. Zechariah 1:3 addresses the people as agents. The objection assumes that personal agency excludes a divine origin of the turning. -/
theorem the_call_to_return_in_zechariah_implies_an_unaided_turning_only_if_every_required_act_lies_within_unaided_power
    {A : Type}
    (returnToGod : A)
    (enjoined possible personallyUnaided : A → Prop)
    (zechariah : enjoined returnToGod)
    (justice : ∀ a, enjoined a → possible a)
    (unassisted : ∀ a, possible a → personallyUnaided a) :
    personallyUnaided returnToGod := unassisted returnToGod (justice returnToGod zechariah)

/-- I-II.109.6, ad 1. The command is personal. Jeremiah 31:18 and Lamentations 5:21 give a prayer in which the help asked and the resulting human conversion are grammatically distinguished. -/
theorem jeremiah_and_lamentations_can_ascribe_the_same_conversion_to_the_willing_subject_and_to_the_god_whom_the_subject_asks_to_turn_him
    {P : Type}
    (supplicant : P)
    (turns freelyTurns moved : P → Prop)
    (response : turns supplicant)
    (agency : ∀ p, turns p → freelyTurns p)
    (petition : ∀ p, turns p → moved p) :
    (freelyTurns supplicant ∧ moved supplicant) ∧ ¬ (∀ p, freelyTurns p → ¬ moved p) := by
  have a := agency supplicant response
  have m := petition supplicant response
  exact ⟨⟨a,m⟩,fun all => all supplicant a m⟩

/-- I-II.109.6, arg. 2. The objection cites Matthew 7 with the wording about the good spirit paralleled in Luke 11. In two possible petitioners the same relation of asking to receiving is consistent with different origins of the petition. -/
theorem the_promise_to_the_petitioner_does_not_determine_whether_the_act_of_asking_was_begun_without_help
    {P : Type}
    (first second : P)
    (asks givenGood beganWithHelp : P → Prop)
    (asking : asks first ∧ asks second)
    (promise : ∀ p, asks p → givenGood p)
    (origins : beganWithHelp first ∧ ¬ beganWithHelp second) :
    (givenGood first ∧ givenGood second) ∧ ¬ (∀ p, givenGood p → ¬ beganWithHelp p) ∧ ¬ (∀ p, givenGood p → beganWithHelp p) := by
  have a := promise first asking.1
  have b := promise second asking.2
  exact ⟨⟨a,b⟩,fun all => all first a origins.1,fun all => origins.2 (all second b)⟩

/-- I-II.109.6, ad 2. John 15:5 is the ground Aquinas gives for including divine motion in the account of what a person can do. The counterexample distinguishes ability from autonomous initiation. -/
theorem doing_what_lies_in_ones_power_may_be_attributable_to_the_person_as_moved_by_god
    {P : Type}
    (person : P)
    (doesWhatOneCan humanAct moved : P → Prop)
    (preparation : doesWhatOneCan person)
    (attribution : ∀ p, doesWhatOneCan p → humanAct p)
    (dependence : ∀ p, humanAct p → moved p) :
    (humanAct person ∧ moved person) ∧ ¬ (∀ p, doesWhatOneCan p → ¬ moved p) := by
  have a := attribution person preparation
  have d := dependence person a
  exact ⟨⟨a,d⟩,fun all => all person preparation d⟩

/-- I-II.109.6, arg. 3. The objector generates a regress by treating the needed help at every stage as another gift of the same kind. -/
theorem if_every_preceding_disposition_were_an_already_received_habit_the_first_habit_would_have_an_earlier_habit
    {S : Type}
    (firstGift : S)
    (habitual : S → Prop)
    (earlier : S → S → Prop)
    (first : habitual firstGift ∧ ¬ (∃ h, habitual h ∧ earlier h firstGift))
    (repetition : ∀ h, habitual h → (∃ k, habitual k ∧ earlier k h)) :
    False := first.2 (repetition firstGift first.1)

/-- I-II.109.6, ad 3. The disposition of a recipient precedes the form, but the first mover’s motion is not another antecedent habitual form. This breaks the specific regress of the objection. -/
theorem an_inward_motion_preparing_the_first_habit_need_not_itself_be_an_earlier_habit
    {S : Type}
    (motion habit : S)
    (habitual moves : S → Prop)
    (preparesFor : S → S → Prop)
    (distinction : moves motion ∧ ¬ habitual motion)
    (firstGift : habitual habit)
    (disposition : preparesFor motion habit) :
    (moves motion ∧ preparesFor motion habit ∧ habitual habit) ∧ motion ≠ habit ∧ ¬ (∀ s, preparesFor s habit → habitual s) := ⟨⟨distinction.1,disposition,firstGift⟩,fun h => distinction.2 (h ▸ firstGift),fun all => distinction.2 (all motion disposition)⟩

/-- I-II.109.6, arg. 4. Proverbs 16:1 assigns preparation of the mind to the person. The objection adds that what is ours is accomplished without another’s motion. -/
theorem attributing_preparation_to_a_person_in_proverbs_would_establish_independence_only_on_an_exclusivity_rule_for_attribution
    {A : Type}
    (preparation : A)
    (human independent : A → Prop)
    (proverb : human preparation)
    (exclusive : ∀ a, human a → independent a) :
    independent preparation := exclusive preparation proverb

/-- I-II.109.6, ad 4. The reply holds the explicit personal attribution of Proverbs alongside the requirement of divine attraction in John 6. -/
theorem being_an_act_of_free_choice_and_being_drawn_to_the_end_can_be_true_of_one_preparation
    {A : Type}
    (preparation : A)
    (chosen drawn belongsToPerson : A → Prop)
    (agency : chosen preparation)
    (proverb : ∀ a, chosen a → belongsToPerson a)
    (motion : drawn preparation) :
    (belongsToPerson preparation ∧ drawn preparation) ∧ ¬ (∀ a, belongsToPerson a → ¬ drawn a) := by
  have own := proverb preparation agency
  exact ⟨⟨own,motion⟩,fun all => all preparation own motion⟩

/-- I-II.109.6, s. c.. John 6:44 provides a necessary condition for coming. Applying it to preparation uses a premise about the nature of this preparatory turning. -/
theorem if_preparing_to_come_to_christ_already_turns_the_person_toward_him_john_six_requires_the_fathers_drawing
    {P : Type}
    (disciple : P)
    (prepares comes drawn : P → Prop)
    (preparation : prepares disciple)
    (conversion : ∀ p, prepares p → comes p)
    (john : ∀ p, comes p → drawn p) :
    drawn disciple := john disciple (conversion disciple preparation)

/-- I-II.109.6, co.. Dispositions for meritorious operation and dispositions to receive the first habit are distinguished. Turning the eye to the sun illustrates a change in the recipient, under the causal order of ends. -/
theorem the_turning_toward_the_first_end_requires_an_inward_motion_even_when_no_anterior_habit_is_presupposed
    {P : Type}
    (candidate : P)
    (prepares turns moved possessesPriorHabit : P → Prop)
    (preparation : prepares candidate)
    (conversion : ∀ p, prepares p → turns p)
    (firstEnd : ∀ p, turns p → moved p)
    (firstGift : ¬ possessesPriorHabit candidate) :
    (moved candidate ∧ ¬ possessesPriorHabit candidate) ∧ ¬ (∀ p, prepares p → possessesPriorHabit p) := by
  have m := Aquinas.MoralNeedForGrace.preparation_for_grace_itself_requires_divine_motion prepares turns moved candidate preparation conversion firstEnd
  exact ⟨⟨m,firstGift⟩,fun all => firstGift (all candidate preparation)⟩

end Aquinas.TheGiftThatRewardsAndTheTurningThatPrepares
