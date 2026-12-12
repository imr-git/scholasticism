import Scholasticism.Aquinas.TheDegreeOfGraceAndTheTwoDignitiesAfterAFall

namespace Aquinas.ThePastActItsAcceptanceAndTheInterruptionOfItsFruit

/-- III.89.4, arg. 1. The objection treats deadening as change in the very act once performed. That account would require the act still to exist in execution. -/
theorem a_finished_act_would_be_exempt_from_every_later_change_if_change_required_its_present_execution
    {W : Type}
    (deed : W)
    (nowOccurring mutableInItself deadened : W → Prop)
    (finished : ¬ nowOccurring deed)
    (change : ∀ w, mutableInItself w → nowOccurring w)
    (construal : ∀ w, deadened w → mutableInItself w) :
    ¬ deadened deed := fun h => finished (change _ (construal _ h))

/-- III.89.4, ad 1. Aquinas distinguishes a completed performance from the merit it retains in divine acceptance. He compares a past wrongful act, whose liability can also outlast its performance. -/
theorem the_past_occurrence_can_cease_while_its_acceptance_and_a_later_obstacle_have_different_consequences
    {W : Type}
    (deed : W)
    (occurring accepted impeded rewarded : W → Prop)
    (history : ¬ occurring deed ∧ accepted deed)
    (obstacle : impeded deed)
    (reception : ∀ w, rewarded w → ¬ impeded w) :
    (¬ occurring deed ∧ accepted deed) ∧ ¬ rewarded deed := ⟨history,fun h => reception _ h obstacle⟩

/-- III.89.4, arg. 2. Withholding a reward still unconditionally owed would be unjust. Applying that principle to later unworthiness requires the continued applicability of the original title. -/
theorem the_objection_from_justice_requires_the_earlier_merit_to_secure_reward_unconditionally
    (due withholds injustice : Prop)
    (owed : due)
    (ruleOfJustice : due → withholds → injustice)
    (justGiver : ¬ injustice) :
    ¬ withholds := fun h => justGiver (ruleOfJustice owed h)

/-- III.89.4, ad 2. The reply invokes forfeiture through the recipient’s own subsequent fault. Loss of this entitlement defeats one proposed ground of injustice. -/
theorem a_later_fault_can_lose_the_present_title_without_requiring_an_unjust_withholding_of_a_still_due_reward
    (originalTitle falls presentTitle withheld unjustOnTitle : Prop)
    (merit : originalTitle)
    (conduct : falls)
    (forfeits : falls → ¬ presentTitle)
    (currentClaim : unjustOnTitle → presentTitle ∧ withheld) :
    originalTitle ∧ ¬ unjustOnTitle := ⟨merit,fun h => forfeits conduct (currentClaim h).1⟩

/-- III.89.4, arg. 3. Proverbs 10 affirms charity’s reach against offenses. To deduce that an earlier work can never lose efficacy, the objection treats such loss as the destruction of a stronger cause by a weaker one. -/
theorem the_argument_from_charitys_greater_strength_identifies_deadening_with_a_weaker_agents_overcoming_the_stronger
    (stronger overcomes deadens : Prop)
    (precedence : stronger)
    (preservation : stronger → ¬ overcomes)
    (model : deadens → overcomes) :
    ¬ deadens := fun h => preservation precedence (model h)

/-- III.89.4, ad 3. The reply places the change in the freely acting person, whose will can turn away from a previously loved good. This leaves the comparative strength of charity intact. -/
theorem losing_the_fruit_of_an_earlier_work_can_be_explained_by_a_change_of_will_while_charity_retains_its_greater_strength
    (turnsAway barred prevails stronger : Prop)
    (freedomExercised : turnsAway)
    (obstacle : turnsAway → barred)
    (strength : stronger)
    (noDefeat : stronger → ¬ prevails) :
    barred ∧ ¬ prevails := ⟨obstacle freedomExercised,noDefeat strength⟩

/-- III.89.4, s. c.. In Ezekiel 18 the warning concerns a just person who now turns away. Divine nonremembrance in this argument concerns reward for that agent. It does not require that the prior righteousness never occurred. -/
theorem ezekiels_unremembered_righteousness_can_lose_its_saving_fruit_while_its_historical_goodness_remains_true
    {W : Type}
    (deed : W)
    (formerlyJust rememberedForLife performed : W → Prop)
    (past : formerlyJust deed)
    (witness : ∀ w, formerlyJust w → performed w)
    (prophetic : ¬ rememberedForLife deed) :
    performed deed ∧ ¬ (∀ w, performed w → rememberedForLife w) := ⟨witness _ past,fun h => prophetic (h _ (witness _ past))⟩

/-- III.89.4, co.. Aquinas transfers the term death by comparison with the loss of an operation of life. For a work done in charity, subsequent grave fault bars its efficacy for the agent’s eternal end. -/
theorem deadening_describes_the_loss_of_the_proper_effect_for_the_agent_while_preserving_the_charitable_origin_of_the_act
    {W : Type}
    (work : W)
    (inCharity obstacle : W → Prop)
    (subsequentFault : Prop)
    (original : inCharity work)
    (fault : subsequentFault)
    (lossOfGrace : subsequentFault → obstacle work) :
    inCharity work ∧ ¬ Aquinas.Tertia.meritCanBearFruit inCharity obstacle work := Aquinas.Tertia.a_subsequent_obstacle_can_suspend_the_fruit_of_a_previously_meritorious_act W work inCharity obstacle original (lossOfGrace fault)

/-- III.89.5, arg. 1. The opponent transfers III.88.1 on a forgiven fault to a good work impeded by a later fault. The proposed inference requires a symmetry of the two intervening acts. -/
theorem the_analogy_with_an_offense_fully_pardoned_yields_nonrevival_only_if_the_effects_of_pardon_and_interruption_are_symmetrical
    (oldFaultReturns formerGoodRevives : Prop)
    (pardon : ¬ oldFaultReturns)
    (symmetry : formerGoodRevives → oldFaultReturns) :
    ¬ formerGoodRevives := fun h => pardon (symmetry h)

/-- III.89.5, ad 1. Pardon removes the causal standing of the fault for liability; the subsequent sin which interrupted the good work left the work in divine acceptance. After the obstacle is removed the two effects therefore diverge. -/
theorem abolishing_the_ground_of_old_liability_and_removing_an_obstacle_to_accepted_merit_can_have_asymmetrical_effects
    (faultOwes goodAccepted personalObstacle meritsFruit : Prop)
    (pardon : ¬ faultOwes)
    (acceptance : goodAccepted)
    (amendment : ¬ personalObstacle)
    (fruit : goodAccepted → ¬ personalObstacle → meritsFruit) :
    ¬ faultOwes ∧ meritsFruit := ⟨pardon,fruit acceptance amendment⟩

/-- III.89.5, arg. 2. Aquinas reports an objection from animals that die. Its application to works assumes that the work loses the very principle needed for any later efficacy. -/
theorem the_animal_analogy_blocks_revival_under_the_extra_premise_that_both_kinds_of_death_remove_the_intrinsic_principle
    {D : Type}
    (animal deed : D)
    (dead lacksPrinciple canRevive : D → Prop)
    (cases : dead animal ∧ dead deed)
    (transfer : ∀ d, dead d → lacksPrinciple d)
    (nature : ∀ d, lacksPrinciple d → ¬ canRevive d) :
    ¬ canRevive animal ∧ ¬ canRevive deed := ⟨nature _ (transfer _ cases.1),nature _ (transfer _ cases.2)⟩

/-- III.89.5, ad 2. In the animal example death concerns the principle of life. The earlier charitable work preserves its origin while an obstacle lies on its agent’s side. Removing that obstacle restores efficacy. -/
theorem an_intrinsic_principle_lost_in_animal_death_and_an_external_obstacle_in_an_agents_history_support_different_inferences
    {W : Type}
    (work : W)
    (origin intervening afterPardon : W → Prop)
    (charitable : origin work)
    (blocked : intervening work)
    (clear : ¬ afterPardon work) :
    ¬ Aquinas.Tertia.meritCanBearFruit origin intervening work ∧ Aquinas.Tertia.meritCanBearFruit origin afterPardon work := Aquinas.Tertia.removing_the_obstacle_restores_an_originally_meritorious_works_capacity_for_its_end W work origin intervening afterPardon charitable blocked clear

/-- III.89.5, arg. 3. A person can recover in less charity. The objection infers that past merit cannot bear fruit by measuring every reward by the final degree alone. -/
theorem a_lesser_final_degree_would_exclude_the_reward_assigned_to_the_old_degree_if_the_two_rewards_were_one_and_the_same
    (initial final essential : Nat)
    (loss : final < initial)
    (metric : essential = final) :
    essential ≠ initial := by
  rw [metric]
  exact Nat.ne_of_lt loss

/-- III.89.5, ad 3. Aquinas assigns essential reward according to charity at the end and accidental joy according to the quality of past works. The two rankings can differ for one penitent. -/
theorem essential_reward_measured_by_final_charity_can_coexist_with_greater_joy_in_works_done_under_an_earlier_greater_charity
    {W : Type}
    (earlier later : W)
    (charity final essential : Nat)
    (joy : W → Nat)
    (former : final < charity)
    (endMeasure : essential = final)
    (works : joy later < joy earlier) :
    essential < charity ∧ joy later < joy earlier := ⟨endMeasure ▸ former,works⟩

/-- III.89.5, s. c.. The gloss on the years consumed by the locust identifies recovered abundance with lost fruit. Aquinas adds an interpretation of this abundance as the merit of good works. -/
theorem joels_restored_abundance_supports_a_recovery_of_merit_on_the_glosss_identification_of_the_lost_fruit
    {F : Type}
    (harvest merit : F)
    (promised restored : F → Prop)
    (joel : promised harvest)
    (gloss : promised harvest → restored harvest)
    (interpretation : harvest = merit) :
    restored merit := interpretation ▸ gloss joel

/-- III.89.5, co.. In answer to an objection from the transience of acts, Aquinas distinguishes execution, enduring acceptance and the agent’s capacity for reward. Apoc. 3 concerns the crown, while the argument for recovery turns on removal of the impediment. -/
theorem continued_divine_acceptance_and_removal_of_the_personal_obstacle_restore_efficacy_to_a_past_charitable_work
    {W : Type}
    (work : W)
    (inCharity accepted earlierObstacle laterObstacle : W → Prop)
    (pardon : Prop)
    (origin : inCharity work)
    (approval : ∀ w, inCharity w → accepted w)
    (interruption : earlierObstacle work)
    (remission : pardon)
    (release : pardon → ¬ laterObstacle work) :
    accepted work ∧ (¬ Aquinas.Tertia.meritCanBearFruit inCharity earlierObstacle work ∧ Aquinas.Tertia.meritCanBearFruit inCharity laterObstacle work) := ⟨approval _ origin,Aquinas.Tertia.removing_the_obstacle_restores_an_originally_meritorious_works_capacity_for_its_end W work inCharity earlierObstacle laterObstacle origin interruption (release remission)⟩

end Aquinas.ThePastActItsAcceptanceAndTheInterruptionOfItsFruit
