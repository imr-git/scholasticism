import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments
import Scholasticism.Aquinas.EnactedFiguresAndTheSignsOfRising

namespace Aquinas.TheTwoOrdersOfResurrectionAndTheirCause

/-- III.56.1, arg. 1. The objection infers simultaneity from sufficiency. This requires that a sufficient cause present at a time produce the effect at that very time. -/
theorem a_sufficient_cause_would_require_immediate_universal_resurrection_if_its_time_were_fixed_by_the_causes_presence
    {T : Type}
    (easter : T)
    (causePresent allRaised : T → Prop)
    (effective : causePresent easter)
    (simultaneous : ∀ t, causePresent t → allRaised t) :
    allRaised easter := simultaneous _ effective

/-- III.56.1, ad 1. The Word acts by will. On the appointed order, mortal conformity to the Passion precedes bodily participation in resurrection. A general condition fixing the effect at the time of its cause is incompatible with that temporal order. -/
theorem a_divinely_appointed_future_time_for_the_effect_need_not_be_the_time_of_the_instruments_own_rising
    {T : Type}
    (easter later : T)
    (effectAt : T → Prop)
    (decree : effectAt later)
    (timing : ∀ t, effectAt t → t = later)
    (sequence : easter ≠ later) :
    effectAt later ∧ ¬ effectAt easter := ⟨decree,fun h => sequence (timing _ h)⟩

/-- III.56.1, arg. 2. The objector holds that justice could vindicate the body together with the soul even if Christ had never risen. The inference excludes a cause only under a rule making that cause indispensable in every possible order. -/
theorem the_possibility_of_justice_in_another_order_would_exclude_instrumental_causation_only_if_causation_required_absolute_necessity
    {W : Type}
    (other : W)
    (justOutcome usesThisInstrument : W → Prop)
    (justice : justOutcome other)
    (absence : ¬ usesThisInstrument other) :
    ¬ (∀ w, justOutcome w → usesThisInstrument w) := fun all => absence (all _ justice)

/-- III.56.1, ad 2. Aquinas invokes the distinction from III.46.2 between divine power and a fixed decree. The alternative order is possible but does not retain the same decree. In the order actually chosen the divine agent works through the resurrection. -/
theorem the_possibility_of_another_order_of_deliverance_does_not_cancel_the_instrument_chosen_in_this_order
    {W : Type}
    (alternative actual : W)
    (possible other keepsDecree usesInstrument : W → Prop)
    (power : possible alternative)
    (alternativeWay : other alternative)
    (exclusion : ∀ w, other w → ¬ usesInstrument w)
    (appointed : ∀ w, keepsDecree w → usesInstrument w)
    (actualDecree : keepsDecree actual) :
    (possible alternative ∧ ¬ keepsDecree alternative) ∧ usesInstrument actual := ⟨Aquinas.Tertia.alternative_deliverance_is_consistent_with_power_but_not_with_the_same_fixed_decree W alternative possible other keepsDecree usesInstrument power alternativeWay exclusion appointed,appointed _ actualDecree⟩

/-- III.56.1, arg. 3. The objection separately excludes exemplarity, efficient action and merit. For the middle exclusion it offers only bodily contact or the spiritual contact of faith and charity. Someone lacking both would on those assumptions fall outside the action of the resurrection. -/
theorem limiting_all_efficient_contact_to_local_touch_or_faith_would_exclude_a_distant_unbelieving_recipient
    {P : Type}
    (distant : P)
    (touched believes affected : P → Prop)
    (localAbsence : ¬ touched distant)
    (unbelief : ¬ believes distant)
    (disjunction : ∀ p, affected p → touched p ∨ believes p) :
    ¬ affected distant := fun h => (disjunction _ h).elim localAbsence unbelief

/-- III.56.1, ad 3. The gloss on the firstfruits, already used in III.53.3, gives both temporal priority and preeminence. Aquinas bases exemplarity on perfection and assigns the bodily resurrection of good and bad alike to divine efficient power. The scope of conformity to Christ in glory is narrower. -/
theorem priority_in_dignity_supplies_the_ground_of_exemplarity_while_efficiency_reaches_people_who_do_not_share_the_glorious_exemplar
    {P : Type}
    (christ unjust : P)
    (firstfruits inTime inRank raised conformed : P → Prop)
    (paul : firstfruits christ)
    (timeRule : ∀ p, firstfruits p → inTime p)
    (rankRule : ∀ p, firstfruits p → inRank p)
    (judgment : raised unjust)
    (lacksGlory : ¬ conformed unjust) :
    (inTime christ ∧ inRank christ) ∧ ¬ (∀ p, raised p → conformed p) := ⟨Aquinas.TheSensesOfRisingItsDateAndItsAgent.the_firstfruits_gloss_assigns_priority_in_dignity_as_well_as_time christ firstfruits inTime inRank paul timeRule rankRule,fun all => lacksGlory (all _ judgment)⟩

/-- III.56.1, arg. 4. The objection equates removing death and restoring life. Even if Christ’s death thereby has a causal role in restoration, the exclusion of the Resurrection needs uniqueness of cause. -/
theorem assigning_the_restoration_of_life_to_christs_death_would_exclude_his_rising_only_if_the_causal_role_were_unique
    {E : Type}
    (passion resurrection : E)
    (restores : E → Prop)
    (death : restores passion)
    (distinct : passion ≠ resurrection)
    (onlyOne : ∀ a b, restores a → restores b → a = b) :
    ¬ restores resurrection := fun h => distinct (onlyOne _ _ death h)

/-- III.56.1, ad 4. In virtue of divine power, both death and resurrection can contribute to restored life. In exemplarity, leaving mortal life corresponds to the removal of death and entering immortal life to the restoration of life. The Passion also has the character of merit. -/
theorem death_and_rising_can_share_efficient_effects_while_their_exemplary_correspondences_are_distinct
    {E : Type}
    (passion rising lossOfDeath newLife : E)
    (causes models : E → E → Prop)
    (first : causes passion newLife)
    (second : causes rising newLife)
    (departure : models passion lossOfDeath)
    (entry : models rising newLife)
    (differentEvents : passion ≠ rising) :
    (∃ a b, a ≠ b ∧ causes a newLife ∧ causes b newLife) ∧ models passion lossOfDeath ∧ models rising newLife := ⟨⟨passion,rising,differentEvents,first,second⟩,departure,entry⟩

/-- III.56.1, s. c.. The gloss specifies efficient causation within Paul’s argument from Christ’s rising to the rising of the dead. Its attribution is the article’s authority premise. -/
theorem the_gloss_on_first_corinthians_assigns_efficiency_to_christs_resurrection_for_ours
    {E : Type}
    (christ ours : E)
    (efficient causal : E → E → Prop)
    (gloss : efficient christ ours)
    (inclusion : ∀ a b, efficient a b → causal a b) :
    causal christ ours := inclusion _ _ gloss

/-- III.56.2, arg. 1. The quotation assigned to Augustine opposes the immediate source of spiritual participation to the economy in which bodies rise. The objection takes that as prohibiting any human instrumental action on souls. -/
theorem distinguishing_human_dispensation_from_divine_substance_would_preclude_a_human_instrument_only_on_an_exclusive_causal_reading
    {E : Type}
    (rising : E)
    (human divineByNature quickensSoul : E → Prop)
    (economy : human rising)
    (distinction : ∀ e, human e → ¬ divineByNature e)
    (restriction : ∀ e, quickensSoul e → divineByNature e) :
    ¬ quickensSoul rising := fun h => distinction _ economy (restriction _ h)

/-- III.56.2, ad 1. Aquinas reads Augustine’s statement as naming the good whose participation makes a soul just or blessed. Christ’s created soul cannot be substituted for divine goodness in that relation. This leaves open the instrumental action of his humanity. -/
theorem the_good_in_which_a_soul_participates_and_the_instrument_through_which_it_is_quickened_have_different_roles
    {E : Type}
    (god createdSoul : E)
    (makesBlessedByParticipation actsInstrumentally : E → Prop)
    (participation : makesBlessedByParticipation god)
    (distinction : ¬ makesBlessedByParticipation createdSoul)
    (economy : actsInstrumentally createdSoul) :
    god ≠ createdSoul ∧ ¬ (∀ e, actsInstrumentally e → makesBlessedByParticipation e) := ⟨fun same => distinction (same ▸ participation),fun all => distinction (all _ economy)⟩

/-- III.56.2, arg. 2. The objection takes Christ’s resurrection as bodily and attributes to it the limit of bodily power on spirits. Its conclusion about all agency requires that every effect of the event be explained by that power alone. -/
theorem the_inability_of_a_body_as_such_to_quicken_a_spirit_would_exclude_only_action_by_its_own_bodily_power
    {E : Type}
    (rising : E)
    (byBody quickensSoul : E → Prop)
    (limit : ¬ byBody rising)
    (reduction : ∀ e, quickensSoul e → byBody e) :
    ¬ quickensSoul rising := fun h => limit (reduction _ h)

/-- III.56.2, ad 2. The risen body does not possess by its own nature the power of justifying a soul. Aquinas applies the earlier rule of instrumental action in III.43.2 to the risen humanity and the divine power acting through it. -/
theorem the_souls_renewal_can_be_attributed_to_the_risen_humanity_through_the_power_of_the_divinity_to_which_it_is_united
    {E : Type}
    (risenHumanity divinity renewal : E)
    (instrumentOf produces : E → E → Prop)
    (native : E → E → Prop)
    (union : instrumentOf risenHumanity divinity)
    (principal : produces divinity renewal)
    (transmission : ∀ x y z, instrumentOf x y → produces y z → produces x z)
    (limit : ¬ native risenHumanity renewal) :
    (produces risenHumanity renewal ∧ produces divinity renewal) ∧ ¬ native risenHumanity renewal := ⟨Aquinas.Tertia.instrumental_human_action_does_not_displace_the_principal_divine_cause E risenHumanity divinity renewal instrumentOf produces union principal transmission,limit⟩

/-- III.56.2, arg. 3. The objection cites the Latin of 1 Corinthians 15:51 and Matthew 25. Lombard IV.43.6 reports Augustine’s conditional way of reading the Pauline universal, including people living at the summons. On that interpretation one who lacks spiritual renewal still belongs to the extension of bodily rising. -/
theorem universal_bodily_rising_and_the_exclusion_of_some_from_spiritual_renewal_do_not_give_the_two_effects_identical_scope
    {P : Type}
    (excluded : P)
    (living earlierDead dies rises renewed : P → Prop)
    (division : ∀ p, living p ∨ earlierDead p)
    (atSummons : ∀ p, living p → dies p)
    (previously : ∀ p, earlierDead p → dies p)
    (revival : ∀ p, dies p → rises p)
    (matthew : ¬ renewed excluded) :
    (∀ p, rises p) ∧ ¬ (∀ p, rises p → renewed p) := by
  have universal := Lombard.those_alive_at_the_last_summons_can_share_in_a_universal_resurrection_if_they_die_in_the_rapture living earlierDead dies rises division atSummons previously revival
  exact ⟨fun p => (universal p).2,fun all => matthew (all _ (universal _).2)⟩

/-- III.56.2, ad 3. Bodily rising orders each person to judgment, whether the issue is reward or punishment. Spiritual renewal belongs to justification. Aquinas assigns universal scope to judgment, which gives no rule moving every judged person into the extension of justification. -/
theorem the_universal_reach_of_judgment_does_not_require_universal_justification
    {P : Type}
    (excluded : P)
    (judged justified risesBodily : P → Prop)
    (general : ∀ p, judged p)
    (order : ∀ p, judged p → risesBodily p)
    (lack : ¬ justified excluded) :
    (∀ p, risesBodily p) ∧ (∃ p, judged p ∧ ¬ justified p) := ⟨fun p => order _ (general p),⟨excluded,general _,lack⟩⟩

/-- III.56.2, arg. 4. Revelation 1 gives the Passion a role in remission. Identifying spiritual resurrection with remission and supposing exclusivity would rule out the other cause. The answer questions that compressed account of justification. -/
theorem the_apocalypses_attribution_of_the_washing_away_of_sin_to_christs_blood_does_not_by_itself_exclude_another_cause
    {E : Type}
    (passion rising : E)
    (remits : E → Prop)
    (apocalypse : remits passion)
    (distinction : passion ≠ rising)
    (exclusive : ∀ x y, remits x → remits y → x = y) :
    ¬ remits rising := fun h => distinction (exclusive _ _ apocalypse h)

/-- III.56.2, ad 4. Aquinas distinguishes the removal of guilt and the beginning of new life by grace. Death and rising separately figure these two aspects in Romans 4:25. The efficient attribution to divine power can extend both events to both effects. -/
theorem remission_and_newness_of_life_have_distinct_exemplars_within_one_justification
    {E : Type}
    (passion rising remission newLife : E)
    (causes models : E → E → Prop)
    (both : ∀ e, e = passion ∨ e = rising → causes e remission ∧ causes e newLife)
    (first : models passion remission)
    (second : models rising newLife) :
    (causes passion newLife ∧ causes rising remission) ∧ models passion remission ∧ models rising newLife := ⟨⟨(both _ (Or.inl rfl)).2,(both _ (Or.inr rfl)).1⟩,first,second⟩

/-- III.56.2, s. c.. Romans 4:25 names our justification. The gloss distinguishes present spiritual rising from future bodily rising. Under that temporal distinction both effects can be named without conflating their times. -/
theorem the_psalm_gloss_and_romans_assign_effects_to_soul_and_body_at_different_times
    {T : Type}
    (now future : T)
    (soulEffect bodyEffect : T → Prop)
    (gloss : soulEffect now ∧ bodyEffect future)
    (futureTime : future ≠ now) :
    ∃ t u, t ≠ u ∧ soulEffect t ∧ bodyEffect u := ⟨now,future,Ne.symm futureTime,gloss⟩

end Aquinas.TheTwoOrdersOfResurrectionAndTheirCause
