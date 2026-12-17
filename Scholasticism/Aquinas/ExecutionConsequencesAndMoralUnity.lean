import Scholasticism.Aquinas.MoralExterior

namespace Aquinas.ExecutionConsequencesAndMoralUnity

/-- I–II.20.4 arg. 1, co., ad 1. Deeds can show a will to observers. Where the only obstacle is impossibility, nonperformance leaves the full will in place and subtracts nothing from either reward or punishment. -/
theorem inability_alone_can_hide_a_complete_will_without_diminishing_its_reward_or_penalty {Case : Type}
    (a : Case)
    (ready blocked omitted involuntary losesReward losesPenalty : Case → Prop)
    (complete : ready a)
    (impediment : blocked a)
    (precludes : ∀ x, blocked x → omitted x)
    (simple : ∀ x, ready x → blocked x → involuntary x)
    (noLoss : ∀ x, involuntary x → ¬ losesReward x ∧ ¬ losesPenalty x) :
    (omitted a ∧ ready a) ∧ (¬ losesReward a ∧ ¬ losesPenalty a) ∧ ¬ (∀ x, omitted x → ¬ ready x) := by
  have guard (loss : Case → Prop) (rule : ∀ x, involuntary x → ¬ loss x) :=
    Aquinas.MoralExterior.involuntary_failure_to_execute ready blocked involuntary loss a complete impediment simple rule
  have miss := precludes a impediment
  exact ⟨⟨miss,complete⟩,⟨guard _ (fun x hx => (noLoss x hx).1),guard _ (fun x hx => (noLoss x hx).2)⟩,fun rule => rule a miss complete⟩

/-- I–II.20.4 co. Countermodels distinguishing renewal, duration and intensity of willing. The illustrative indices only record the differences Aquinas describes. -/
structure VolitionRecord where
  occasions : Nat
  duration : Nat
  intensity : Nat

theorem number_duration_and_intensity_can_each_vary_with_the_other_two_fixed :
    ∃ base renewed prolonged intensified : VolitionRecord,
       (renewed.occasions > base.occasions ∧ renewed.duration = base.duration ∧ renewed.intensity = base.intensity)
     ∧ (prolonged.occasions = base.occasions ∧ prolonged.duration > base.duration ∧ prolonged.intensity = base.intensity)
     ∧ (intensified.occasions = base.occasions ∧ intensified.duration = base.duration ∧ intensified.intensity > base.intensity) := by
  exact ⟨⟨1,1,1⟩,⟨2,1,1⟩,⟨1,2,1⟩,⟨1,1,2⟩,by decide⟩

/-- I–II.20.4 s.c. and co. Readiness must result in performance given the opportunity. Performance reaches the object chosen. Neglect despite opportunity excludes that form of readiness. This explains the point of acting once one has willed. -/
theorem the_opportunity_to_execute_tests_readiness_and_actual_execution_attains_the_chosen_terminus {Case : Type}
    (able idle : Case)
    (ready occasion executes reaches : Case → Prop)
    (settled : ready able)
    (canAct : occasion able ∧ occasion idle)
    (idleOmission : ¬ executes idle)
    (readiness : ∀ x, ready x → occasion x → executes x)
    (fulfilment : ∀ x, executes x → reaches x) :
    (executes able ∧ reaches able) ∧ ¬ ready idle := by
  have act := readiness _ settled canAct.1
  exact ⟨⟨act,fulfilment _ act⟩,fun h => idleOmission (readiness _ h canAct.2)⟩

/-- I–II.20.4 arg. 2–3 and replies. The goodness the deed receives from the intended end is shared. The object under its circumstances has a further goodness also present in the choice of that object. Counting either shared ground twice is unnecessary. -/
theorem derivation_from_the_end_leaves_room_for_the_distinct_good_of_the_chosen_matter {Act Ground : Type}
    (choice deed : Act)
    (aim matter : Ground)
    (under : Act → Ground → Prop)
    (distinct : aim ≠ matter)
    (endChoice : under choice aim)
    (derives : under choice aim → under deed aim)
    (fit : under deed matter)
    (objectChosen : under deed matter → under choice matter) :
    (under choice aim ∧ under deed aim) ∧ (under choice matter ∧ under deed matter) ∧ ¬ (∀ g, under deed g → g = aim) := by
  exact ⟨⟨endChoice,derives endChoice⟩,⟨objectChosen fit,fit⟩,fun only => distinct (only _ fit).symm⟩

/-- I–II.20.5 arg. 1, co., ad 1. Foreseeing the outcome bears on the choice. Even when unforeseen, what ordinarily flows from the act itself characterizes its kind. Rarity by accident can leave an outcome outside both grounds. -/
theorem foreseeing_a_consequence_and_its_flowing_from_the_kind_of_deed_suffice_in_different_cases {Event : Type}
    (anticipated customary unusual : Event)
    (foreseen ordinary incidental counts : Event → Prop)
    (anticipation : foreseen anticipated)
    (normal : ¬ foreseen customary ∧ ordinary customary)
    (rare : ¬ foreseen unusual ∧ incidental unusual)
    (kinds : ∀ x, incidental x → ¬ ordinary x)
    (fromChoice : ∀ x, foreseen x → counts x)
    (fromKind : ∀ x, ordinary x → counts x)
    (necessary : ∀ x, counts x → foreseen x ∨ ordinary x) :
    (counts anticipated ∧ counts customary ∧ ¬ counts unusual) ∧ ¬ (∀ x, counts x → foreseen x) := by
  have chance := Aquinas.MoralExterior.foreseen_regular_and_accidental_outcomes counts foreseen ordinary incidental unusual necessary kinds rare.1 rare.2
  have usual := fromKind _ normal.2
  exact ⟨⟨fromChoice _ anticipation,usual,chance⟩,fun all => normal.1 (all _ usual)⟩

/-- I–II.20.5 co. The agent considers evils that can follow. Deliberate persistence despite them suffices for the comparison even before we know whether the feared event occurs. -/
theorem foreseeing_possible_evils_and_still_choosing_their_cause_exhibits_a_graver_disorder {Agent Event : Type}
    (person : Agent)
    (harm : Event)
    (foresees : Agent → Event → Prop)
    (continues graver : Agent → Prop)
    (occurs : Event → Prop)
    (warning : foresees person harm)
    (persists : continues person)
    (possibleOnly : ¬ occurs harm)
    (disorder : ∀ a e, foresees a e → continues a → graver a) :
    graver person ∧ ¬ (∀ a e, graver a → foresees a e → occurs e) := by
  have g := disorder _ _ warning persists
  exact ⟨g,fun all => possibleOnly (all _ _ g warning)⟩

/-- I–II.20.5 arg. 2 and ad 2. Philippians 4:1 calls the brethren the apostle’s crown. Good action of hearers is a proper fruit of preaching. Intended fruit adds the ground of express direction. -/
theorem the_preachers_fruit_can_count_without_an_express_aim_and_intention_gives_a_second_ground {Fruit : Type}
    (aimed other : Fruit)
    (proper intended credited directed : Fruit → Prop)
    (effects : proper aimed ∧ proper other)
    (intents : intended aimed ∧ ¬ intended other)
    (ordinaryFruit : ∀ x, proper x → credited x)
    (endOfWork : ∀ x, intended x → directed x) :
    (credited aimed ∧ directed aimed ∧ credited other) ∧ ¬ (∀ x, credited x → intended x) := by
  have c := ordinaryFruit _ effects.2
  exact ⟨⟨ordinaryFruit _ effects.1,endOfWork _ intents.1,c⟩,fun all => intents.2 (all _ c)⟩

/-- I–II.20.5 arg. 3 and ad 3. The owner has been warned of the animal’s habit. Leaving it unconfined exposes others to that characteristic risk. The narrated death meets the conditions of the scriptural case. -/
theorem the_warning_about_the_ox_and_its_known_habit_supply_two_grounds_of_imputation
    (warned unconfined habitual death : Prop)
    (foreseen ordinary imputable : Prop)
    (facts : warned ∧ unconfined ∧ habitual ∧ death)
    (notice : warned → habitual → foreseen)
    (danger : habitual → unconfined → ordinary)
    (reckoning : foreseen → ordinary → death → imputable) :
    (foreseen ∧ ordinary) ∧ imputable := by
  obtain ⟨w,u,h,d⟩ := facts
  have f := notice w h
  have r := danger h u
  exact ⟨⟨f,r⟩,reckoning f r d⟩

/-- I–II.20.5 arg. 4 and ad 4. A death following a blow or a sentence can occasion the irregularity discussed here. A pair with the same fault status shows why an inference from this difference of impediment to an increase of fault needs a further premise. -/
theorem a_sacramental_impediment_can_vary_with_the_event_while_the_fault_is_held_fixed {Case Grade : Type}
    (fatal spared : Case)
    (death impeded : Case → Prop)
    (fault : Case → Grade)
    (outcomes : death fatal ∧ ¬ death spared)
    (obstacle : ∀ c, impeded c ↔ death c)
    (same : fault fatal = fault spared) :
    (impeded fatal ∧ ¬ impeded spared) ∧ ¬ (∀ x y, fault x = fault y → (impeded x ↔ impeded y)) := by
  have yes := (obstacle _).2 outcomes.1
  have no : ¬ impeded spared := fun h => outcomes.2 ((obstacle _).1 h)
  exact ⟨⟨yes,no⟩,fun rule => no ((rule _ _ same).1 yes)⟩

/-- I–II.20.5 s.c. The receiver’s sin leaves the giver’s alms good. Patience of the injured person leaves the wrongdoer’s injury evil. Each is a counterinstance to transferring the responding agent’s description back to the first. -/
theorem misused_alms_and_patient_endurance_preserve_the_original_agents_opposite_moral_descriptions {Deed : Type}
    (gift misuse injury patience : Deed)
    (good : Deed → Prop)
    (follows : Deed → Deed → Prop)
    (alms : good gift ∧ ¬ good misuse ∧ follows misuse gift)
    (wrong : ¬ good injury ∧ good patience ∧ follows patience injury) :
    ¬ (∀ x y, follows y x → good y → good x) ∧ ¬ (∀ x y, follows y x → ¬ good y → ¬ good x) := by
  exact ⟨fun all => wrong.1 (all _ _ wrong.2.2 wrong.2.1),fun all => all _ _ alms.2.2 alms.2.1 alms.1⟩

/-- I–II.20.6 arg. 1, co., ad 1. The two moments of a single trip to church share a motion while first vainglory and then service of God specify different acts morally. A moral description depending only on the physical motion cannot recover them both. -/
theorem changing_from_vainglory_to_worship_on_the_same_walk_changes_its_moral_description {Aim Motion Stage : Type}
    (early late : Stage)
    (walk : Motion)
    (vain worship : Aim)
    (motion : Stage → Motion)
    (aim : Stage → Aim)
    (continuous : motion early = walk ∧ motion late = walk)
    (turn : aim early = vain ∧ aim late = worship)
    (opposed : vain ≠ worship) :
    (motion early = motion late ∧ aim early ≠ aim late) ∧ ¬ (∃ f : Motion → Aim, ∀ s, aim s = f (motion s)) := by
  have split := Aquinas.MoralExterior.natural_and_moral_unity motion aim early late walk vain worship continuous turn opposed
  refine ⟨split,?_⟩
  rintro ⟨f,h⟩
  exact split.2 ((h early).trans ((congrArg f split.1).trans (h late).symm))

/-- I–II.20.6 arg. 2, s.c., co. and ad 2. Acting and suffering can be one event in physics. The willing of Christ’s Passion and the willing of the infliction are morally distinct. Contrary evaluations at those different wills are consistent with their exclusion in one moral act. -/
theorem opposites_exclude_each_other_at_one_moral_act_while_one_event_can_involve_two_wills {Act Event : Type}
    (suffering infliction : Act)
    (eventOf : Act → Event)
    (good evil : Act → Prop)
    (oneEvent : eventOf suffering = eventOf infliction)
    (volitions : good suffering ∧ evil infliction)
    (contrary : ∀ a, good a → ¬ evil a) :
    (suffering ≠ infliction ∧ eventOf suffering = eventOf infliction) ∧ ¬ (∃ a, good a ∧ evil a) := by
  exact ⟨⟨fun e => contrary _ (e ▸ volitions.1) volitions.2,oneEvent⟩,fun ⟨a,g,b⟩ => contrary _ g b⟩

/-- I–II.20.6 arg. 3 and ad 3. The work is the master’s insofar as commanded and the servant’s insofar as proceeding from the servant’s will. The bad private intention of the servant cannot by itself make the master’s act bad. -/
theorem a_good_command_and_an_ill_willed_execution_can_share_the_same_work {Contribution Work : Type}
    (order execution : Contribution)
    (work : Contribution → Work)
    (upright illWilled : Contribution → Prop)
    (same : work order = work execution)
    (wills : upright order ∧ illWilled execution)
    (exclusive : ∀ c, upright c → ¬ illWilled c) :
    (illWilled execution ∧ ¬ illWilled order) ∧ ¬ (∀ x y, work x = work y → illWilled y → illWilled x) := by
  have no := exclusive _ wills.1
  exact ⟨⟨wills.2,no⟩,fun all => no (all _ _ same wills.2)⟩

end Aquinas.ExecutionConsequencesAndMoralUnity
