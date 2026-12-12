import Scholasticism.Aquinas.WhenAFaultIsAlsoCalledAPenalty

namespace Aquinas.DurationOfTheActAndThePrincipleOfRepair

/-- I-II.87.3, arg. 1. Isaiah supplies the image of measure. The objector adds equality in the duration of the wrongful act and its punishment. -/
theorem measure_for_measure_yields_equal_duration_only_after_duration_is_selected_as_the_dimension_of_comparison
    {X D : Type}
    (act penalty : X)
    (duration : X → D)
    (finite : D → Prop)
    (brief : finite (duration act))
    (temporalParity : duration penalty = duration act) :
    finite (duration penalty) := temporalParity.symm ▸ brief

/-- I-II.87.3, ad 1. Augustine distinguishes the time taken by an act from continuing exclusion. Gregory adds the difference between the end of a life and the end a will continues to prefer. -/
theorem a_brief_deed_and_a_lasting_exclusion_can_be_proportionate_in_gravity_without_being_equal_in_time
    {X D : Type}
    (deed exclusion : X)
    (duration : X → D)
    (brief : D → Prop)
    (fits : X → X → Prop)
    (actTime : brief (duration deed))
    (effectTime : ¬ brief (duration exclusion))
    (judgment : fits exclusion deed) :
    (fits exclusion deed ∧ duration exclusion ≠ duration deed) ∧ ¬ (∀ x y, fits x y → duration x = duration y) := by
  have diff := fun (eq : duration exclusion = duration deed) => effectTime (eq.symm ▸ actTime)
  exact ⟨⟨judgment,diff⟩,fun all => diff (all _ _ judgment)⟩

/-- I-II.87.3, arg. 2. The objection interprets punishment as medicine for the recipient. A course limited by recovery has an endpoint when that recovery is achieved. -/
theorem a_course_of_medicine_ends_at_its_goal_if_its_continuation_is_wholly_governed_by_the_patients_recovery
    {P T : Type}
    (patient : P)
    (recovered continues reachesEnd : P → T → Prop)
    (time : T)
    (recovery : recovered patient time)
    (endOnRecovery : ∀ p t, recovered p t → reachesEnd p t)
    (completed : ∀ p t, reachesEnd p t → ¬ continues p t) :
    ¬ continues patient time := completed _ _ (endOnRecovery _ _ recovery)

/-- I-II.87.3, ad 2. Proverbs 19:25 assigns the gain in understanding to an observer. The argument distinguishes correction of this person from recovery of the person being punished. -/
theorem the_medicinal_effect_of_a_public_judgment_can_belong_to_a_witness_who_is_distinct_from_the_recipient
    {P : Type}
    (witness recipient : P)
    (observes learns improved : P → Prop)
    (exampleSeen : observes witness)
    (lesson : ∀ p, observes p → learns p)
    (correction : ∀ p, learns p → improved p)
    (noRecovery : ¬ improved recipient) :
    (improved witness ∧ ¬ improved recipient) ∧ witness ≠ recipient := by
  have o := correction _ (lesson _ exampleSeen)
  exact ⟨⟨o,noRecovery⟩,fun eq => noRecovery (eq ▸ o)⟩

/-- I-II.87.3, arg. 3. Wisdom 1:13 excludes delight in destruction. The objection needs a premise identifying persistent willing with delight in the painful object itself. -/
theorem wisdoms_exclusion_of_delight_in_perdition_excludes_enduring_judgment_only_if_it_is_willed_for_the_suffering_itself
    (perpetual delightsInRuin : Prop)
    (wisdom : ¬ delightsInRuin)
    (assumptionOfObjection : perpetual → delightsInRuin) :
    ¬ perpetual := fun h => wisdom (assumptionOfObjection h)

/-- I-II.87.3, ad 3. The reply distinguishes the object in which the judge delights from the burden the order calls for. -/
theorem willing_the_order_of_a_just_judgment_does_not_transfer_the_object_of_delight_to_the_suffering_it_orders
    {G : Type}
    (order loss : G)
    (delights : G → Prop)
    (callsFor : G → G → Prop)
    (justice : delights order)
    (relation : callsFor order loss)
    (wisdom : ¬ delights loss) :
    (order ≠ loss ∧ callsFor order loss) ∧ ¬ (∀ x y, delights x → callsFor x y → delights y) := ⟨⟨fun eq => wisdom (eq ▸ justice),relation⟩,fun all => wisdom (all _ _ justice relation)⟩

/-- I-II.87.3, arg. 4. Punishment is taken to be foreign to the sufferer’s nature. The objector needs the finitude rule under that same description. -/
theorem inferring_finite_duration_from_incidentality_requires_a_rule_about_the_same_relation_in_which_the_penalty_is_incidental
    {E : Type}
    (pain : E)
    (foreignToNature finiteDuration : E → Prop)
    (unnatural : foreignToNature pain)
    (rule : ∀ e, foreignToNature e → finiteDuration e) :
    finiteDuration pain := rule _ unnatural

/-- I-II.87.3, ad 4. The relation to the subject’s nature differs from the relation to the absence of proper order. The latter controls the conditional duration. -/
theorem what_is_incidental_to_a_natures_ordinary_good_can_follow_from_a_persisting_disorder_during_every_time_it_persists
    {T : Type}
    (disordered liable : T → Prop)
    (unwantedByNature : Prop)
    (burden : unwantedByNature)
    (disorderPersists : ∀ t, disordered t)
    (justice : ∀ t, disordered t → liable t) :
    unwantedByNature ∧ (∀ t, liable t) := ⟨burden,fun t => justice _ (disorderPersists t)⟩

/-- I-II.87.3, s. c.. Matthew 25:46 speaks of enduring punishment and Mark 3:29 of an offense lacking remission. The texts need not identify every recipient in the two statements. -/
theorem the_judgment_in_matthew_and_the_warning_of_nonremission_in_mark_support_an_existential_counterexample_to_universal_remission
    {P : Type}
    (judged blasphemer : P)
    (enduring punished remitted : P → Prop)
    (matthew : punished judged ∧ enduring judged)
    (mark : ¬ remitted blasphemer) :
    ((∃ p, punished p ∧ enduring p) ∧ ¬ (∀ p, remitted p)) ∧ ¬ (∀ p, punished p → ¬ enduring p) := ⟨⟨⟨judged,matthew⟩,fun all => mark (all _)⟩,fun all => all _ matthew.1 matthew.2⟩

/-- I-II.87.3, co.. The conclusion is qualified by the resources of the disordered will. Loss of charity removes its principle of repair while divine restoration remains possible. -/
theorem the_loss_of_the_principle_of_internal_repair_can_leave_an_enduring_debt_even_where_repair_by_divine_power_remains_possible
    {A : Type}
    (fault : A)
    (aversion losesCharity internal enduring divineRepairPossible : A → Prop)
    (away : aversion fault)
    (endPrinciple : ∀ a, aversion a → losesCharity a)
    (loss : ∀ a, losesCharity a → ¬ internal a)
    (durationRule : ∀ a, aversion a → ¬ internal a → enduring a)
    (power : divineRepairPossible fault) :
    (enduring fault ∧ ¬ internal fault ∧ divineRepairPossible fault) ∧ ¬ (∀ a, enduring a → ¬ divineRepairPossible a) := by
  have d := Aquinas.MoralPenalDebt.aversion_from_the_last_end_removes_the_internal_principle_of_repair aversion losesCharity internal enduring fault away endPrinciple loss durationRule
  exact ⟨⟨d,loss _ (endPrinciple _ away),power⟩,fun all => all _ d power⟩

end Aquinas.DurationOfTheActAndThePrincipleOfRepair
