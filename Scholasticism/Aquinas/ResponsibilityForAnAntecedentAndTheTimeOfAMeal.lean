import Scholasticism.Aquinas.TheGravityOfAnOffenseAndPublicGroundsForJudgment

namespace Aquinas.ResponsibilityForAnAntecedentAndTheTimeOfAMeal

/-- III.80.7, arg. 1. The objector cites the image of something honestly discussed while awake recurring in a dream. Its innocence rebuts a universal inference to fault. The prohibition then depends on the kind of impediment at issue. -/
theorem augustines_innocent_dream_example_refutes_the_attribution_of_fault_to_every_such_event
    {E : Type}
    (dream : E)
    (occurs sinful bars : E → Prop)
    (exampleGiven : occurs dream)
    (innocent : ¬ sinful dream)
    (rule : ∀ e, bars e → sinful e) :
    ¬ bars dream ∧ ¬ (∀ e, occurs e → sinful e) := ⟨fun h => innocent (rule _ h),fun h => innocent (h _ exampleGiven)⟩

/-- III.80.7, ad 1. The reply allows a factor of fittingness distinct from the grave fault required for necessary exclusion. The inference is conditional on Aquinas’s normative distinction. -/
theorem the_absence_of_a_necessary_obstacle_does_not_decide_every_question_of_fittingness
    {E : Type}
    (event : E)
    (grave necessarilyBars affectsFittingness : E → Prop)
    (innocence : ¬ grave event)
    (necessity : ∀ e, necessarilyBars e → grave e)
    (consideration : affectsFittingness event) :
    affectsFittingness event ∧ ¬ necessarilyBars event := ⟨consideration,fun h => innocence (necessity _ h)⟩

/-- III.80.7, arg. 2. Gregory leaves the particular case to the couple’s judgment. The objector transfers the absence of a necessary prohibition to an involuntary event. -/
theorem the_argument_from_marriage_uses_a_permission_for_a_defined_innocent_case_and_an_additional_comparison_with_a_dream
    {E : Type}
    (marital dream : E)
    (barred : E → Prop)
    (permission : ¬ barred marital)
    (comparison : barred dream → barred marital) :
    ¬ barred dream := fun h => permission (comparison h)

/-- III.80.7, ad 2. Aquinas takes the comparison with the showbread as a consideration of fittingness and Gregory’s leave to individual judgment as excluding a necessary prohibition in this case. -/
theorem full_permission_and_a_reason_for_recollection_can_coexist_under_the_readings_of_gregory_and_jerome
    {E : Type}
    (innocentCase : E)
    (needsRecollection mustAbstain leftToJudgment : E → Prop)
    (consideration : needsRecollection innocentCase)
    (permission : leftToJudgment innocentCase)
    (limit : ∀ e, leftToJudgment e → ¬ mustAbstain e) :
    needsRecollection innocentCase ∧ ¬ (∀ e, needsRecollection e → mustAbstain e) := ⟨consideration,fun h => limit _ permission (h _ consideration)⟩

/-- III.80.7, arg. 3. The objection uses Gregory’s account of conditions in which an older exclusion does not govern Christian admission. The additional rule concerns all conditions of the same bodily class. -/
theorem transferring_the_release_from_older_ritual_impediments_to_every_case_requires_an_unqualified_rule_for_bodily_conditions
    {E : Type}
    (event : E)
    (bodily excludes : E → Prop)
    (classification : bodily event)
    (comparison : ∀ e, bodily e → ¬ excludes e) :
    ¬ excludes event := comparison _ classification

/-- III.80.7, ad 3. Aquinas distinguishes a lasting condition from a passing disturbance in his account of fittingness. The exclusion under the earlier figure cannot simply be carried over in every case. -/
theorem spiritual_interpretation_of_the_older_figure_can_remove_its_continuing_legal_ban_while_a_temporary_condition_has_a_different_status
    {E : Type}
    (enduring passing : E)
    (oldBar fittingToWait : E → Prop)
    (earlier : oldBar enduring)
    (lasting : ¬ fittingToWait enduring)
    (transient : fittingToWait passing) :
    (oldBar enduring ∧ ¬ fittingToWait enduring) ∧ passing ≠ enduring := ⟨⟨earlier,lasting⟩,fun h => lasting (h ▸ transient)⟩

/-- III.80.7, arg. 4. The objection distinguishes venial fault and repentance after a grave fault, then transfers the absence of outstanding guilt to the absence of any reason to defer. -/
theorem removal_of_a_prior_fault_exhausts_all_impediments_only_if_no_other_kind_of_effect_survives
    {E : Type}
    (event : E)
    (guilt impediment : E → Prop)
    (remitted : ¬ guilt event)
    (exhaustion : ∀ e, impediment e → guilt e) :
    ¬ impediment event := fun h => remitted (exhaustion _ h)

/-- III.80.7, ad 4. The reply distinguishes what contrition and confession remove from the persisting effects which bear on recollection. -/
theorem remission_of_guilt_can_precede_the_end_of_a_lingering_distraction
    {T : Type}
    (after : T)
    (remitted guilty distracted : T → Prop)
    (penance : remitted after)
    (remission : ∀ t, remitted t → ¬ guilty t)
    (remaining : distracted after) :
    (distracted after ∧ ¬ guilty after) ∧ ¬ (∀ t, distracted t → guilty t) := by
  have no := remission _ penance
  exact ⟨⟨remaining,no⟩,fun h => no (h _ remaining)⟩

/-- III.80.7, arg. 5. The objector ranks homicide above a sexual fault and reasons from the absence of a ban following a dream of the former. This treats dream content as controlling the rank. -/
theorem ranking_wrongful_deeds_carries_over_to_dreams_only_if_dreaming_of_a_deed_inherits_its_rank_as_an_impediment
    {E : Type}
    (higher lower : E)
    (graver : E → E → Prop)
    (dreamBars : E → Prop)
    (ranking : graver higher lower)
    (countercase : ¬ dreamBars higher)
    (transfer : ∀ x y, graver x y → dreamBars y → dreamBars x) :
    ¬ dreamBars lower := fun h => countercase (transfer _ _ ranking h)

/-- III.80.7, ad 5. Aquinas grants that even a dream of homicide may occasion a necessary impediment by reason of a prior grave fault. The depicted act alone does not show that prior fault. -/
theorem the_kind_of_act_depicted_in_a_dream_and_the_prior_cause_of_that_dream_are_distinct_objects_of_moral_assessment
    {E : Type}
    (innocent culpable : E)
    (sameContent : E → E → Prop)
    (priorGrave obstacle : E → Prop)
    (similar : sameContent innocent culpable)
    (sources : ¬ priorGrave innocent ∧ priorGrave culpable)
    (rule : ∀ e, obstacle e ↔ priorGrave e) :
    sameContent innocent culpable ∧ ¬ obstacle innocent ∧ obstacle culpable := ⟨similar,fun h => sources.1 ((rule _).mp h),(rule _).mpr sources.2⟩

/-- III.80.7, s. c.. Leviticus 15 sets a temporal limit for ritual uncleanness. The argument needs a rule applying that condition to the sacrament. The reply reads the ancient rule figuratively. -/
theorem the_levitical_exclusion_applies_to_christian_communion_only_given_a_bridge_between_the_two_disciplines
    {P : Type}
    (person : P)
    (underOldRule excluded : P → Prop)
    (leviticus : underOldRule person)
    (transfer : ∀ p, underOldRule p → excluded p) :
    excluded person := transfer _ leviticus

/-- III.80.7, co.. The determination directs moral judgment to the freely adopted cause. For fittingness it considers distraction and also a need that can override delay. Cassian’s narrative supplies a concrete case. -/
theorem a_passive_event_without_a_grave_antecedent_can_still_be_considered_for_recollection_without_necessitating_exclusion
    {E : Type}
    (event : E)
    (involuntary grave bars counselsDelay need mayProceed : E → Prop)
    (occurrence : involuntary event)
    (noCulpableCause : ¬ grave event)
    (necessary : ∀ e, bars e → grave e)
    (delay : counselsDelay event)
    (urgent : need event)
    (exceptionRule : ∀ e, need e → ¬ bars e → mayProceed e) :
    (involuntary event ∧ ¬ bars event) ∧ counselsDelay event ∧ mayProceed event := by
  have scope := Aquinas.Tertia.an_involuntary_event_without_a_grave_cause_does_not_establish_a_necessary_obstacle E event involuntary grave bars occurrence noCulpableCause necessary
  exact ⟨scope,delay,exceptionRule _ urgent scope.2⟩

/-- III.80.8, arg. 1. The accounts in Luke and 1 Corinthians give an order of events. An inference to a universal liturgical prescription needs another premise. -/
theorem requiring_the_order_of_the_last_supper_today_presupposes_that_the_order_of_institution_binds_subsequent_celebrations
    {E : Type}
    (order : E)
    (atInstitution commanded : E → Prop)
    (history : atInstitution order)
    (imitation : ∀ e, atInstitution e → commanded e) :
    commanded order := imitation _ history

/-- III.80.8, ad 1. Augustine assigns significance to Christ’s final gift before departure and leaves later regulation to the apostles. A historical order can thus remain meaningful without binding all future cases. -/
theorem the_memorial_purpose_of_the_order_at_the_last_supper_is_compatible_with_a_later_apostolic_settlement_of_the_order
    {E : Type}
    (order : E)
    (observed memorable universallyRequired : E → Prop)
    (supper : observed order)
    (purpose : ∀ e, observed e → memorable e)
    (reservation : ¬ universallyRequired order) :
    memorable order ∧ ¬ (∀ e, observed e → universallyRequired e) := ⟨purpose _ supper,fun h => reservation (h _ supper)⟩

/-- III.80.8, arg. 2. The objection takes the instruction to the hungry in 1 Corinthians 11 as permission for a second act at the gathering. -/
theorem the_permission_to_eat_at_home_leads_to_a_subsequent_communion_only_on_a_sequential_reading_of_paul
    {P : Type}
    (person : P)
    (atHome laterReceives : P → Prop)
    (firstAct : atHome person)
    (sequenceRule : ∀ p, atHome p → laterReceives p) :
    laterReceives person := sequenceRule _ firstAct

/-- III.80.8, ad 2. On the gloss Aquinas uses, a person unwilling to wait for the others eats ordinary food at home and omits this communion. -/
theorem the_glosss_alternative_for_the_impatient_does_not_license_both_the_meal_at_home_and_communion_in_the_same_case
    {P : Type}
    (person : P)
    (impatient eatsHome communes : P → Prop)
    (condition : impatient person)
    (gloss : ∀ p, impatient p → eatsHome p ∧ ¬ communes p) :
    ¬ (∀ p, eatsHome p → communes p) := by
  have pair := gloss _ condition
  exact fun h => pair.2 (h _ pair.1)

/-- III.80.8, arg. 3. The text ascribed to Carthage distinguishes the anniversary of the supper. Its temporal jurisdiction matters to the inference. -/
theorem a_named_anniversary_exception_yields_a_present_permission_only_if_that_conciliar_exception_remains_in_force
    {D : Type}
    (anniversary : D)
    (former nowPermitted : D → Prop)
    (canon : former anniversary)
    (continuing : ∀ d, former d → nowPermitted d) :
    nowPermitted anniversary := continuing _ canon

/-- III.80.8, ad 3. Augustine reports observance in some places, while Aquinas gives his own judgment about the practice’s later normative status. -/
theorem the_earlier_anniversary_custom_can_be_attested_even_after_its_abrogation
    {R : Type}
    (anniversary : R)
    (onceObserved abrogated obligatory : R → Prop)
    (earlier : onceObserved anniversary)
    (now : abrogated anniversary)
    (effect : ∀ r, abrogated r → ¬ obligatory r) :
    onceObserved anniversary ∧ ¬ obligatory anniversary := ⟨earlier,effect _ now⟩

/-- III.80.8, arg. 4. Aquinas’s objector takes items compatible with ordinary fasting and sobriety as compatible with reception. The reply distinguishes the two kinds of fast. -/
theorem not_breaking_a_disciplinary_fast_would_preserve_eucharistic_eligibility_only_if_the_two_rules_fixed_the_same_condition
    {E : Type}
    (item : E)
    (breaksCommon breaksEucharistic : E → Prop)
    (common : ¬ breaksCommon item)
    (coincidence : ∀ e, breaksEucharistic e → breaksCommon e) :
    ¬ breaksEucharistic item := fun h => common (coincidence _ h)

/-- III.80.8, ad 4. Aquinas distinguishes the mode of consumption from nutritive value and from incidental residue. The model reconstructs this historical criterion. -/
theorem what_is_taken_as_food_and_what_is_incidentally_swallowed_can_have_different_status_under_the_same_historical_fast
    {E : Type}
    (deliberate incidental : E)
    (asFood bars : E → Prop)
    (mode : asFood deliberate ∧ ¬ asFood incidental)
    (criterion : ∀ e, bars e ↔ asFood e) :
    (bars deliberate ∧ ¬ bars incidental) ∧ deliberate ≠ incidental := by
  have yes := (criterion _).mpr mode.1
  have no : ¬ bars incidental := fun h => mode.2 ((criterion _).mp h)
  exact ⟨⟨yes,no⟩,fun h => no (h ▸ yes)⟩

/-- III.80.8, arg. 5. The objection compares a longer interval after a morning meal with a shorter one after a night meal. It depends on treating elapsed time as decisive. -/
theorem a_comparison_by_elapsed_time_would_govern_eligibility_if_recovery_of_sobriety_exhausted_the_disciplinary_rule
    {E : Type}
    (later earlier : E)
    (longer : E → E → Prop)
    (mayReceive : E → Prop)
    (interval : longer later earlier)
    (precedent : mayReceive earlier)
    (monotone : ∀ x y, longer x y → mayReceive y → mayReceive x) :
    mayReceive later := monotone _ _ interval precedent

/-- III.80.8, ad 5. Aquinas explicitly invokes the Roman day starting at midnight. Rest and digestion can bear separately on recollection. An unlimited prior-food condition would bar everyone who had ever eaten. -/
theorem a_civil_day_boundary_and_elapsed_time_since_food_are_different_criteria_for_eligibility
    {T D : Type}
    (meal reception : T)
    (day : T → D)
    (prior : T → T → Prop)
    (sameDayMeal : T → T → Prop)
    (earlier : prior meal reception)
    (different : day meal ≠ day reception)
    (rule : ∀ a b, sameDayMeal a b ↔ prior a b ∧ day a = day b) :
    prior meal reception ∧ ¬ sameDayMeal meal reception := ⟨earlier,fun h => different (((rule _ _).mp h).2)⟩

/-- III.80.8, arg. 6. The objection denies that the sacrament loses dignity after reception. Its conclusion needs a symmetric rule for the times preceding and following reception. -/
theorem equal_reverence_before_and_after_the_rite_determines_equal_fasting_rules_only_if_reverence_is_the_sole_relevant_consideration
    {T : Type}
    (prior later : T)
    (equalReverence : T → T → Prop)
    (foodPermitted : T → Prop)
    (dignity : equalReverence later prior)
    (subsequent : foodPermitted later)
    (symmetry : ∀ a b, equalReverence a b → foodPermitted a → foodPermitted b) :
    foodPermitted prior := symmetry _ _ dignity subsequent

/-- III.80.8, ad 6. The reply centers recollection at the moment of receiving and mentions the succeeding prayer and the earlier longer discipline for ministers. Its antecedent and subsequent circumstances therefore differ. -/
theorem preparation_for_reception_and_a_subsequent_thanksgiving_allow_for_an_asymmetric_rule_despite_continuing_reverence
    {T : Type}
    (before after : T)
    (revered prepares : T → Prop)
    (dignity : revered before ∧ revered after)
    (timeOrder : prepares before ∧ ¬ prepares after) :
    (revered before ∧ prepares before) ∧ (revered after ∧ ¬ prepares after) ∧ before ≠ after := ⟨⟨dignity.1,timeOrder.1⟩,⟨dignity.2,timeOrder.2⟩,fun h => timeOrder.2 (h ▸ timeOrder.1)⟩

/-- III.80.8, s. c.. The letter to Januarius interprets the common order as honoring the sacrament. The proposition concerns the relative place of the two foods within its scope. -/
theorem augustines_precedence_rule_gives_the_ordinary_order_of_foods_on_a_day_on_which_both_are_received
    {D F : Type}
    (day : D)
    (meal ordinary : F)
    (observed : D → Prop)
    (precedes : D → F → F → Prop)
    (custom : observed day)
    (precedence : ∀ d, observed d → precedes d meal ordinary) :
    precedes day meal ordinary := precedence _ custom

/-- III.80.8, co.. Aquinas distinguishes prohibition by ecclesiastical rule from moral contradiction of the signified good. Honor, the signification of primacy and order at the gathering support the ordinary rule. The urgent case supplies its exception. -/
theorem the_exception_for_viaticum_limits_a_disciplinary_fast_without_treating_prior_food_as_an_intrinsic_contradiction_of_union
    {P : Type}
    (dying : P)
    (ate needsViaticum mayReceive : P → Prop)
    (food : ate dying)
    (danger : needsViaticum dying)
    (exceptionRule : ∀ p, needsViaticum p → mayReceive p) :
    mayReceive dying ∧ ¬ (∀ p, ate p → ¬ mayReceive p) := ⟨exceptionRule _ danger,Aquinas.Tertia.viaticum_supplies_an_exception_to_an_ordinary_fasting_requirement P dying ate needsViaticum mayReceive food danger exceptionRule⟩

end Aquinas.ResponsibilityForAnAntecedentAndTheTimeOfAMeal
