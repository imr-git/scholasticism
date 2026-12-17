import Scholasticism.Aquinas.CharityTheLimitsOfHumanJudgmentAndWitnessByDeedsDisputed

namespace Aquinas.TheOrderOfFearConsentAndChoiceUnderPressureDisputed

/-- II-II.125.1, arg. 1. The objector treats fear as a passion and applies the remark from Ethics II that passions in themselves are neither praised nor blamed. Extending this exemption to a particular instance requires including its ordering within the exemption. -/
theorem aristotles_exemption_of_passions_from_blame_excludes_fault_only_if_it_covers_every_manner_of_fearing
    {A : Type}
    (passion blameworthy fault : A → Prop)
    (fear : A)
    (movement : passion fear)
    (exemption : ∀ a, passion a → ¬ blameworthy a)
    (liability : ∀ a, fault a → blameworthy a) :
    ¬ fault fear := fun h => exemption fear movement (liability fear h)

/-- II-II.125.1, arg. 2. The objection places Ephesians 6 beside the Psalm’s account of the divine law. If a commanded response is without fault then the cited case is without fault. Its particularity prevents the quantifier from silently extending to every fear. -/
theorem a_scriptural_command_to_fear_in_one_description_establishes_at_most_one_case_outside_fault
    {A : Type}
    (feared commanded fault : A → Prop)
    (response : A)
    (ephesians : feared response ∧ commanded response)
    (law : ∀ a, commanded a → ¬ fault a) :
    ∃ a, feared a ∧ ¬ fault a := ⟨response,ephesians.1,law response ephesians.2⟩

/-- II-II.125.1, arg. 3. The objector invokes Damascene on sin against nature and Aristotle on reasonable alarm at an earthquake or flood. A natural instance exempt under that premise is sufficient to defeat a blanket condemnation of every fear. -/
theorem aristotles_earthquake_example_establishes_a_natural_fear_under_the_objections_account_of_nature
    {A : Type}
    (naturalFear sinful : A → Prop)
    (response : A)
    (danger : naturalFear response)
    (damascene : ∀ a, naturalFear a → ¬ sinful a) :
    ¬ (∀ a, naturalFear a → sinful a) := fun h => damascene response danger (h response danger)

/-- II-II.125.1, s. c.. The contrary invokes Matthew 10 and Ezekiel 2. Aquinas reads the warnings as concerning a fear that displaces a good reason directs one to maintain. Under that interpretation, the admonitions identify a kind of fear outside rational order. -/
theorem the_admonitions_in_matthew_and_ezekiel_supply_a_case_where_fear_can_be_wrongly_ordered
    {A : Type}
    (recoilsFromDuty disordered : A → Prop)
    (warnedAgainst : A)
    (reading : recoilsFromDuty warnedAgainst)
    (order : ∀ a, recoilsFromDuty a → disordered a) :
    ∃ a, recoilsFromDuty a ∧ disordered a := ⟨warnedAgainst,reading,order warnedAgainst reading⟩

/-- II-II.125.1, ad 1. Aquinas treats the movement of withdrawal as common. The two instances show why praise or blame depends on the manner and object of fear rather than being determined solely by its character as withdrawal. -/
theorem recoil_is_common_to_ordered_and_disordered_fear_and_therefore_cannot_by_itself_determine_blame
    {A : Type}
    (recoils blameworthy : A → Prop)
    (ordered disordered : A)
    (first : recoils ordered ∧ ¬ blameworthy ordered)
    (second : recoils disordered ∧ blameworthy disordered) :
    ¬ (∀ a, recoils a → blameworthy a) ∧ ¬ (∀ a, recoils a → ¬ blameworthy a) := ⟨fun h => first.2 (h ordered first.1),fun h => h disordered second.1 second.2⟩

/-- II-II.125.1, ad 2. Aquinas relates the historical household passage to fear of failing to render a service understood as due. The proof isolates the logical case of an appropriate concern to meet an obligation without asserting the legitimacy of any historical institution. -/
theorem a_fear_of_failing_in_a_duty_can_be_rationally_ordered_in_aquinass_reading_of_ephesians
    {A : Type}
    (ordered fear disordered : A → Prop)
    (care : A)
    (concern : fear care)
    (duty : ordered care)
    (measure : ∀ a, ordered a → ¬ disordered a) :
    ∃ a, fear a ∧ ¬ disordered a := Aquinas.FearAndChoice.fear_fitting_a_reasoned_order_of_avoidance_need_not_be_disordered ordered fear disordered care concern duty measure

/-- II-II.125.1, ad 3. Aquinas specifies the threatening evil as something the person cannot resist and from bearing which no good would arise. These restrictions establish a case for avoidance without making fear of every misfortune necessary. -/
theorem the_absence_of_a_good_to_be_secured_by_endurance_can_make_avoidance_of_a_natural_danger_fitting
    {D : Type}
    (canResist bearingServesGood fittingToAvoid : D → Prop)
    (danger : D)
    (limits : ¬ canResist danger ∧ ¬ bearingServesGood danger)
    (comparativeReason : ∀ d, ¬ canResist d → ¬ bearingServesGood d → fittingToAvoid d) :
    fittingToAvoid danger := comparativeReason danger limits.1 limits.2

/-- II-II.125.2, arg. 1. The objection cites glosses on the Psalms and Matthew on several fears. The proof takes one example outside mortal danger and applies the definition of the strict vice opposed to fortitude to distinguish the scope of the general passion. -/
theorem the_glosses_on_fear_include_loss_of_goods_and_honor_outside_mortal_danger
    {A : Type}
    (fear mortalDanger cowardiceProper : A → Prop)
    (loss : A)
    (movement : fear loss)
    (otherMatter : ¬ mortalDanger loss)
    (criterion : ∀ a, cowardiceProper a → mortalDanger a) :
    ∃ a, fear a ∧ ¬ cowardiceProper a := Aquinas.FearAndChoice.fear_has_a_broader_extension_than_cowardice_properly_opposed_to_fortitude fear mortalDanger cowardiceProper loss movement otherMatter criterion

/-- II-II.125.2, arg. 2. The objector cites Augustine’s account of Cato to compare a fearful motive with an exterior appearance of boldness. A resemblance of outward description establishes identity of virtue only under the further inference challenged in the reply. -/
theorem the_case_of_cato_questions_whether_an_exterior_resemblance_suffices_for_courage
    {A : Type}
    (resemblesCourage arisesFromCourage : A → Prop)
    (deed : A)
    (appearance : resemblesCourage deed)
    (exteriorCriterion : ∀ a, resemblesCourage a → arisesFromCourage a) :
    arisesFromCourage deed := exteriorCriterion deed appearance

/-- II-II.125.2, arg. 3. The objector reasons from fear as a cause of despair to what disordered fear opposes. This transfer requires a premise that every cause of a passion opposed to a given virtue is itself opposed to that same virtue. -/
theorem a_connection_between_fear_and_despair_does_not_assign_every_fear_to_the_same_virtue_as_theological_hope
    {P V : Type}
    (causes : P → P → Prop)
    (opposes : P → V → Prop)
    (fear despair : P)
    (hope : V)
    (link : causes fear despair)
    (contrast : opposes despair hope)
    (transference : ∀ p q v, causes p q → opposes q v → opposes p v) :
    opposes fear hope := transference fear despair hope link contrast

/-- II-II.125.2, s. c.. The contrary cites Ethics II and III. Aquinas assigns timidity to opposition to fortitude in the special case where its matter is the danger most characteristic of fortitude. -/
theorem aristotles_contrast_of_timidity_with_fortitude_selects_the_principal_case_of_disordered_fear
    {A : Type}
    (disorderedFear concernsMortalDanger opposesFortitude : A → Prop)
    (timidAct : A)
    (defect : disorderedFear timidAct)
    (matter : concernsMortalDanger timidAct)
    (specification : ∀ a, disorderedFear a → concernsMortalDanger a → opposesFortitude a) :
    opposesFortitude timidAct := specification timidAct defect matter

/-- II-II.125.2, ad 1. Aquinas assigns the earlier authorities to disordered fear in its common sense. If fear about losing money and fear in mortal danger have different objects, a classification by that object can distinguish the failures. -/
theorem the_general_sense_of_disordered_fear_can_involve_distinct_virtues_according_to_the_good_feared_lost
    {F G : Type}
    (object : F → G)
    (monetaryFear mortalFear : F)
    (differentMatter : object monetaryFear ≠ object mortalFear) :
    monetaryFear ≠ mortalFear := fun h => differentMatter (congrArg object h)

/-- II-II.125.2, ad 2. Aquinas assesses the cited example by its end. The preceding analysis of the appearances of courage shows why outward resemblance under a fearful motive cannot establish the true virtue where choice of the due end is absent. -/
theorem an_outwardly_steadfast_appearance_does_not_establish_the_selection_of_the_due_good
    {A : Type}
    (appearsCourageous choosesDueEnd fromVirtue : A → Prop)
    (act : A)
    (appearance : appearsCourageous act)
    (otherCause : ¬ choosesDueEnd act)
    (rationalChoice : ∀ a, fromVirtue a → choosesDueEnd a) :
    ∃ a, appearsCourageous a ∧ ¬ fromVirtue a := Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed.the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue appearsCourageous choosesDueEnd fromVirtue act appearance otherCause rationalChoice

/-- II-II.125.2, ad 3. Aquinas distinguishes theological hope concerning divine goods from courage concerning mortal dangers. A relation restricted to the same domain cannot transfer between the two cases when their objects fall under distinct domains. -/
theorem a_genus_specific_causal_claim_about_despair_cannot_identify_divine_goods_with_bodily_goods
    {P G : Type}
    (domain : P → G)
    (causesInSameGenus : P → P → Prop)
    (bodilyFear theologicalDespair : P)
    (separate : domain bodilyFear ≠ domain theologicalDespair)
    (restriction : ∀ p q, causesInSameGenus p q → domain p = domain q) :
    ¬ causesInSameGenus bodilyFear theologicalDespair := fun h => separate (restriction bodilyFear theologicalDespair h)

/-- II-II.125.3, arg. 1. The objector locates fear in sensitive appetite and takes faults there alone as insufficient for mortal sin. The earlier distinction in the Decalogue between initial motion and full consent provides the restricted result which this premise warrants. -/
theorem the_objection_concerning_sensuality_limits_its_inference_to_a_movement_that_has_not_reached_consent
    {A : Type}
    (movement consent completedFault : A → Prop)
    (fear : A)
    (stirring : movement fear)
    (absent : ¬ consent fear)
    (requirement : ∀ a, completedFault a → consent a) :
    movement fear ∧ ¬ completedFault fear := Aquinas.ParentageAndTheGeneralClaimsOfNeighborsInTheDecalogueDisputed.a_first_motion_without_consent_to_act_or_to_delight_falls_outside_the_direct_prohibition_of_consent movement consent completedFault fear stirring absent requirement

/-- II-II.125.3, arg. 2. The objector appeals to a gloss on Judges 7 concerning someone who can regain composure. The conclusion needs the assumption that a person guilty of a grave choice cannot subsequently be persuaded otherwise. -/
theorem the_use_of_the_gloss_on_judges_requires_treating_recoverability_as_incompatible_with_grave_fault
    {A : Type}
    (canBeRecalled graveChoice : A → Prop)
    (fearful : A)
    (gloss : canBeRecalled fearful)
    (permanency : ∀ a, graveChoice a → ¬ canBeRecalled a) :
    ¬ graveChoice fearful := fun h => permanency fearful h gloss

/-- II-II.125.3, arg. 3. The objector interprets Deuteronomy 20 through a gloss on attachment to temporal goods and perfection. The contrast with binding precept supports only the instance in which such a precept is not violated. -/
theorem falling_short_of_a_counsel_in_the_gloss_on_deuteronomy_does_not_establish_a_violation_of_a_precept
    {A : Type}
    (missesCounsel violatesPrecept graveByViolation : A → Prop)
    (failure : A)
    (counsel : missesCounsel failure)
    (noBreach : ¬ violatesPrecept failure)
    (criterion : ∀ a, graveByViolation a → violatesPrecept a) :
    missesCounsel failure ∧ ¬ graveByViolation failure := ⟨counsel,fun h => noBreach (criterion failure h)⟩

/-- II-II.125.3, s. c.. The contrary cites Revelation 21 and assumes the theological premise that the named final penalty attaches only to mortal fault. The inference applies to the timidity under that description. It gives no judgment about fear simply as a passion. -/
theorem the_warning_in_revelation_requires_identifying_the_timidity_to_which_the_penalty_is_attached
    {A : Type}
    (subjectToNamedPenalty mortalFault : A → Prop)
    (describedTimidity : A)
    (revelation : subjectToNamedPenalty describedTimidity)
    (premise : ∀ a, subjectToNamedPenalty a → mortalFault a) :
    mortalFault describedTimidity := premise describedTimidity revelation

/-- II-II.125.3, ad 1. Aquinas accepts the objection under its specified limitation. A sensory movement lacking deliberate consent cannot instantiate the graver fault for which the answer requires such consent. -/
theorem the_reply_limits_the_first_objection_to_sensitive_fear_remaining_without_deliberate_consent
    {A : Type}
    (sensoryFear deliberateConsent graveThroughConsent : A → Prop)
    (movement : A)
    (passion : sensoryFear movement)
    (involuntary : ¬ deliberateConsent movement)
    (requirement : ∀ a, graveThroughConsent a → deliberateConsent a) :
    ∃ a, sensoryFear a ∧ ¬ graveThroughConsent a := Aquinas.FearAndChoice.unconsented_fear_is_distinguished_from_a_grave_deliberate_choice sensoryFear deliberateConsent graveThroughConsent movement passion involuntary requirement

/-- II-II.125.3, ad 2. Aquinas offers a reading on which the gloss concerns resistance to correction, and distinguishes present consent from permanent obstinacy. A recalled choice that had been serious is a counterexample to the objector’s necessary link between gravity and irreversibility. -/
theorem a_serious_choice_can_be_revoked_before_it_is_carried_into_effect
    {A : Type}
    (graveAtChoice canBeRecalled : A → Prop)
    (resolution : A)
    (consent : graveAtChoice resolution)
    (revision : canBeRecalled resolution) :
    ¬ (∀ a, graveAtChoice a → ¬ canBeRecalled a) := fun h => h resolution consent revision

/-- II-II.125.3, ad 3. Aquinas restricts the gloss to the perfection of counsel. In a case with a reasonable ground of fear and no violation of a required precept, the omission alone does not establish the grave fault under discussion. -/
theorem an_occasion_short_of_a_counsel_can_have_a_reasonable_explanation_without_a_breach_of_a_binding_command
    {A : Type}
    (missesCounsel reasonableGround disordered : A → Prop)
    (caseOfFear : A)
    (omission : missesCounsel caseOfFear)
    (cause : reasonableGround caseOfFear)
    (order : ∀ a, reasonableGround a → ¬ disordered a) :
    ∃ a, missesCounsel a ∧ ¬ disordered a := ⟨caseOfFear,omission,order caseOfFear cause⟩

/-- II-II.125.4, arg. 1. The objection treats fear as fault and reasons that a fault cannot excuse a further fault. The conclusion concerns fear under the alleged faulty description. The reply introduces partial involuntariness as a distinct ground. -/
theorem the_objection_to_mitigation_assumes_that_fear_is_considered_under_the_respect_in_which_it_is_wrong
    {A : Type}
    (culpableFear excusesAsSuch : A → Prop)
    (fear : A)
    (fault : culpableFear fear)
    (exclusion : ∀ a, culpableFear a → ¬ excusesAsSuch a) :
    ¬ excusesAsSuch fear := exclusion fear fault

/-- II-II.125.4, arg. 2. The objection argues from eventual mortality to lack of grounds for fear. In a simple temporal model the inevitable endpoint is compatible with a strict difference in possible duration. Inevitability alone does not supply equality of the times. -/
theorem an_inevitable_event_need_not_be_indifferent_with_respect_to_its_time
    (early later : Nat)
    (shorter : early < later) :
    early ≠ later := by omega

/-- II-II.125.4, arg. 3. The objector distinguishes fear of spiritual evil, which can discourage wrongdoing, from fear of temporal evil, which the cited saying appears to dismiss. The disjunctive conclusion requires both exclusions. -/
theorem the_dilemma_about_spiritual_and_temporal_harms_depends_on_excluding_excuse_in_both_branches
    {F : Type}
    (spiritual temporal excuses : F → Prop)
    (fear : F)
    (division : spiritual fear ∨ temporal fear)
    (first : ∀ f, spiritual f → ¬ excuses f)
    (second : ∀ f, temporal f → ¬ excuses f) :
    ¬ excuses fear := division.elim (first fear) (second fear)

/-- II-II.125.4, s. c.. The contrary adduces a canon about an unwilling recipient of ordination under force. Under the canonical premise the unwilling circumstance supplies a ground of excuse, defeating a blanket denial of any such ground. This is a historical reading of the cited text. -/
theorem the_historical_canon_on_coerced_ordination_recognizes_an_excusing_circumstance
    {A : Type}
    (imposedAgainstWill hasGroundOfExcuse : A → Prop)
    (ordination : A)
    (circumstance : imposedAgainstWill ordination)
    (canon : ∀ a, imposedAgainstWill a → hasGroundOfExcuse a) :
    ¬ (∀ a, ¬ hasGroundOfExcuse a) := fun h => h ordination (canon ordination circumstance)

/-- II-II.125.4, ad 1. Aquinas attributes mitigation to an involuntary aspect rather than to fault as such. The earlier account of choice under fear shows precisely how one can choose the lesser loss in the pressured situation and reject the same act in a calm one. -/
theorem an_action_chosen_under_pressure_can_still_be_refused_in_the_absence_of_that_pressure
    {S A : Type}
    (chooses refuses : S → A → Prop)
    (pressure calm : S)
    (acceptingLoss : A)
    (chosen : chooses pressure acceptingLoss)
    (unpressured : refuses calm acceptingLoss)
    (opposition : ∀ s a, refuses s a → ¬ chooses s a) :
    chooses pressure acceptingLoss ∧ ¬ chooses calm acceptingLoss ∧ pressure ≠ calm := Aquinas.MoralVoluntary.fear_changes_the_circumstances_of_choice chooses refuses pressure calm acceptingLoss chosen unpressured opposition

/-- II-II.125.4, ad 2. Aquinas replies that shortening life is a loss even given universal mortality. In a duration model, loss of the positive difference between a shorter life and a longer one gives their exact relation. The model makes no forecast of the duration of a life. -/
theorem loss_of_a_remainder_of_life_is_compatible_with_the_fact_that_both_lives_end
    (shorter longer : Nat)
    (loss : shorter < longer) :
    0 < longer - shorter ∧ shorter + (longer - shorter) = longer := by omega

/-- II-II.125.4, ad 3. Aquinas contrasts a Stoic elimination of temporal goods with Augustine’s recognition of them as small goods. Their loss can reasonably be feared while a greater good retains priority. The prior comparison of losses supplies that implication. -/
theorem augustines_ranking_of_temporal_goods_allows_a_lesser_loss_to_be_feared_within_measure
    {G : Type}
    (worseThan reasonableToPreferLossOf : G → G → Prop)
    (greater lesser : G)
    (order : worseThan greater lesser)
    (measure : ∀ a b, worseThan a b → reasonableToPreferLossOf b a) :
    reasonableToPreferLossOf lesser greater := Aquinas.FearAndChoice.accepting_a_lesser_loss_to_avoid_a_graver_evil_can_be_rational worseThan reasonableToPreferLossOf greater lesser order measure

end Aquinas.TheOrderOfFearConsentAndChoiceUnderPressureDisputed
