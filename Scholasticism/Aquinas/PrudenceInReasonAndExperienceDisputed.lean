import Scholasticism.Aquinas.FollyImpairmentAndVoluntaryAttentionDisputed
import Scholasticism.Aquinas.PrudenceInAction

namespace Aquinas.PrudenceInReasonAndExperienceDisputed

/-- II-II.47.1, arg. 1. The objector reads Augustine’s definition as identity and transfers love’s appetitive seat along that identification. -/
theorem taking_augustines_identification_of_prudence_with_love_as_identity_would_transfer_its_seat
    {H : Type}
    (seatedInAppetite : H → Prop)
    (prudence love : H)
    (reading : prudence = love)
    (location : seatedInAppetite love) :
    seatedInAppetite prudence := reading ▸ location

/-- II-II.47.1, arg. 2. The objector moves from an ascription of choosing wisely to an appetitive subject for the habit. -/
theorem the_argument_from_choice_assumes_a_habit_is_seated_where_every_act_ascribed_to_it_is_seated
    {H A : Type}
    (ascribed : A → H → Prop)
    (appetitiveAct : A → Prop)
    (appetitiveHabit : H → Prop)
    (choice : A)
    (prudence : H)
    (ascription : ascribed choice prudence)
    (subjectOfChoice : appetitiveAct choice)
    (transfer : ∀ a h, ascribed a h → appetitiveAct a → appetitiveHabit h) :
    appetitiveHabit prudence := transfer choice prudence ascription subjectOfChoice

/-- II-II.47.1, arg. 3. The objection compares deliberate error in craft and in prudence, and interprets differing verdicts as evidence of different seats. -/
theorem the_comparison_of_art_and_moral_virtue_turns_on_what_deliberate_error_reveals_about_each
    {H : Type}
    (deliberateErrorCountsAgainst seatedInReason : H → Prop)
    (craft prudence : H)
    (contrastInAssessment : ¬ deliberateErrorCountsAgainst craft ∧ deliberateErrorCountsAgainst prudence)
    (commonAssessment : ∀ x y, seatedInReason x → seatedInReason y → (deliberateErrorCountsAgainst x ↔ deliberateErrorCountsAgainst y))
    (craftSeat : seatedInReason craft) :
    ¬ seatedInReason prudence := fun h => contrastInAssessment.1 ((commonAssessment craft prudence craftSeat h).2 contrastInAssessment.2)

/-- II-II.47.1, s. c.. The opposing citation takes Augustine’s knowledge of objects of pursuit and avoidance as an attribution to a cognitive power. -/
theorem augustines_second_description_assigns_knowledge_of_things_to_pursue_and_avoid_to_prudence
    {H : Type}
    (concernsKnowledge cognitive : H → Prop)
    (prudence : H)
    (authority : concernsKnowledge prudence)
    (interpretation : ∀ h, concernsKnowledge h → cognitive h) :
    cognitive prudence := interpretation prudence authority

/-- II-II.47.1, ad 1. Aquinas assigns the movement to love and the elicited discernment to reason. Reading the two attributions together makes the motive available without identifying the two powers. -/
theorem to_move_reason_to_discern_and_to_elicit_discernment_are_distinguishable_attributions
    {H A : Type}
    (motivates elicits : H → A → Prop)
    (love reason : H)
    (discernment : A)
    (motive : motivates love discernment)
    (operation : elicits reason discernment)
    (roles : ¬ elicits love discernment) :
    motivates love discernment ∧ elicits reason discernment ∧ love ≠ reason := ⟨motive, operation, fun h => roles (h ▸ operation)⟩

/-- II-II.47.1, ad 2. The reply can use the earlier account of choice to give the appetitive act a rational determination without identifying counsel with choice. -/
theorem direction_of_choice_by_counsel_preserves_the_appetitive_character_of_choice
    {A : Type}
    (chosen movesToGood orderedByJudgment appetitive rationalForm : A → Prop)
    (act : A)
    (elements : ∀ x, chosen x → movesToGood x ∧ orderedByJudgment x)
    (substance : ∀ x, movesToGood x → appetitive x)
    (form : ∀ x, orderedByJudgment x → rationalForm x)
    (election : chosen act) :
    appetitive act ∧ rationalForm act := Aquinas.MoralChoice.choice_is_appetite_informed_by_reason chosen movesToGood orderedByJudgment appetitive rationalForm act elements substance form election

/-- II-II.47.1, ad 3. Aquinas treats applying a judgment to action as an end intrinsic to prudence. A deliberate failure at precisely this point defeats an assessment based on correct consideration alone. -/
theorem correct_consideration_with_a_failure_to_apply_it_defeats_the_inference_to_complete_prudence
    {P : Type}
    (recognizes applies completePrudence : P → Prop)
    (agent : P)
    (insight : recognizes agent)
    (refusal : ¬ applies agent)
    (condition : ∀ p, completePrudence p → applies p) :
    ¬ (∀ p, recognizes p → completePrudence p) := fun h => refusal (condition agent (h agent insight))

/-- II-II.47.2, arg. 1. The objector reads the proverb as a common designation and transfers the predominantly contemplative character of wisdom. -/
theorem the_objection_from_proverbs_treats_wisdom_for_a_person_as_wisdom_without_qualification
    {H : Type}
    (primarilyContemplative : H → Prop)
    (prudence wisdom : H)
    (proverbialIdentification : prudence = wisdom)
    (predominantActivity : primarilyContemplative wisdom) :
    primarilyContemplative prudence := proverbialIdentification ▸ predominantActivity

/-- II-II.47.2, arg. 2. Ambrose’s association of prudence with inquiry into truth supports the conclusion only with a classification of such inquiry. -/
theorem the_objection_from_ambrose_classifies_every_investigation_of_truth_as_speculative
    {A : Type}
    (investigatesTruth speculative practicalPrudence : A → Prop)
    (inquiry : A)
    (ambrose : practicalPrudence inquiry ∧ investigatesTruth inquiry)
    (restriction : ∀ a, investigatesTruth a → speculative a) :
    ∃ a, practicalPrudence a ∧ speculative a := ⟨inquiry, ambrose.1, restriction inquiry ambrose.2⟩

/-- II-II.47.2, arg. 3. The objector invokes liberal arts and extrapolates their speculative use to another habit in the same part of the soul. -/
theorem a_shared_subject_with_art_yields_speculative_prudence_only_under_an_extra_transfer_principle
    {H S : Type}
    (seat : H → S)
    (speculativeUse : H → Prop)
    (art prudence : H)
    (liberalArt : speculativeUse art)
    (sharedSeat : seat art = seat prudence)
    (transfer : ∀ x y, seat x = seat y → speculativeUse x → speculativeUse y) :
    speculativeUse prudence := transfer art prudence sharedSeat liberalArt

/-- II-II.47.2, s. c.. The contrary authority calls prudence right reason about what can be done and applies the practical classification of that object. -/
theorem aristotles_definition_restricts_prudence_to_the_reasoning_whose_object_is_action
    {H : Type}
    (rightReasonForAction practical : H → Prop)
    (prudence : H)
    (aristotle : rightReasonForAction prudence)
    (division : ∀ h, rightReasonForAction h → practical h) :
    practical prudence := division prudence aristotle

/-- II-II.47.2, ad 1. The proverb can refer to wisdom about human affairs. A cause supreme within one restricted order can have a superior outside that order. -/
theorem a_highest_cause_within_human_action_need_not_be_the_highest_cause_without_qualification
    {E : Type}
    (humanEnd : E → Prop)
    (higher : E → E → Prop)
    (wholeLife divineGood : E)
    (supremeForHumanAction : ∀ x, humanEnd x → ¬ higher x wholeLife)
    (divinePriority : higher divineGood wholeLife) :
    ¬ humanEnd divineGood ∧ ¬ (∀ x, ¬ higher x wholeLife) := ⟨fun h => supremeForHumanAction divineGood h divinePriority, fun h => h divineGood divinePriority⟩

/-- II-II.47.2, ad 2. Aquinas distinguishes a voluntary exercise of contemplation from the necessary truth which specifies its object. -/
theorem choosing_to_study_a_demonstration_can_leave_its_necessary_conclusion_unaffected
    {A T : Type}
    (contemplates : A → T → Prop)
    (subjectToChoice : A → Prop)
    (necessary : T → Prop)
    (study : A)
    (truth : T)
    (exercise : subjectToChoice study)
    (subjectMatter : contemplates study truth)
    (necessity : necessary truth) :
    ∃ a t, subjectToChoice a ∧ contemplates a t ∧ necessary t := ⟨study, truth, exercise, subjectMatter, necessity⟩

/-- II-II.47.2, ad 3. The reply invokes determinate rules of logical construction. The earlier account of counsel applies with the settled branch, leaving the voluntary choice of exercise open. -/
theorem the_settled_construction_of_a_syllogism_can_fall_under_art_without_requiring_counsel_as_to_its_rule
    {A : Type}
    (settled negligible doubtful debated : A → Prop)
    (syllogism : A)
    (inquiry : ∀ x, debated x → doubtful x)
    (fixed : ∀ x, settled x → ¬ doubtful x)
    (slight : ∀ x, negligible x → ¬ doubtful x)
    (ruleGiven : settled syllogism) :
    ¬ debated syllogism := Aquinas.MoralCounsel.settled_or_negligible_matters_need_no_counsel settled negligible doubtful debated syllogism inquiry fixed slight (Or.inl ruleGiven)

/-- II-II.47.3, arg. 1. The objector excludes singulars by treating the primary object of reason as its exclusive object. -/
theorem the_objection_about_universals_excludes_singular_prudential_judgment_by_restricting_all_rational_cognition
    {O : Type}
    (rationallyKnown singular knownByPrudence : O → Prop)
    (seatOfHabit : ∀ x, knownByPrudence x → rationallyKnown x)
    (restriction : ∀ x, rationallyKnown x → ¬ singular x) :
    ∀ x, knownByPrudence x → ¬ singular x := fun x h => restriction x (seatOfHabit x h)

/-- II-II.47.3, arg. 2. The objection uses the infinity of particulars. The formal inference exposes the move from knowledge of some particular to comprehensive knowledge. -/
theorem an_impossibility_of_exhaustive_enumeration_blocks_prudence_only_if_knowing_a_particular_requires_knowing_them_all
    {C : Type}
    (known : C → Prop)
    (candidate : C)
    (incompleteness : ¬ (∀ c, known c))
    (exhaustiveRequirement : known candidate → ∀ c, known c) :
    ¬ known candidate := fun h => incompleteness (exhaustiveRequirement h)

/-- II-II.47.3, arg. 3. The objector points to an observed counterexample to the sufficiency of keen exterior senses for prudence. -/
theorem keen_exterior_sensation_can_occur_in_someone_who_lacks_prudence
    {P : Type}
    (keen prudent : P → Prop)
    (observer : P)
    (exampleGiven : keen observer ∧ ¬ prudent observer) :
    ¬ (∀ p, keen p → prudent p) := fun h => exampleGiven.2 (h observer exampleGiven.1)

/-- II-II.47.3, s. c.. The opposing Aristotelian authority requires both kinds of knowledge and therefore rules out an exclusively universal cognition in the chosen case. -/
theorem the_ethics_assigns_knowledge_of_particulars_alongside_universals_to_the_prudent_person
    {P : Type}
    (prudent knowsUniversal knowsParticular : P → Prop)
    (agent : P)
    (ethics : ∀ p, prudent p → knowsUniversal p ∧ knowsParticular p)
    (given : prudent agent) :
    knowsUniversal agent ∧ ¬ (knowsUniversal agent → ¬ knowsParticular agent) := ⟨(ethics agent given).1, fun h => h (ethics agent given).1 (ethics agent given).2⟩

/-- II-II.47.3, ad 1. The response about particular conclusions instantiates the article’s prior result on universal and singular knowledge in application. -/
theorem application_of_a_universal_practical_rule_to_a_recognized_case_can_yield_a_singular_conclusion
    {C : Type}
    (relevant due : C → Prop)
    (circumstance : C)
    (universal : ∀ c, relevant c → due c)
    (recognition : relevant circumstance) :
    due circumstance := Aquinas.PrudenceInAction.a_universal_rule_can_be_applied_when_a_particular_case_is_recognized relevant due circumstance universal recognition

/-- II-II.47.3, ad 2. An infinite family of distinguishable occurrences is compatible with two recognized patterns. -/
theorem experience_can_reduce_unbounded_individual_cases_to_finitely_many_recurring_patterns :
    ∃ pattern : Nat × Bool → Bool, (∀ n : Nat, pattern (n, true) ≠ pattern (n, false)) ∧
      (∀ n : Nat, ∃ m : Nat, n < m ∧ pattern (n, true) = pattern (m, true)) := by
  refine ⟨Prod.snd, ?_, ?_⟩
  · intro _n
    change true ≠ false
    decide
  · intro n
    exact ⟨n + 1, Nat.lt_succ_self n, rfl⟩

/-- II-II.47.3, ad 3. The reply assigns an auxiliary role to interior experience while reason judges. Agents with the same present impression can differ in recalled experience and in the resulting judgment. -/
theorem memory_of_a_particular_experience_can_support_a_judgment_that_outward_sensation_alone_does_not_distinguish
    {P S : Type}
    (impression : P → S)
    (remembers judgesFromExperience : P → Prop)
    (first second : P)
    (shared : impression first = impression second)
    (difference : remembers first ∧ ¬ remembers second)
    (link : ∀ p, judgesFromExperience p ↔ remembers p) :
    impression first = impression second ∧ judgesFromExperience first ∧ ¬ judgesFromExperience second := ⟨shared, (link first).2 difference.1, fun h => difference.2 ((link second).1 h)⟩

/-- II-II.47.4, arg. 1. The objection construes Augustine’s use of science narrowly and treats the categories in its division as mutually exclusive. -/
theorem classifying_prudence_as_science_under_a_division_excluding_virtue_yields_the_objection_from_augustine
    {H : Type}
    (science virtue : H → Prop)
    (prudence : H)
    (augustine : science prudence)
    (division : ∀ h, science h → ¬ virtue h) :
    ¬ virtue prudence := division prudence augustine

/-- II-II.47.4, arg. 2. The objector treats skilled work described as prudent in Chronicles as enough to place prudence within art, then applies the proposed exclusion of art from virtue. -/
theorem the_objection_transfers_a_judgment_about_art_through_the_description_of_hirams_craft
    {H : Type}
    (craft virtue : H → Prop)
    (prudence : H)
    (hiramReading : craft prudence)
    (transfer : ∀ h, craft h → ¬ virtue h) :
    ¬ virtue prudence := transfer prudence hiramReading

/-- II-II.47.4, arg. 3. The objector takes excess to be incompatible with virtue and understands the text as moderating prudence itself. -/
theorem the_objection_from_proverbs_takes_a_command_to_set_measure_as_evidence_that_prudence_can_be_excessive
    {H : Type}
    (subjectToExcess virtue : H → Prop)
    (prudence : H)
    (reading : subjectToExcess prudence)
    (incompatibility : ∀ h, virtue h → ¬ subjectToExcess h) :
    ¬ virtue prudence := fun h => incompatibility prudence h reading

/-- II-II.47.4, s. c.. Gregory’s classification supplies membership, which bears on the question under the interpretation of its four named members as virtues. -/
theorem gregorys_enumeration_includes_prudence_among_the_four_virtues
    {H : Type}
    (countedByGregory virtue : H → Prop)
    (prudence : H)
    (membership : countedByGregory prudence)
    (reading : ∀ h, countedByGregory h → virtue h) :
    virtue prudence := reading prudence membership

/-- II-II.47.4, ad 1. Augustine uses science for right reason broadly. Inclusion of the narrower class in the wider one does not yield the converse. -/
theorem a_broad_cognitive_designation_leaves_open_whether_prudence_is_science_in_the_narrower_division
    {H : Type}
    (broadScience narrowScience : H → Prop)
    (prudence : H)
    (augustine : broadScience prudence)
    (narrowerObject : ¬ narrowScience prudence) :
    ¬ (∀ h, broadScience h → narrowScience h) := fun h => narrowerObject (h prudence augustine)

/-- II-II.47.4, ad 2. Aquinas cites medicine and navigation. Uncertainty about means explains an analogical use of prudence within a craft directed to a particular end. -/
theorem an_art_with_uncertain_means_can_require_counsel_about_a_case_without_becoming_identical_to_prudence
    {A E : Type}
    (artCase requiresCounsel : A → Prop)
    (endOf : A → E)
    (treatment : A)
    (health wholeLife : E)
    (medicalCase : artCase treatment)
    (uncertainty : requiresCounsel treatment)
    (craftEnd : endOf treatment = health)
    (distinction : health ≠ wholeLife) :
    artCase treatment ∧ requiresCounsel treatment ∧ endOf treatment ≠ wholeLife := ⟨medicalCase, uncertainty, fun h => distinction (craftEnd.symm.trans h)⟩

/-- II-II.47.4, ad 3. The reply changes the grammatical role of prudence in the proverb. Prudence supplies a measure for another object. -/
theorem a_direction_to_measure_other_acts_by_prudence_can_be_fulfilled_without_making_prudence_its_own_object_of_measurement
    {H : Type}
    (measures : H → H → Prop)
    (prudence act : H)
    (other : measures prudence act)
    (distinctObject : act ≠ prudence) :
    ∃ x, x ≠ prudence ∧ measures prudence x := ⟨act, distinctObject, other⟩

end Aquinas.PrudenceInReasonAndExperienceDisputed
