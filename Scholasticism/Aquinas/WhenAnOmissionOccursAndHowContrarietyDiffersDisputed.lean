import Scholasticism.Aquinas.EstablishingEqualityAndCrossingANegativePreceptDisputed

namespace Aquinas.WhenAnOmissionOccursAndHowContrarietyDiffersDisputed

/-- II-II.79.3, arg. 1. The objection denies inheritance and an outward act and assumes these exhaust the possible ways of having a fault. The exhaustive premise does the work. -/
theorem the_objection_that_omission_is_neither_original_nor_actual_needs_an_outward_act_for_every_actual_fault
    {C : Type}
    (original outwardAct fault : C → Prop)
    (omission : C)
    (notInherited : ¬ original omission)
    (noAction : ¬ outwardAct omission)
    (assumedDichotomy : ∀ c, fault c → original c ∨ outwardAct c) :
    ¬ fault omission := fun h => (assumedDichotomy omission h).elim notInherited noAction

/-- II-II.79.3, arg. 2. The objector adduces inability to restore a thing and a priest’s impediment among examples of necessity. A failure one cannot avoid need not be a voluntary fault. -/
theorem an_unavoidable_nonperformance_challenges_the_equation_of_every_absence_with_voluntary_wrongdoing
    {C : Type}
    (actAbsent voluntaryWrong : C → Prop)
    (impediment : C)
    (nonperformance : actAbsent impediment)
    (necessary : ¬ voluntaryWrong impediment) :
    ¬ (∀ c, actAbsent c → voluntaryWrong c) := fun h => necessary (h impediment nonperformance)

/-- II-II.79.3, arg. 3. The objection notes that a person may be equally inactive at different times. This yields difficulty in dating omission only if the due occasion is left out of the description. -/
theorem the_absence_of_an_act_before_and_at_its_due_time_can_look_identical_if_the_duty_is_ignored
    {T : Type}
    (inactive dueNow : T → Prop)
    (earlier appointed : T)
    (beforehand : inactive earlier)
    (atTime : inactive appointed)
    (notYet : ¬ dueNow earlier)
    (nowDue : dueNow appointed) :
    inactive earlier ∧ inactive appointed ∧ earlier ≠ appointed := ⟨beforehand, atTime, fun h => notYet (h.symm ▸ nowDue)⟩

/-- II-II.79.3, arg. 4. The objection points to different virtues whose acts can be left undone. Sharing a formal respect need not make the material alternatives the same. -/
theorem omission_of_goods_associated_with_different_virtues_can_share_one_formal_relation_to_what_is_due
    {A V : Type}
    (virtueOf : A → V)
    (owing : A → Prop)
    (one other : A)
    (oneDuty : owing one)
    (otherDuty : owing other)
    (distinctVirtues : virtueOf one ≠ virtueOf other) :
    owing one ∧ owing other ∧ one ≠ other := ⟨oneDuty, otherDuty, fun h => distinctVirtues (congrArg virtueOf h)⟩

/-- II-II.79.3, s. c.. The contrary cites James 4. The article’s account of an owed good makes the scope of the known good explicit. -/
theorem james_four_concerns_the_known_good_that_the_person_should_do
    {A : Type}
    (knowsGood due undone culpablyOmitted : A → Prop)
    (task : A)
    (knowledge : knowsGood task)
    (obligation : due task)
    (absence : undone task)
    (james : ∀ a, knowsGood a → due a → undone a → culpablyOmitted a) :
    culpablyOmitted task := james task knowledge obligation absence

/-- II-II.79.3, ad 1. The reply refers back to the earlier account of indirect voluntary action. The pilot example supplies an office, capacity, causal omission and attribution while an outward act is absent. -/
theorem an_omission_can_be_imputable_in_the_order_of_human_action_without_a_positive_act_essential_to_it
    {P E : Type}
    (canPrevent duty occursThroughOmission liable : P → E → Prop)
    (positiveAct : P → Prop)
    (agent : P)
    (event : E)
    (capacity : canPrevent agent event)
    (office : duty agent event)
    (consequence : occursThroughOmission agent event)
    (inactivity : ¬ positiveAct agent)
    (attribution : ∀ p e, canPrevent p e → duty p e → occursThroughOmission p e → liable p e) :
    liable agent event ∧ ¬ positiveAct agent := Aquinas.MoralVoluntary.omission_imputable_without_positive_act canPrevent duty occursThroughOmission liable positiveAct agent event capacity office consequence inactivity attribution

/-- II-II.79.3, ad 2. The reply qualifies the obligation to restore by present ability or access to it. One cannot infer a present culpable omission from failure to perform the impossible. -/
theorem a_present_inability_to_restore_does_not_itself_give_a_fault_of_omission_where_the_person_does_what_they_can
    {C : Type}
    (possibleNow dueNow culpablyOmitted : C → Prop)
    (impeded : C)
    (inability : ¬ possibleNow impeded)
    (feasibility : ∀ c, dueNow c → possibleNow c)
    (specification : ∀ c, culpablyOmitted c → dueNow c) :
    ¬ culpablyOmitted impeded := fun h => inability (feasibility impeded (specification impeded h))

/-- II-II.79.3, ad 3. The previous cause is distinguishable from an actual failure at the due time. -/
theorem the_same_preceding_impediment_can_be_followed_by_attendance_or_by_omission_at_the_appointed_hour :
    ∃ (priorImpediment attendsMatins : Bool → Prop),
      (∀ h, priorImpediment h) ∧ (∃ h, attendsMatins h) ∧ (∃ h, ¬ attendsMatins h) :=
  ⟨fun _ => True, fun awakened => awakened = true, fun _ => True.intro,
    ⟨true, rfl⟩, ⟨false, by decide⟩⟩

/-- II-II.79.3, ad 4. Aquinas cites the principle that good requires the integrity of its causes, while a defect can suffice for a fault. A missing requirement for a meritorious act illustrates the asymmetry. -/
theorem a_missing_necessary_condition_can_defeat_full_goodness_without_a_positive_act_of_the_contrary_kind
    {A : Type}
    (fulfillsDue completeGood positivelyContrary : A → Prop)
    (omission : A)
    (absence : ¬ fulfillsDue omission)
    (noCommission : ¬ positivelyContrary omission)
    (integrity : ∀ a, completeGood a → fulfillsDue a) :
    ¬ completeGood omission ∧ ¬ positivelyContrary omission := ⟨fun h => absence (integrity omission h), noCommission⟩

/-- II-II.79.4, arg. 1. The objection appeals to Leviticus 5 and the etymology of delictum. Its ranking needs both the identification of the fault and a proportionality between expiation and gravity. -/
theorem the_leviticus_argument_requires_equating_the_fault_receiving_greater_expiation_with_omission_without_qualification
    {C : Type}
    (expiation gravity : C → Nat)
    (assertedOmission transgression : C)
    (legalSchedule : expiation transgression < expiation assertedOmission)
    (proportion : ∀ x y, expiation x < expiation y → gravity x < gravity y) :
    gravity transgression < gravity assertedOmission := proportion transgression assertedOmission legalSchedule

/-- II-II.79.4, arg. 2. The objection compares positive achievement with avoidance, then infers a ranking of opposed faults. The inference must use a rule transmitting the ranking across the two different kinds of opposition. -/
theorem the_argument_from_the_higher_good_needs_the_same_kind_of_opposition_in_both_comparisons
    {C : Type}
    (opposedGood wrongGravity : C → Nat)
    (omission breach : C)
    (goods : opposedGood breach < opposedGood omission)
    (transfer : ∀ x y, opposedGood x < opposedGood y → wrongGravity x < wrongGravity y) :
    wrongGravity breach < wrongGravity omission := transfer breach omission goods

/-- II-II.79.4, arg. 3. The objection treats every omission as mortal while allowing a venial commission. That contrast follows only by combining claims about the chosen classifications. -/
theorem a_strict_classification_of_omission_and_a_broad_classification_of_transgression_cannot_be_compared_without_equalizing_scope
    {C : Type}
    (strictOmission mortal broadCommission : C → Prop)
    (minorCase : C)
    (firstClass : ∀ c, strictOmission c → mortal c)
    (secondClass : broadCommission minorCase)
    (minor : ¬ mortal minorCase) :
    (∀ c, strictOmission c → mortal c) ∧ (∃ c, broadCommission c ∧ ¬ mortal c) := ⟨firstClass, minorCase, secondClass, minor⟩

/-- II-II.79.4, arg. 4. The objection invokes Chrysostom on the loss of vision and sensible punishment, assuming a one-to-one assignment of these penalties and a corresponding ranking. -/
theorem the_objectors_penalty_comparison_requires_assigning_a_separate_kind_of_punishment_exclusively_to_each_fault
    {C : Type}
    (penalty gravity : C → Nat)
    (omission breach : C)
    (punishments : penalty breach < penalty omission)
    (proportion : ∀ x y, penalty x < penalty y → gravity x < gravity y) :
    gravity breach < gravity omission := proportion breach omission punishments

/-- II-II.79.4, s. c.. The contrary compares abstaining from evil with achieving a positive good. The normative comparison adds an explicit rule relating ease of fulfillment to gravity of failure. -/
theorem the_contrarys_argument_from_difficulty_requires_blame_to_increase_for_failing_an_easier_duty_other_things_equal
    {C : Type}
    (difficulty blameForFailure : C → Nat)
    (restraint positiveTask : C)
    (easier : difficulty restraint < difficulty positiveTask)
    (comparison : ∀ a b, difficulty a < difficulty b → blameForFailure b < blameForFailure a) :
    blameForFailure positiveTask < blameForFailure restraint := comparison restraint positiveTask easier

/-- II-II.79.4, ad 1. Aquinas distinguishes the broader and narrower sense of delictum. A knowing contempt of a divine duty supplies an aggravating feature not found in every omission. -/
theorem a_specific_omission_committed_with_contempt_can_be_graver_than_an_instance_under_the_broader_term
    {C : Type}
    (omission knowingContempt : C → Prop)
    (aggravated ordinary : C)
    (first : omission aggravated)
    (second : omission ordinary)
    (aggravation : knowingContempt aggravated)
    (absent : ¬ knowingContempt ordinary) :
    omission aggravated ∧ omission ordinary ∧ aggravated ≠ ordinary := ⟨first, second, fun h => absent (h ▸ aggravation)⟩

/-- II-II.79.4, ad 2. The reply answers the objection from the greater good by distinguishing contradictory absence from the positive contrary. The earlier logical comparison supplies that asymmetry. -/
theorem positively_opposing_the_due_good_implies_its_absence_but_the_absence_alone_does_not_imply_the_positive_contrary
    {A : Type}
    (contraryToVirtue lacksAct : A → Prop)
    (omission : A)
    (absent : lacksAct omission)
    (noContrary : ¬ contraryToVirtue omission)
    (contrary : ∀ a, contraryToVirtue a → lacksAct a) :
    (∀ a, contraryToVirtue a → lacksAct a) ∧ ¬ (∀ a, lacksAct a → contraryToVirtue a) := Aquinas.JusticeInActAndOmission.contrariety_entails_absence_without_the_converse contraryToVirtue lacksAct omission absent noContrary contrary

/-- II-II.79.4, ad 3. The reply applies the strict and broader uses symmetrically to both types, allowing a lesser case in each broad classification. -/
theorem broad_omission_and_broad_transgression_can_each_include_a_disposition_short_of_their_strict_form
    {C : Type}
    (broadOmission broadBreach venial : C → Prop)
    (one other : C)
    (first : broadOmission one)
    (minorOne : venial one)
    (second : broadBreach other)
    (minorOther : venial other) :
    (∃ c, broadOmission c ∧ venial c) ∧ (∃ c, broadBreach c ∧ venial c) := ⟨⟨one, first, minorOne⟩, ⟨other, second, minorOther⟩⟩

/-- II-II.79.4, ad 4. Aquinas interprets Matthew 7 as associating an omission with sensible punishment as well as deprivation. The theorem records that particular theological reading against an exclusive assignment. -/
theorem the_tree_without_good_fruit_in_matthew_challenges_the_assignment_of_only_one_kind_of_loss_to_omission
    {C : Type}
    (omission sensibleConsequence : C → Prop)
    (unfruitfulTree : C)
    (figurativeReading : omission unfruitfulTree)
    (matthew : sensibleConsequence unfruitfulTree) :
    ¬ (∀ c, omission c → ¬ sensibleConsequence c) := fun h => h unfruitfulTree figurativeReading matthew

end Aquinas.WhenAnOmissionOccursAndHowContrarietyDiffersDisputed
