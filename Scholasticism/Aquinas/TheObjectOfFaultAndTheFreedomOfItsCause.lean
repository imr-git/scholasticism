import Scholasticism.Aquinas.JamesOnOneLawgiverAndTheCommonDebtOfCharity

namespace Aquinas.TheObjectOfFaultAndTheFreedomOfItsCause

/-- I-II.73.5, arg. 1. Proverbs 6 contrasts the thief and the adulterer. The case defeats a universal pairwise comparison, leaving other-things-equal comparison open. -/
theorem the_proverbial_comparison_of_adultery_and_theft_refutes_an_unqualified_ranking_by_bodily_and_spiritual_pleasure
    {A : Type}
    (adultery theft : A)
    (carnal spiritual : A → Prop)
    (gravity : A → Nat)
    (classes : carnal adultery ∧ spiritual theft)
    (comparison : gravity theft < gravity adultery) :
    ¬ (∀ x y, carnal x → spiritual y → gravity x < gravity y) := fun all => Nat.lt_asymm comparison (all adultery theft classes.1 classes.2)

/-- I-II.73.5, ad 1. Aquinas reads the Ephesian avarice gloss alongside Proverbs. Adultery can wrong a neighbor in a more valued relation than the stolen possession, and so the two cases do not match in the other respects. -/
theorem the_person_wronged_in_adultery_introduces_a_feature_of_injustice_beyond_the_classification_by_pleasure
    {A O : Type}
    (adultery theft : A)
    (wrongs : A → O)
    (worth : O → Nat)
    (carnal : A → Prop)
    (lust : carnal adultery)
    (injustice : worth (wrongs theft) < worth (wrongs adultery)) :
    (carnal adultery ∧ wrongs adultery ≠ wrongs theft) ∧ ¬ (wrongs adultery = wrongs theft) := by
  have d : wrongs adultery ≠ wrongs theft := fun e => (Nat.ne_of_lt injustice) (congrArg worth e.symm)
  exact ⟨⟨lust,d⟩,d⟩

/-- I-II.73.5, arg. 2. Aquinas attributes the report to Augustine on Leviticus. The argument adds the premise that the delight attributed to the devil tracks the comparative culpability of the fault. -/
theorem the_claim_of_exceptional_satisfaction_in_a_fault_establishes_highest_culpability_only_on_an_additional_measure
    {A : Type}
    (lust other : A)
    (delight blame : A → Nat)
    (preferred : delight other < delight lust)
    (proportional : ∀ x y, delight x < delight y → blame x < blame y) :
    blame other < blame lust := proportional other lust preferred

/-- I-II.73.5, ad 2. The reply interprets the reported preference through the difficulty of release. It distinguishes persistence and imputability as measures. -/
theorem a_fault_can_be_preferred_for_its_hold_on_the_agent_without_being_the_gravest_fault
    {A : Type}
    (bodily other : A)
    (grip preference blame : A → Nat)
    (stronger : grip other < grip bodily)
    (tracks : ∀ x y, grip x < grip y → preference x < preference y)
    (gravity : blame bodily < blame other) :
    preference other < preference bodily ∧ ¬ (∀ x y, preference x < preference y → blame x < blame y) := by
  have p := tracks other bodily stronger
  exact ⟨p,fun all => Nat.lt_asymm gravity (all other bodily p)⟩

/-- I-II.73.5, arg. 3. Ethics VII rates incontinence of desire more shameful. The objector adds the measure by which that would decide guilt. -/
theorem the_comparison_of_incontinence_in_desire_and_anger_moves_from_shamefulness_to_culpability_only_if_the_rankings_agree
    {A : Type}
    (appetite anger : A)
    (shame guilt : A → Nat)
    (aristotle : shame anger < shame appetite)
    (transfer : ∀ x y, shame x < shame y → guilt x < guilt y) :
    guilt anger < guilt appetite := transfer anger appetite aristotle

/-- I-II.73.5, ad 3. Aquinas connects Aristotle’s comparison with the degree of participation in reason and with the pleasures common to humans and animals. Gregory’s difference of infamy and guilt remains possible. -/
theorem a_degree_of_reproach_grounded_in_sharing_a_pleasure_with_other_animals_need_not_rank_the_voluntary_disorder
    {A : Type}
    (desire anger : A)
    (shame guilt : A → Nat)
    (reproach : shame anger < shame desire)
    (imputation : guilt desire < guilt anger) :
    ¬ (∀ x y, shame x < shame y → guilt x < guilt y) := fun all => Nat.lt_asymm imputation (all anger desire reproach)

/-- I-II.73.5, s. c.. Aquinas uses Gregory’s testimony on carnal and spiritual vices. The relevant comparison concerns two measures on the same cases. -/
theorem gregorys_distinction_between_guilt_and_infamy_requires_two_distinct_orderings_when_they_rank_the_same_pair_in_opposite_directions
    {A : Type}
    (bodily spiritual : A)
    (infamy culpability : A → Nat)
    (disgrace : infamy spiritual < infamy bodily)
    (guilt : culpability bodily < culpability spiritual) :
    ¬ (∀ x y, infamy x < infamy y ↔ culpability x < culpability y) := fun all => Nat.lt_asymm guilt ((all spiritual bodily).1 disgrace)

/-- I-II.73.5, co.. Aquinas gives three reasons, from the faculty involved, from the good to which a wrong is directed and from the strength of the inclination. The proof isolates the third and limits the conclusion to the compared pair. -/
theorem the_comparison_of_a_bodily_and_a_spiritual_fault_depends_on_holding_other_conditions_fixed_and_on_the_influence_of_antecedent_pressure
    {A : Type}
    (bodily spiritual : A)
    (comparable greaterPressure lessControl lessCulpable : A → A → Prop)
    (matched : comparable bodily spiritual)
    (impulse : ∀ x y, comparable x y → greaterPressure x y)
    (pressure : ∀ x y, greaterPressure x y → lessControl x y)
    (control : ∀ x y, lessControl x y → lessCulpable x y) :
    comparable bodily spiritual ∧ lessCulpable bodily spiritual := ⟨matched,Aquinas.MoralSinGravity.the_strength_of_impulse_can_mitigate_culpability greaterPressure lessControl lessCulpable bodily spiritual (impulse _ _ matched) pressure control⟩

/-- I-II.73.6, arg. 1. The objection argues from weakness in resistance. The comparison concerns pressure influencing will, not the strength of the act of will itself. -/
theorem greater_external_pressure_can_reduce_imputability_when_it_makes_resistance_more_difficult
    {A : Type}
    (stronger weaker : A)
    (pressure difficulty imputation : A → Nat)
    (cause : pressure weaker < pressure stronger)
    (resistance : ∀ x y, pressure x < pressure y → difficulty x < difficulty y)
    (weakness : ∀ x y, difficulty x < difficulty y → imputation y < imputation x) :
    imputation stronger < imputation weaker := weakness _ _ (resistance _ _ cause)

/-- I-II.73.6, ad 1. The answer restricts the first objection to a cause which diminishes voluntariness. Comparing two cases suffices to disprove an unrestricted increase. -/
theorem a_universal_claim_that_a_stronger_cause_increases_guilt_fails_for_an_extrinsic_cause_that_diminishes_the_voluntary
    {A : Type}
    (strong weak : A)
    (external guilt : A → Nat)
    (pressure : external weak < external strong)
    (mitigation : guilt strong < guilt weak) :
    ¬ (∀ x y, external x < external y → guilt x < guilt y) := fun all => Nat.lt_asymm mitigation (all weak strong pressure)

/-- I-II.73.6, arg. 2. The objector reads Romans 7:7 as comprehending all evil in the prohibition of desire and takes strong desire as an extenuating pressure. Coverage and magnitude answer different questions. -/
theorem the_gloss_makes_concupiscence_general_as_a_cause_without_deciding_how_each_increase_of_it_affects_blame
    {A : Type}
    (strong weak : A)
    (fault desirePresent : A → Prop)
    (pressure guilt : A → Nat)
    (scope : ∀ a, fault a → desirePresent a)
    (caseOfFault : fault strong ∧ fault weak)
    (larger : pressure weak < pressure strong)
    (mitigated : guilt strong < guilt weak) :
    (desirePresent strong ∧ desirePresent weak) ∧ ¬ (∀ x y, pressure x < pressure y → guilt x < guilt y) := ⟨⟨scope _ caseOfFault.1,scope _ caseOfFault.2⟩,fun all => Nat.lt_asymm mitigated (all weak strong larger)⟩

/-- I-II.73.6, ad 2. Aquinas distinguishes desire naming the will itself from sensory passion, and within passion antecedent pressure from consequent expression of willing. -/
theorem antecedent_sensory_desire_and_desire_that_follows_an_unrestrained_choice_can_have_opposite_relations_to_imputability
    {A : Type}
    (pressured deliberate baseline : A)
    (intensity culpability : A → Nat)
    (intense : intensity baseline < intensity pressured ∧ intensity baseline < intensity deliberate)
    (beforeChoice : culpability pressured < culpability baseline)
    (afterChoice : culpability baseline < culpability deliberate) :
    (culpability pressured < culpability deliberate ∧ pressured ≠ deliberate) ∧ ¬ (∀ x y, intensity x < intensity y → culpability x < culpability y) := by
  have d := Nat.lt_trans beforeChoice afterChoice
  exact ⟨⟨d,fun eq => Nat.ne_of_lt d (congrArg culpability eq)⟩,fun all => Nat.lt_asymm beforeChoice (all baseline pressured intense.1)⟩

/-- I-II.73.6, arg. 3. The objection makes a defect of reason an explanatory cause but its operation in this example is to diminish rather than strengthen culpable choice. -/
theorem ignorance_can_lessen_guilt_and_total_absence_of_rational_use_can_exclude_it_when_voluntariness_is_required
    {A : Type}
    (caseWithoutUse : A)
    (usesReason voluntary culpable : A → Prop)
    (absence : ¬ usesReason caseWithoutUse)
    (judgment : ∀ a, voluntary a → usesReason a)
    (imputation : ∀ a, culpable a → voluntary a) :
    ¬ culpable caseWithoutUse := fun h => absence (judgment _ (imputation _ h))

/-- I-II.73.6, ad 3. The third reply refers the causal explanation to diminution of the voluntary, retaining the qualifier for this kind of cause. -/
theorem a_defect_that_diminishes_voluntariness_has_the_mitigating_effect_when_it_operates_in_that_capacity
    {A : Type}
    (ignorant knowing : A)
    (control guilt : A → Nat)
    (impairment : control ignorant < control knowing)
    (measure : ∀ x y, control x < control y → guilt x < guilt y) :
    guilt ignorant < guilt knowing ∧ ignorant ≠ knowing := ⟨measure _ _ impairment,fun eq => Nat.ne_of_lt impairment (congrArg control eq)⟩

/-- I-II.73.6, s. c.. The general causal maxim applies to an increased will to sin under the stated ordering of proper cause and effect. -/
theorem the_counterprinciple_increasing_a_cause_increases_its_effect_yields_more_guilt_for_the_clearly_specified_proper_cause
    {A : Type}
    (greater lesser : A)
    (degreeOfWill gravity : A → Nat)
    (growth : degreeOfWill lesser < degreeOfWill greater)
    (properCause : ∀ x y, degreeOfWill x < degreeOfWill y → gravity x < gravity y) :
    gravity lesser < gravity greater := properCause _ _ growth

/-- I-II.73.6, co.. The tree and fruit gloss illustrates the will as proper cause. A worse intended end can increase fault. Ignorance, fear or exterior force acting against voluntary choice can diminish it, with complete involuntariness as the limiting case. -/
theorem the_will_as_proper_cause_and_a_pressure_destroying_all_voluntariness_have_different_effects_on_imputability
    {A : Type}
    (deliberate compelled : A)
    (culpable voluntary whollyInvoluntary : A → Prop)
    (chosen : culpable deliberate)
    (force : whollyInvoluntary compelled)
    (control : ∀ a, whollyInvoluntary a → ¬ voluntary a)
    (imputation : ∀ a, culpable a → voluntary a) :
    (voluntary deliberate ∧ ¬ culpable compelled) ∧ deliberate ≠ compelled := by
  have no := Aquinas.MoralSinGravity.complete_involuntariness_excludes_sin culpable voluntary whollyInvoluntary compelled force control imputation
  exact ⟨⟨imputation _ chosen,no⟩,fun eq => no (eq ▸ chosen)⟩

end Aquinas.TheObjectOfFaultAndTheFreedomOfItsCause
