import Scholasticism.Aquinas.Power
import Scholasticism.Aquinas.MoralVirtueConnection
import Scholasticism.Aquinas.EnduringPurposeAndTheDistributionOfDutiesDisputed

namespace Aquinas.ReadinessInTheAbsenceOfOpportunityAndTheFixedPastDisputed

/-- II-II.152.3, arg. 1. The objection takes what is given at birth as the whole of the virtue. The newborn in Aquinas’s example has no chosen purpose of dedication, giving a witness against sufficiency of the initial condition. -/
theorem the_condition_of_a_newborn_does_not_suffice_for_a_chosen_dedication
    {P : Type}
    (condition purpose : P → Prop)
    (newborn : P)
    (material : condition newborn)
    (noIntention : ¬ purpose newborn) :
    ¬ (∀ p, condition p → purpose p) := Aquinas.VirginityAndPurpose.physical_condition_alone_does_not_determine_a_moral_purpose condition purpose newborn material noIntention

/-- II-II.152.3, arg. 2. The objection invokes the connection of virtues and challenges a reading that would condemn marriage. A married virtuous person lacking one material state suffices to refute the distributive material interpretation. -/
theorem the_connection_of_virtues_would_exclude_married_persons_only_if_formal_connection_required_every_material_state
    {P : Type}
    (virtuous married hasMaterialState : P → Prop)
    (person : P)
    (character : virtuous person)
    (marriage : married person)
    (circumstance : ¬ hasMaterialState person) :
    married person ∧ ¬ (∀ p, virtuous p → hasMaterialState p) := ⟨marriage,fun h => circumstance (h person character)⟩

/-- II-II.152.3, arg. 3. The objector invokes penance and Jerome’s account of irreparability. A distinction between a renewed resolution and an irreversible history blocks the inference from the latter to a permanent lack of the former. -/
theorem jeromes_saying_about_restoration_poses_an_objection_only_when_recovering_virtue_requires_recovering_every_past_condition
    {P : Type}
    (renewedPurpose unexperienced : P → Prop)
    (penitent : P)
    (renewal : renewedPurpose penitent)
    (past : ¬ unexperienced penitent) :
    ¬ (∀ p, renewedPurpose p → unexperienced p) := fun h => past (h penitent renewal)

/-- II-II.152.3, arg. 4. The objection reasons from the loss of a condition without sin in marriage. It bears on the loss of a previously vowed purpose only on the additional premise that the change of state breaches such a vow. -/
theorem a_change_of_state_in_a_lawful_marriage_only_conflicts_with_the_inamissibility_claim_if_the_state_and_the_vow_are_equated
    {A : Type}
    (changesState breachesVow : A → Prop)
    (marriage : A)
    (material : changesState marriage)
    (noPriorBond : ¬ breachesVow marriage) :
    ¬ (∀ a, changesState a → breachesVow a) := fun h => noPriorBond (h marriage material)

/-- II-II.152.3, arg. 5. The objection argues from the parallel enumeration of widowed, married and virginal chastity. Distinct forms in a common class can differ with regard to the specific purpose assigned to one of them. -/
theorem being_listed_alongside_other_states_does_not_decide_whether_each_has_the_same_formal_ground
    {S : Type}
    (formOfChastity distinctivePurpose : S → Prop)
    (first second : S)
    (common : formOfChastity first ∧ formOfChastity second)
    (difference : distinctivePurpose first ∧ ¬ distinctivePurpose second) :
    ¬ (∀ s t, formOfChastity s → formOfChastity t → (distinctivePurpose s ↔ distinctivePurpose t)) := fun h => difference.2 ((h first second common.1 common.2).1 difference.1)

/-- II-II.152.3, s. c.. The contrary cites Ambrose. Aquinas’s reasoning assigns praise to dedication for a particular end. The theological assignment of value to divine contemplation is an explicit premise. -/
theorem ambroses_praise_of_dedicated_virginity_can_be_related_to_the_special_end_assigned_to_it
    {A : Type}
    (forContemplation orderedToHigherGood praiseworthy : A → Prop)
    (dedication : A)
    (purpose : forContemplation dedication)
    (order : ∀ a, forContemplation a → orderedToHigherGood a)
    (value : ∀ a, orderedToHigherGood a → praiseworthy a) :
    praiseworthy dedication := Aquinas.VirginityAndPurpose.setting_aside_a_lesser_good_can_be_ordered_to_the_good_of_contemplation forContemplation orderedToHigherGood praiseworthy dedication purpose order value

/-- II-II.152.3, ad 1. Given that the virtue includes choosing a lasting purpose for God, a person possessing only the material circumstance falls outside that definition. This is the sense Aquinas assigns to Augustine’s praise. -/
theorem augustines_praise_of_a_dedication_to_god_requires_a_formal_condition_absent_in_the_newborn
    {P : Type}
    (material purposeForGod dedicatedVirtue : P → Prop)
    (newborn : P)
    (initial : material newborn)
    (noPurpose : ¬ purposeForGod newborn)
    (form : ∀ p, dedicatedVirtue p → purposeForGod p) :
    material newborn ∧ ¬ dedicatedVirtue newborn := ⟨initial,fun h => noPurpose (form newborn h)⟩

/-- II-II.152.3, ad 2. Aquinas appeals to the connection doctrine of I–II.65 and uses poverty without opportunities for magnificent expenditure, and prosperity without present adversity. Here the connection premises apply to formal virtues, while opportunity for a particular performance is tracked separately. -/
theorem formal_connection_through_prudence_can_hold_in_a_person_lacking_the_opportunity_for_a_particular_virtuous_act
    {P V : Type}
    (hasVirtue rightEnd opportunity : P → V → Prop)
    (prudent : P → Prop)
    (person : P)
    (held other : V)
    (one : hasVirtue person held)
    (choice : ∀ p v, hasVirtue p v → prudent p)
    (ends : ∀ p, prudent p → ∀ v, rightEnd p v)
    (formation : ∀ p v, prudent p → rightEnd p v → hasVirtue p v)
    (circumstance : ¬ opportunity person other) :
    hasVirtue person other ∧ ¬ opportunity person other := ⟨Aquinas.MoralVirtueConnection.perfect_moral_virtues_are_connected_through_prudence hasVirtue rightEnd prudent person held one choice ends formation other,circumstance⟩

/-- II-II.152.3, ad 3. Aquinas explicitly invokes the Prima Pars on past events. Penance can restore a purpose in the present. Every history with the same past still contains an event that already occurred. The theorem distinguishes two senses of restoration and makes no claim about the physiology of either. -/
theorem a_renewed_purpose_is_compatible_with_the_impossibility_of_undoing_a_fixed_past_event
    {H E : Type}
    (actual : H)
    (experience : E)
    (occurred : H → E → Prop)
    (samePast : H → H → Prop)
    (renewed : H → Prop)
    (renewal : renewed actual)
    (fact : occurred actual experience)
    (preserves : ∀ w v e, samePast w v → occurred w e → occurred v e) :
    renewed actual ∧ ¬ (∃ h, samePast actual h ∧ ¬ occurred h experience) := ⟨renewal,Aquinas.Prima.a_fixed_past_event_cannot_be_unhappened H E actual experience occurred samePast fact preserves⟩

/-- II-II.152.3, ad 4. Aquinas construes virginity as a virtue here under a purpose confirmed by vow. His own analysis of a vow supplies the commitment and prior deliberation. That bond explains what is missing from the example of a marriage where no such prior vow was made. -/
theorem the_vow_in_augustines_description_adds_a_promise_to_a_deliberately_chosen_purpose
    {A : Type}
    (vow promise purpose deliberated : A → Prop)
    (dedication : A)
    (witness : vow dedication)
    (completion : ∀ a, vow a → promise a)
    (commitment : ∀ a, promise a → purpose a)
    (counsel : ∀ a, purpose a → deliberated a) :
    promise dedication ∧ purpose dedication ∧ deliberated dedication := Aquinas.VowsAndPromise.a_vow_implies_purpose_and_prior_deliberation vow promise purpose deliberated completion commitment counsel dedication witness

/-- II-II.152.3, ad 5. Aquinas holds marital chastity good and assigns a further special purpose to virginal dedication. The marital case therefore witnesses that the broader virtue can be present where that special dedication is absent. The comparison with widowed chastity uses his ranking of forms. -/
theorem the_marital_case_distinguishes_general_chastity_from_the_perpetual_dedication_defined_by_aquinas
    {A : Type}
    (chaste perpetual special : A → Prop)
    (marriedAct : A)
    (ordered : chaste marriedAct)
    (distinct : ¬ perpetual marriedAct)
    (form : ∀ a, special a → perpetual a) :
    ∃ a, chaste a ∧ ¬ special a := Aquinas.VirginityAndPurpose.a_special_purpose_can_distinguish_a_dedication_within_chastity chaste perpetual special marriedAct ordered distinct form

end Aquinas.ReadinessInTheAbsenceOfOpportunityAndTheFixedPastDisputed
