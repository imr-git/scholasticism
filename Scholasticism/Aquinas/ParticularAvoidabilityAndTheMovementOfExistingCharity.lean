import Scholasticism.Aquinas.CharityAndGrowth
import Scholasticism.Aquinas.MoralNeedForGrace
import Scholasticism.Aquinas.CausesAndInseparableEffectsInPenitentialRemission

namespace Aquinas.ParticularAvoidabilityAndTheMovementOfExistingCharity

/-- III.87.1, arg. 1. The argument understands resolution as undertaking a single course avoiding all future venial faults. Its conclusion depends both on that scope and on the feasibility of what one can reasonably undertake. -/
theorem a_resolution_to_avoid_every_venial_fault_together_would_be_impossible_under_the_objections_reading_of_amendment
    {P : Type}
    (person : P)
    (trulyRepents jointlyResolves jointlyCan : P → Prop)
    (weakness : ¬ jointlyCan person)
    (demand : ∀ p, trulyRepents p → jointlyResolves p)
    (feasibility : ∀ p, jointlyResolves p → jointlyCan p) :
    ¬ trulyRepents person := fun h => weakness (feasibility _ (demand _ h))

/-- III.87.1, ad 1. Aquinas recalls I–II.109.8 on the scope of ability. Its two-course model separates being able to avoid any specified fault from being able to avoid every fault together. The practical purpose of reducing faults is an additional premise. -/
theorem the_power_to_avoid_each_particular_fault_and_the_purpose_to_reduce_faults_can_coexist_without_a_single_course_that_avoids_all
    {P : Type}
    (person : P)
    (seeksProgress : P → Prop)
    (avoids : Bool → Bool → Prop)
    (interpretation : ∀ c e, avoids c e ↔ c = e)
    (preparation : seeksProgress person) :
    seeksProgress person ∧ (∀ e, ∃ c, avoids c e) ∧ ¬ (∃ c, ∀ e, avoids c e) := by
  obtain ⟨each,noJoint⟩ := Aquinas.MoralNeedForGrace.particular_avoidability_is_not_joint_avoidability
  refine ⟨preparation,?_,?_⟩
  · intro e
    obtain ⟨c,h⟩ := each e
    exact ⟨c,(interpretation c e).2 h⟩
  · rintro ⟨c,uniform⟩
    exact noJoint ⟨c,fun e => (interpretation c e).1 (uniform e)⟩

/-- III.87.1, arg. 2. The case posits death for Christ in sleep and an immediate entrance into glory. It is a counterexample to a present act of explicit recollection as a condition for every remission. -/
theorem the_sleeping_witness_would_refute_an_unqualified_requirement_to_recall_every_fault_at_the_moment_of_its_remission
    {P : Type}
    (witness : P)
    (entersGlory hasVenial recalls : P → Prop)
    (outcome : entersGlory witness)
    (sleep : ¬ recalls witness)
    (purity : ∀ p, entersGlory p → ¬ hasVenial p) :
    (¬ hasVenial witness ∧ ¬ recalls witness) ∧ ¬ (∀ p, ¬ hasVenial p → recalls p) := by
  have h := purity _ outcome
  exact ⟨⟨h,sleep⟩,fun all => sleep (all _ h)⟩

/-- III.87.1, ad 2. The reply takes up the baptism of blood. Accepting suffering for Christ and lack of actual attachment enter the statement of its purifying effect. Sleep by itself gives no information about a previous act of acceptance. -/
theorem the_baptismal_effect_ascribed_to_suffering_accepted_for_christ_is_qualified_by_present_attachment_to_fault
    {P : Type}
    (witness : P)
    (accepted currentlyAttached hasBaptismalEffect mortalCleared venialCleared : P → Prop)
    (acceptance : accepted witness)
    (noObstacle : ¬ currentlyAttached witness)
    (participation : ∀ p, accepted p → ¬ currentlyAttached p → hasBaptismalEffect p)
    (efficacy : ∀ p, hasBaptismalEffect p → mortalCleared p ∧ venialCleared p) :
    hasBaptismalEffect witness ∧ mortalCleared witness ∧ venialCleared witness := by
  have effect := participation _ acceptance noObstacle
  exact ⟨effect,efficacy _ effect⟩

/-- III.87.1, arg. 3. The objection treats fervor as the opposite of the obstacle caused by venial fault and notes the possible absence of explicit displeasure. It has yet to distinguish a virtual rejection included in the act of charity. -/
theorem fervor_can_exclude_an_impediment_without_explicit_displeasure_at_a_particular_fault
    {P : Type}
    (person : P)
    (fervent impeded explicitlyRegrets : P → Prop)
    (love : fervent person)
    (absent : ¬ explicitlyRegrets person)
    (opposition : ∀ p, fervent p → ¬ impeded p) :
    (fervent person ∧ ¬ impeded person) ∧ ¬ explicitlyRegrets person := ⟨⟨love,opposition _ love⟩,absent⟩

/-- III.87.1, ad 3. Virtual displeasure is willingness to reject whatever would obstruct this movement if it came to mind. A present act of love has this scope without an explicit thought of each fault. -/
theorem a_fervent_turn_to_god_can_include_the_rejection_of_an_obstacle_that_is_not_explicitly_recalled
    {P F : Type}
    (person : P)
    (fault : F)
    (explicitlyRecalls implicitlyRejects : P → F → Prop)
    (ferventCharity : P → Prop)
    (movement : ferventCharity person)
    (scope : ∀ f, ferventCharity person → implicitlyRejects person f)
    (overlooked : ¬ explicitlyRecalls person fault) :
    implicitlyRejects person fault ∧ ¬ explicitlyRecalls person fault := Aquinas.Tertia.rejection_included_in_a_general_movement_of_charity_need_not_be_explicit_recollection P F person fault explicitlyRecalls implicitlyRejects ferventCharity movement scope overlooked

/-- III.87.1, s. c.. Aquinas argues from the Church’s daily practice as described by Augustine. Excluding every penitential role would render that practice pointless relative to its stated end. Its meaningful use is the ecclesial premise. -/
theorem the_daily_penitential_practice_is_evidence_against_an_account_making_any_penitential_movement_superfluous
    {R : Type}
    (practice : R)
    (meaningful superfluous : R → Prop)
    (noPenitentialRole : Prop)
    (usage : meaningful practice)
    (consequence : noPenitentialRole → superfluous practice)
    (purpose : ∀ r, meaningful r → ¬ superfluous r) :
    ¬ noPenitentialRole := fun h => purpose _ usage (consequence h)

/-- III.87.1, co.. Mortal aversion and an impediment to readiness have different scope. A venial fault can coexist with charity. This excludes a test based only on having the habit, whereas a present movement can reject the attachment virtually. -/
theorem an_existing_habit_of_charity_with_a_venial_attachment_is_a_counterexample_to_treating_habitual_displeasure_as_sufficient
    {P : Type}
    (person : P)
    (charity habituallyRejects attached remitted : P → Prop)
    (caseGiven : charity person ∧ attached person)
    (habitual : ∀ p, charity p → habituallyRejects p)
    (incompatibility : ∀ p, attached p → ¬ remitted p) :
    (habituallyRejects person ∧ ¬ remitted person) ∧ ¬ (∀ p, habituallyRejects p → remitted p) := by
  have h := habitual _ caseGiven.1
  have n := incompatibility _ caseGiven.2
  exact ⟨⟨h,n⟩,fun all => n (all _ h)⟩

/-- III.87.2, arg. 1. Ephesians 2 supplies the dependence on God’s grace. The objection adds that every effect of grace requires a new infusion at that time. -/
theorem the_dependence_of_remission_on_grace_implies_an_infusion_only_if_grace_cannot_act_through_a_gift_already_present
    {P : Type}
    (forgiven byGrace newInfusion : P → Prop)
    (person : P)
    (remission : forgiven person)
    (cause : ∀ p, forgiven p → byGrace p)
    (renewal : ∀ p, byGrace p → newInfusion p) :
    newInfusion person := renewal _ (cause _ remission)

/-- III.87.2, ad 1. The word new can qualify the act elicited by a grace the person already has. The argument supplies a case of a fresh act whose efficacy does not require an additional habit. -/
theorem a_new_act_of_an_existing_grace_can_be_the_cause_of_pardon_without_a_new_habitual_gift
    {P : Type}
    (person : P)
    (existing acts dislodges remitted newGift : P → Prop)
    (present : existing person ∧ acts person ∧ ¬ newGift person)
    (opposition : ∀ p, existing p → acts p → dislodges p)
    (pardon : ∀ p, dislodges p → remitted p) :
    (remitted person ∧ ¬ newGift person) ∧ ¬ (∀ p, remitted p → newGift p) := by
  have done := pardon _ (opposition _ present.1 present.2.1)
  exact ⟨⟨done,present.2.2⟩,fun all => present.2.2 (all _ done)⟩

/-- III.87.2, arg. 2. The objection combines the necessity of penitence with the infusion attached to the sacraments of the new law. The substitution of the rite for every act supplies the disputed step. -/
theorem substituting_sacramental_penance_for_any_penitential_movement_would_make_new_infusion_necessary
    {P : Type}
    (person : P)
    (pardoned repents sacrament newGift : P → Prop)
    (pardon : pardoned person)
    (necessity : ∀ p, pardoned p → repents p)
    (identification : ∀ p, repents p → sacrament p)
    (effect : ∀ p, sacrament p → newGift p) :
    newGift person := effect _ (identification _ (necessity _ pardon))

/-- III.87.2, ad 2. An explicit or implicit act of the virtue can accompany pardon without sacramental administration. The absence of the priest’s absolution in such a case suffices to distinguish the scope of the requirement. -/
theorem an_interior_act_of_the_virtue_can_meet_the_condition_of_venial_remission_without_the_priests_formal_absolution
    {P : Type}
    (person : P)
    (pardoned acts absolved sacrament : P → Prop)
    (caseGiven : pardoned person ∧ ¬ absolved person)
    (penance : ∀ p, pardoned p → acts p)
    (form : ∀ p, sacrament p → absolved p) :
    acts person ∧ ¬ sacrament person ∧ ¬ (∀ p, pardoned p → sacrament p) := by
  have n : ¬ sacrament person := fun h => caseGiven.2 (form _ h)
  exact ⟨penance _ caseGiven.1,n,fun all => n (all _ caseGiven.1)⟩

/-- III.87.2, arg. 3. The argument infers the restoration of lost grace from the occurrence of a stain. It depends on understanding all stains as privations of the principle of beauty. -/
theorem a_stain_requires_a_new_source_of_beauty_if_every_stain_is_the_privation_of_that_source
    {P : Type}
    (person : P)
    (stain removed lostBeauty needsNewGift : P → Prop)
    (caseGiven : stain person ∧ removed person)
    (privation : ∀ p, stain p → lostBeauty p)
    (restore : ∀ p, lostBeauty p → removed p → needsNewGift p) :
    needsNewGift person := restore _ (privation _ caseGiven.1) caseGiven.2

/-- III.87.2, ad 3. Aquinas uses bodily color or proportion and a coating of dust or mud as distinct cases. Removing a superimposed impediment and restoring the lost source of beauty call for different explanations. -/
theorem a_layer_of_dust_can_obscure_an_existing_beauty_while_a_missing_due_proportion_is_a_privation
    {P : Type}
    (dusty deprived : P)
    (dueBeauty impeded seemsStained : P → Prop)
    (coating : dueBeauty dusty ∧ impeded dusty)
    (loss : ¬ dueBeauty deprived)
    (surface : ∀ p, impeded p → seemsStained p)
    (privation : ∀ p, ¬ dueBeauty p → seemsStained p) :
    (seemsStained dusty ∧ dueBeauty dusty) ∧ (seemsStained deprived ∧ ¬ dueBeauty deprived) ∧ dusty ≠ deprived := ⟨⟨surface _ coating.2,coating.1⟩,⟨privation _ loss,loss⟩,fun eq => loss (eq ▸ coating.1)⟩

/-- III.87.2, s. c.. The counterauthority recalls the earlier discussion of loss and decrease of charity. II–II.24.10 supplies the nonentailment from a disposition to lose charity to actual withdrawal from its end. -/
theorem a_venial_fault_can_dispose_toward_losing_charity_without_having_removed_the_habit_that_would_need_reinfusion
    {A : Type}
    (venial : A)
    (disposesToLoss withdrawsFromEnd : A → Prop)
    (disposition : disposesToLoss venial)
    (orderOfEnd : ¬ withdrawsFromEnd venial) :
    (disposesToLoss venial ∧ ¬ withdrawsFromEnd venial) ∧ ¬ (∀ a, disposesToLoss a → withdrawsFromEnd a) := ⟨⟨disposition,orderOfEnd⟩,Aquinas.CharityAndGrowth.being_disposed_to_lose_a_habit_does_not_establish_a_present_decrease disposesToLoss withdrawsFromEnd venial disposition orderOfEnd⟩

/-- III.87.2, co.. Aquinas gives an asymmetric conclusion. An act of grace can remove the obstacle without a new habitual gift. In a free agent the new infusion includes such a movement, and therefore brings remission too. -/
theorem a_fresh_infusion_with_its_free_movement_can_remove_a_venial_impediment_although_an_act_of_existing_charity_already_suffices
    {P : Type}
    (person : P)
    (acts pardoned newGift : P → Prop)
    (caseGiven : acts person ∧ ¬ newGift person)
    (opposition : ∀ p, acts p → pardoned p)
    (accompaniment : ∀ p, newGift p → acts p) :
    (∀ p, newGift p → pardoned p) ∧ ¬ (∀ p, pardoned p → newGift p) := ⟨fun p h => opposition _ (accompaniment p h),fun all => caseGiven.2 (all _ (opposition _ caseGiven.1))⟩

end Aquinas.ParticularAvoidabilityAndTheMovementOfExistingCharity
