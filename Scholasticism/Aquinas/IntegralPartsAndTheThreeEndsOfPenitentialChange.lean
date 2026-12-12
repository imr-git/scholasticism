import Scholasticism.Aquinas.TheActsOfOneSacramentAndTheirOrderTowardReconciliation

namespace Aquinas.IntegralPartsAndTheThreeEndsOfPenitentialChange

/-- III.90.3, arg. 1. The objection begins with sin predicable of interior, spoken and enacted faults. To apply the same species division to each penitential act one needs a transfer of complete predication to each act. -/
theorem predicating_sin_of_each_completed_mode_supports_a_species_division_only_for_the_subjects_of_that_predicate
    {A : Type}
    (heart voice deed : A)
    (entireFault entirePenance : A → Prop)
    (examples : entireFault heart ∧ entireFault voice ∧ entireFault deed)
    (proposed : ∀ a, entireFault a → entirePenance a) :
    entirePenance heart ∧ entirePenance voice ∧ entirePenance deed := ⟨proposed _ examples.1,proposed _ examples.2.1,proposed _ examples.2.2⟩

/-- III.90.3, ad 1. Aquinas distinguishes the point at which a fault is complete from the stages realized by a more extended act. A course ending with consent supplies no proof that the good of full penance is likewise complete with consent alone. -/
theorem a_fault_can_be_complete_in_consent_while_another_course_has_speech_and_execution_as_distinct_constituents
    {A : Type}
    (interior full : A)
    (consent spoken executed guilty : A → Prop)
    (firstCase : consent interior ∧ ¬ spoken interior ∧ ¬ executed interior)
    (completeFault : ∀ a, consent a → guilty a)
    (extended : consent full ∧ spoken full ∧ executed full) :
    (guilty interior ∧ ¬ executed interior) ∧ (guilty full ∧ spoken full ∧ executed full) ∧ interior ≠ full := ⟨⟨completeFault _ firstCase.1,firstCase.2.2⟩,⟨completeFault _ extended.1,extended.2⟩,fun eq => firstCase.2.1 (eq ▸ extended.2.1)⟩

/-- III.90.3, arg. 2. The objection moves from confession and satisfaction intended within contrition to an actual inclusion of those integral acts. Its difficulty depends on reading virtual containment as essential. -/
theorem containment_of_another_constituent_would_exclude_integrality_only_if_purpose_counted_as_actual_constitution
    (intendsBoth containsActually integral : Prop)
    (purpose : intendsBoth)
    (transfer : intendsBoth → containsActually)
    (distinctParts : integral → ¬ containsActually) :
    ¬ integral := fun h => distinctParts h (transfer purpose)

/-- III.90.3, ad 2. Aquinas compares virtual containment within a foundation to the purpose included in contrition. Distinct times of foundation and completion disprove an identification of the two relations. -/
theorem a_foundation_can_support_a_building_before_the_building_is_complete_as_contrition_can_intend_the_remaining_acts
    {T : Type}
    (beginning ending : T)
    (foundation finished purpose outward : T → Prop)
    (construction : foundation beginning ∧ ¬ finished beginning ∧ finished ending)
    (penitent : purpose beginning ∧ ¬ outward beginning) :
    (foundation beginning ∧ ¬ finished beginning) ∧ (purpose beginning ∧ ¬ outward beginning) ∧ beginning ≠ ending := ⟨⟨construction.1,construction.2.1⟩,penitent,fun eq => construction.2.1 (eq ▸ construction.2.2)⟩

/-- III.90.3, arg. 3. The objection adopts the simultaneous presence and equality of segments of a line as a universal condition on integral parts. The ordered penitential sequence then fails that condition. -/
theorem the_analogy_to_simultaneous_segments_of_a_line_excludes_ordered_acts_only_if_every_integral_whole_has_that_geometry
    {T : Type}
    (before afterStage : T)
    (simultaneous : T → T → Prop)
    (integral : Prop)
    (sequence : ¬ simultaneous before afterStage)
    (lineAnalogy : integral → simultaneous before afterStage) :
    ¬ integral := fun h => sequence (lineAnalogy h)

/-- III.90.3, ad 3. The reply distinguishes spatial order, dependence in power, and succession in time. Penitential acts admit the latter two, even though they are not adjacent pieces of a body. -/
theorem temporal_and_causal_order_can_link_actions_which_have_no_spatial_positions_of_their_own
    {A : Type}
    (purpose confession : A)
    (precedes supports locatedBefore : A → A → Prop)
    (sequence : precedes purpose confession)
    (dependence : supports purpose confession)
    (immaterialOrder : ¬ locatedBefore purpose confession) :
    (precedes purpose confession ∧ supports purpose confession) ∧ ¬ (∀ x y, precedes x y → locatedBefore x y) := ⟨⟨sequence,dependence⟩,fun h => immaterialOrder (h _ _ sequence)⟩

/-- III.90.3, s. c.. The counterauthority takes integral parts to be the elements completing the whole. A missing voice case shows what is absent in a single part. -/
theorem completion_requiring_all_three_acts_makes_a_recipient_with_only_the_inward_act_a_test_of_integrality
    {P : Type}
    (person : P)
    (heart voice satisfaction : P → Prop)
    (sorrow : heart person)
    (silence : ¬ voice person) :
    heart person ∧ ¬ (heart person ∧ voice person ∧ satisfaction person) := Aquinas.Tertia.no_single_integral_part_satisfies_the_conjunction_required_of_complete_penance P person heart voice satisfaction sorrow silence

/-- III.90.3, co.. A subjective part instantiates the whole power of the genus in the respect under consideration. A potential part has the whole essence in the comparison with the powers of the soul. A constituent lacking both gives a test against both rival classifications. -/
theorem the_absence_of_the_whole_power_and_of_the_whole_essence_from_one_constituent_excludes_both_rival_classifications
    {A : Type}
    (confession : A)
    (wholePower wholeEssence : A → Prop)
    (subjective potential integral : Prop)
    (onePart : ¬ wholePower confession ∧ ¬ wholeEssence confession)
    (speciesTest : subjective → (∀ a, wholePower a))
    (powersTest : potential → (∀ a, wholeEssence a))
    (alternatives : subjective ∨ potential ∨ integral) :
    ¬ subjective ∧ ¬ potential ∧ integral := by
  have s : ¬ subjective := fun h => onePart.1 (speciesTest h _)
  have p : ¬ potential := fun h => onePart.2 (powersTest h _)
  exact ⟨s,p,(alternatives.resolve_left s).resolve_left p⟩

/-- III.90.4, arg. 1. The objection applies the image of recovery after shipwreck to penance without distinguishing virtue and sacrament. If every act already presupposed baptism, the prebaptismal act would be excluded. -/
theorem the_second_plank_image_would_exclude_prebaptismal_penance_only_if_it_defined_every_act_of_the_virtue
    {A : Type}
    (preparation : A)
    (beforeBaptism afterBaptism penance : A → Prop)
    (prior : beforeBaptism preparation)
    (incompatible : ∀ a, beforeBaptism a → ¬ afterBaptism a)
    (image : ∀ a, penance a → afterBaptism a) :
    ¬ penance preparation := fun h => incompatible _ prior (image _ h)

/-- III.90.4, ad 1. The disposition before baptism can be an act of the virtue. As III.84.6 showed, beginning restoration after a loss has a different order from the act preparing for first regeneration. -/
theorem the_act_preparing_for_baptism_and_the_remedy_after_shipwreck_have_different_relations_to_baptism
    {A : Type}
    (rebuilding preparation : A)
    (firstInRecovery priorToBaptism postbaptismal : A → Prop)
    (secondBuilding : firstInRecovery rebuilding ∧ postbaptismal rebuilding)
    (acts : priorToBaptism preparation)
    (temporal : ∀ a, postbaptismal a → ¬ priorToBaptism a) :
    (firstInRecovery rebuilding ∧ ¬ priorToBaptism rebuilding) ∧ ¬ postbaptismal preparation := Aquinas.TwoOrdersOfRemedyAndTheInstitutionOfPenance.being_first_in_rebuilding_and_being_a_disposition_before_baptism_assign_different_kinds_of_priority rebuilding preparation firstInRecovery priorToBaptism postbaptismal secondBuilding acts temporal

/-- III.90.4, arg. 2. The objection invokes the greater power sufficient for a lesser remedy. This establishes that at least one remedy can address both faults; abolition of a difference of ends would require a further premise. -/
theorem the_greater_remedy_covering_the_lighter_fault_entails_an_overlap_of_effects
    {R : Type}
    (full : R)
    (removesGrave removesLight : R → Prop)
    (strong : removesGrave full)
    (greater : ∀ r, removesGrave r → removesLight r) :
    ∃ r, removesGrave r ∧ removesLight r := ⟨full,strong,greater _ strong⟩

/-- III.90.4, ad 2. The reply denies the converse conversion and accordingly distinguishes the more and less complete remedy. One lighter remedy together with the forward rule refutes equivalence. -/
theorem the_lesser_remedy_can_lack_the_greater_effect_even_when_the_greater_remedy_also_has_the_lesser_effect
    {R : Type}
    (daily : R)
    (clearsGrave clearsLight : R → Prop)
    (forward : ∀ r, clearsGrave r → clearsLight r)
    (dailyUse : clearsLight daily ∧ ¬ clearsGrave daily) :
    (∀ r, clearsGrave r → clearsLight r) ∧ ¬ (∀ r, clearsLight r → clearsGrave r) := ⟨forward,fun converse => dailyUse.2 (converse _ dailyUse.1)⟩

/-- III.90.4, arg. 3. The objection transfers the division between later remedies to the time before baptism. The transfer needs an independent kind of change corresponding to each kind of earlier fault. -/
theorem the_presence_of_both_grave_and_lighter_faults_before_baptism_would_yield_two_aims_only_if_the_kind_of_fault_alone_fixed_the_division
    {F E : Type}
    (grave light : F)
    (aim : F → E)
    (faults : grave ≠ light)
    (injects : ∀ a b, aim a = aim b → a = b) :
    aim grave ≠ aim light := fun equal => faults (injects _ _ equal)

/-- III.90.4, ad 3. Aquinas asserts that the lighter fault does not occur in isolation before baptism. III.87.4 then excludes pardon of the lighter fault with a retained mortal obstacle. These premises supply no separate prebaptismal case of isolated venial pardon. -/
theorem a_lighter_fault_before_baptism_needs_no_independent_rite_if_it_cannot_be_pardoned_while_the_associated_grave_obstacle_remains
    {P : Type}
    (person : P)
    (beforeLight grave grace pardoned : P → Prop)
    (minor : beforeLight person)
    (accompanies : ∀ p, beforeLight p → grave p)
    (excludes : ∀ p, grave p → ¬ grace p)
    (requisite : ∀ p, pardoned p → grace p) :
    grave person ∧ ¬ pardoned person := ⟨accompanies _ minor,Aquinas.Tertia.an_unremitted_mortal_fault_excludes_the_grace_required_for_remission_of_a_venial_fault P person grave grace pardoned (accompanies _ minor) excludes requisite⟩

/-- III.90.4, s. c.. Augustine’s sermon distinguishes the uses received in the Church. Lombard IV.16 gives two cases with distinct sacramental correlates; adding the daily practice supplies the third term mentioned by this counterauthority. -/
theorem the_three_practices_transmitted_from_augustine_include_preparation_before_baptism_reconciliation_after_grave_fault_and_daily_petition
    {C : Type}
    (prior later daily : C)
    (preBaptism postBaptism grave needsPenance needsBaptism needsReconciliation dailyFault prays : C → Prop)
    (before : preBaptism prior)
    (afterCase : postBaptism later)
    (weight : grave later)
    (peter : ∀ x, preBaptism x → needsPenance x ∧ needsBaptism x)
    (discipline : ∀ x, postBaptism x → grave x → needsPenance x ∧ needsReconciliation x)
    (dailyCase : dailyFault daily)
    (petition : ∀ x, dailyFault x → prays x) :
    (needsPenance prior ∧ needsBaptism prior) ∧ (needsPenance later ∧ needsReconciliation later) ∧ prays daily := by
  have h := Lombard.the_two_temporal_uses_of_penance_preserve_baptism_and_the_later_need_for_reconciliation prior later preBaptism postBaptism grave needsPenance needsBaptism needsReconciliation before afterCase weight peter discipline
  exact ⟨h.1,h.2,petition _ dailyCase⟩

/-- III.90.4, co.. Aquinas classifies the virtue by the change intended. Pairwise distinct aims of new life, repaired life and more perfect operation distinguish three acts even where their lesser effects overlap. -/
theorem regeneration_repair_of_a_corrupted_life_and_perfecting_an_existing_life_distinguish_three_penitential_acts_by_their_ends
    {A E : Type}
    (prior grave daily : A)
    (aim : A → E)
    (newLife repaired perfected : E)
    (first : aim prior = newLife)
    (second : aim grave = repaired)
    (third : aim daily = perfected)
    (ends : newLife ≠ repaired ∧ newLife ≠ perfected ∧ repaired ≠ perfected) :
    prior ≠ grave ∧ prior ≠ daily ∧ grave ≠ daily := by
  apply And.intro (Aquinas.Tertia.different_ends_can_distinguish_the_kinds_of_penitential_change A E prior grave aim newLife repaired first second ends.1)
  exact ⟨fun eq => ends.2.1 (first.symm.trans ((congrArg aim eq).trans third)),fun eq => ends.2.2 (second.symm.trans ((congrArg aim eq).trans third))⟩

end Aquinas.IntegralPartsAndTheThreeEndsOfPenitentialChange
