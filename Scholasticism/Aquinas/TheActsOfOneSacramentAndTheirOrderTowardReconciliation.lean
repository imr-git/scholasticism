import Scholasticism.Lombard.SatisfactionAndConfessionArguments
import Scholasticism.Aquinas.TheOriginOfAWorkAndTheTwoReadingsOfDeadWorks

namespace Aquinas.TheActsOfOneSacramentAndTheirOrderTowardReconciliation

/-- III.90.1, arg. 1. The opening objection identifies divine simplicity as a premise for excluding material plurality in the rite. Its inference needs a rule extending simplicity of the efficient agent to its instruments. -/
theorem simplicity_of_the_divine_agent_would_exclude_several_material_parts_only_if_it_transferred_to_the_instruments
    {D R : Type}
    (god : D)
    (penance : R)
    (simple : D → Prop)
    (worksThrough : D → R → Prop)
    (withoutParts : R → Prop)
    (onePower : simple god)
    (instrument : worksThrough god penance)
    (transfer : ∀ a r, simple a → worksThrough a r → withoutParts r) :
    withoutParts penance := transfer _ _ onePower instrument

/-- III.90.1, ad 1. The reply places simplicity on the side of the divine power and plurality on the side of the acts through which it works. Two distinct acts suffice to refute a restriction to one instrument. -/
theorem one_and_the_same_agent_can_operate_through_several_distinct_penitential_acts
    {D A : Type}
    (god : D)
    (confession satisfaction : A)
    (simple : D → Prop)
    (worksThrough : D → A → Prop)
    (onePower : simple god)
    (acts : worksThrough god confession ∧ worksThrough god satisfaction)
    (distinctActs : confession ≠ satisfaction) :
    simple god ∧ ¬ (∀ x y, worksThrough god x → worksThrough god y → x = y) := ⟨onePower,fun all => distinctActs (all _ _ acts.1 acts.2)⟩

/-- III.90.1, arg. 2. The objection combines simplicity of a habit with an analogy to baptism and other rites. The two premises jointly exclude the proposed parts if every relevant division falls under one of those respects. -/
theorem excluding_parts_from_both_the_habit_and_the_rite_would_exhaust_the_two_respects_considered
    (hasParts habitParts ritualParts : Prop)
    (division : hasParts → habitParts ∨ ritualParts)
    (habit : ¬ habitParts)
    (analogy : ¬ ritualParts) :
    ¬ hasParts := fun h => (division h).elim habit analogy

/-- III.90.1, ad 2. Contrition and confession issue from the virtue as acts; they enter sacramental penance as elements of its matter. The material role of these acts differs from that of external water or oil. -/
theorem several_acts_can_be_effects_of_one_habit_and_material_parts_of_the_sacrament
    {A : Type}
    (contrition confession : A)
    (effectOfHabit constituent : A → Prop)
    (habitActs : effectOfHabit contrition ∧ effectOfHabit confession)
    (material : constituent contrition ∧ constituent confession)
    (different : contrition ≠ confession) :
    (effectOfHabit contrition ∧ effectOfHabit confession) ∧ (∃ x y, constituent x ∧ constituent y ∧ x ≠ y) := ⟨habitActs,Aquinas.Tertia.several_actions_on_the_side_of_the_penitent_can_make_up_the_matter_of_one_sacrament A contrition confession constituent material.1 material.2 different⟩

/-- III.90.1, arg. 3. The objection treats the fault as exhausting the relevant matter. Its inference requires every sacramental part to be a part of the fault. -/
theorem an_indivisible_fault_would_exclude_parts_of_penance_if_all_its_parts_had_to_be_parts_of_that_fault
    {A : Type}
    (partOfPenance partOfFault : A → Prop)
    (indivisible : ∀ x, ¬ partOfFault x)
    (transfer : ∀ x, partOfPenance x → partOfFault x) :
    ¬ (∃ x, partOfPenance x) := fun ⟨x,h⟩ => indivisible _ (transfer x h)

/-- III.90.1, ad 3. III.84.2 identified the fault as the object which penitential acts oppose. The acts can be immediately employed in the sacrament even as the fault is something to undo. -/
theorem distinguishing_the_proper_matter_of_penance_from_its_object_leaves_the_fault_as_remote_matter
    {X : Type}
    (fault sorrow : X)
    (directedAgainst : X → X → Prop)
    (employed toBeUndone toBeCommitted : X → Prop)
    (act : employed sorrow)
    (target : directedAgainst sorrow fault)
    (endOfAct : toBeUndone fault)
    (opposition : ∀ x, toBeUndone x → ¬ toBeCommitted x) :
    (∃ x y, employed x ∧ directedAgainst x y ∧ toBeUndone y) ∧ ¬ toBeCommitted fault := Aquinas.TheActsOfPenanceTheirSignsAndTheirObject.the_fault_can_be_remote_matter_precisely_because_it_is_to_be_destroyed_by_the_acts_used_as_proximate_matter fault sorrow directedAgainst employed toBeUndone toBeCommitted act target endOfAct opposition

/-- III.90.1, s. c.. The counterauthority assigns parts according to the completion of the whole. The Master’s corresponding threefold requirement supplies a specific test case with two present and one absent. -/
theorem the_threefold_requirement_for_perfected_penance_rules_out_completion_by_contrition_and_confession_alone
    {P : Type}
    (person : P)
    (heart voice work complete : P → Prop)
    (three : ∀ p, complete p → heart p ∧ voice p ∧ work p)
    (inward : heart person)
    (acknowledgment : voice person)
    (missingWork : ¬ work person) :
    (heart person ∧ voice person ∧ ¬ complete person) ∧ ¬ (∀ p, heart p → voice p → complete p) := Lombard.the_three_parts_required_for_perfected_penance_distinguish_inward_contrition_confession_and_satisfaction person heart voice work complete three inward acknowledgment missingWork

/-- III.90.1, co.. Aristotle’s account of a whole under form and its parts under matter supplies the rule. The acts are distinct and necessary to this whole as matter. It follows that two distinct parts are present. -/
theorem several_distinct_acts_required_as_matter_have_the_character_of_material_parts_of_one_penitential_whole
    {A : Type}
    (contrition confession : A)
    (material required part : A → Prop)
    (one : material contrition ∧ required contrition)
    (two : material confession ∧ required confession)
    (distinctActs : contrition ≠ confession)
    (philosophical : ∀ a, material a → required a → part a) :
    ∃ x y, part x ∧ part y ∧ x ≠ y := ⟨contrition,confession,philosophical _ one.1 one.2,philosophical _ two.1 two.2,distinctActs⟩

/-- III.90.2, arg. 1. The objection locates contrition in the heart and confession and satisfaction in speech and action. It excludes the first only on an unqualified requirement of perceptibility in each part. -/
theorem contrition_would_be_excluded_if_every_constituent_had_to_be_sensible_in_its_own_essence
    {A : Type}
    (contrition : A)
    (inward sensible part : A → Prop)
    (heart : inward contrition)
    (hidden : ∀ a, inward a → ¬ sensible a)
    (demand : ∀ a, part a → sensible a) :
    ¬ part contrition := fun h => hidden _ heart (demand _ h)

/-- III.90.2, ad 1. The reply makes a distinction between what contrition is and the exterior acts it embraces in purpose. The penitent can intend confession and satisfaction before either act is complete. -/
theorem inward_contrition_can_include_a_purpose_of_exterior_confession_and_satisfaction_before_either_is_performed
    {P : Type}
    (person : P)
    (contrite intendsConfession intendsSatisfaction hasSpoken hasSatisfied : P → Prop)
    (inward : contrite person)
    (directed : ∀ p, contrite p → intendsConfession p ∧ intendsSatisfaction p)
    (pending : ¬ hasSpoken person ∧ ¬ hasSatisfied person) :
    (intendsConfession person ∧ intendsSatisfaction person) ∧ ¬ (hasSpoken person ∨ hasSatisfied person) := ⟨directed _ inward,fun h => h.elim pending.1 pending.2⟩

/-- III.90.2, arg. 2. The objection takes a feature of the completed new-law rite and predicates it separately of each constituent. Satisfaction is excluded only if that distributive step is granted. -/
theorem the_objection_from_conferred_grace_requires_each_part_to_confer_grace_by_itself
    {A : Type}
    (satisfaction : A)
    (part givesGraceAlone : A → Prop)
    (notAlone : ¬ givesGraceAlone satisfaction)
    (distributes : ∀ a, part a → givesGraceAlone a) :
    ¬ part satisfaction := fun h => notAlone (distributes _ h)

/-- III.90.2, ad 2. The reply distinguishes the purpose of satisfying from its subsequent execution and compares an adult’s disposition for baptism. A benefit at the initial moment can coexist with later increase. -/
theorem satisfaction_intended_and_satisfaction_executed_can_relate_to_the_first_gift_and_its_increase_at_distinct_times
    {T : Type}
    (inward performance : T)
    (intends executes receives increases : T → Prop)
    (stages : intends inward ∧ executes performance)
    (initialGift : ∀ t, intends t → receives t)
    (furtherGift : ∀ t, executes t → increases t)
    (beforeAction : ¬ executes inward) :
    (receives inward ∧ increases performance) ∧ inward ≠ performance := ⟨⟨initialGift _ stages.1,furtherGift _ stages.2⟩,fun eq => beforeAction (eq ▸ stages.2)⟩

/-- III.90.2, arg. 3. Luke 3 speaks of worthy fruits of penance. The objection invokes the difference between a whole’s fruit and a constituent in the same relation. -/
theorem calling_satisfaction_a_fruit_would_exclude_its_being_a_part_only_within_one_and_the_same_respect
    {X : Type}
    (satisfaction : X)
    (fruit part : X → Prop)
    (john : fruit satisfaction)
    (excludes : ∀ x, fruit x → ¬ part x) :
    ¬ part satisfaction := excludes _ john

/-- III.90.2, ad 3. Satisfaction follows from the virtue as its fruit and enters the sacrament as a material part. Distinguishing the two correlates resolves the appearance of contradiction. -/
theorem the_same_satisfaction_can_be_a_fruit_of_the_habit_and_a_part_of_the_rite_because_the_correlates_differ
    {A R : Type}
    (satisfaction : A)
    (virtue rite : R)
    (fruitOf partOf : A → R → Prop)
    (fruit : fruitOf satisfaction virtue)
    (material : partOf satisfaction rite)
    (exclusion : ∀ a r, fruitOf a r → ¬ partOf a r) :
    (fruitOf satisfaction virtue ∧ partOf satisfaction rite) ∧ virtue ≠ rite := ⟨⟨fruit,material⟩,fun eq => exclusion _ _ fruit (eq ▸ material)⟩

/-- III.90.2, arg. 4. Interior consent can complete a fault. The inference to the completeness of penitential repair requires that an act adequate for wrongdoing under one respect suffice for the corresponding good. -/
theorem the_completion_of_a_wrong_in_interior_consent_yields_the_same_sufficiency_for_its_remedy_only_under_a_symmetry_principle
    (consent completesWrong fullRepair : Prop)
    (interior : consent)
    (act : consent → completesWrong)
    (transfer : completesWrong → fullRepair) :
    fullRepair := transfer (act interior)

/-- III.90.2, ad 4. Aquinas invokes Dionysius on an integral cause of good. An omission can prevent the whole from being complete even when two of its required goods are already present. -/
theorem a_single_defect_can_spoil_an_act_while_the_corresponding_integral_good_requires_every_constituent
    {P : Type}
    (person : P)
    (inward spoken performed integral : P → Prop)
    (requirement : ∀ p, integral p → inward p ∧ spoken p ∧ performed p)
    (heart : inward person)
    (mouth : spoken person)
    (lacking : ¬ performed person) :
    inward person ∧ spoken person ∧ ¬ integral person := (Lombard.the_three_parts_required_for_perfected_penance_distinguish_inward_contrition_confession_and_satisfaction person inward spoken performed integral requirement heart mouth lacking).1

/-- III.90.2, s. c.. The counterargument uses the essential division of a composite rather than the material division of the penitent’s acts. That division supplies a genuine point to its proposal about absolution. -/
theorem absolution_is_an_essential_part_on_the_matter_and_form_division_just_as_soul_is_a_form_in_the_human_analogy
    {X : Type}
    (absolution soul : X)
    (isForm essentialPart : X → Prop)
    (forms : isForm absolution ∧ isForm soul)
    (division : ∀ x, isForm x → essentialPart x) :
    essentialPart absolution ∧ essentialPart soul := ⟨division _ forms.1,division _ forms.2⟩

/-- III.90.2, ad 5. The closing reply refers back to the determination’s distinction between essential and material divisions. Absolution belongs to the former while the three acts are counted under the latter. -/
theorem absolution_can_be_a_formal_part_without_adding_a_fourth_entry_to_the_list_of_the_penitents_material_acts
    {X : Type}
    (absolution : X)
    (ministerial penitentAct formal material : X → Prop)
    (office : ministerial absolution ∧ formal absolution)
    (agents : ∀ x, ministerial x → ¬ penitentAct x)
    (domain : ∀ x, material x → penitentAct x) :
    formal absolution ∧ ¬ material absolution := ⟨office.2,fun h => agents _ office.1 (domain _ h)⟩

/-- III.90.2, co.. The material division takes its reason from the intended restoration of friendship. Contrition expresses the will to repair, confession submits the penitent to judgment, and satisfaction carries out the assigned repair. -/
theorem reconciliation_of_friendship_requires_a_voluntary_repair_submission_to_the_injured_partys_judgment_and_execution_of_the_determined_repair
    {A : Type}
    (contrition confession satisfaction : A)
    (willing submission execution : A → Prop)
    (contrite confesses satisfies : A → Prop)
    (acts : contrite contrition ∧ confesses confession ∧ satisfies satisfaction)
    (disposition : ∀ a, contrite a → willing a)
    (keys : ∀ a, confesses a → submission a)
    (reparation : ∀ a, satisfies a → execution a) :
    ∃ x y z, willing x ∧ submission y ∧ execution z := Aquinas.Tertia.reconciliation_joins_the_will_to_repair_submission_to_judgment_and_the_execution_of_repair A contrition confession satisfaction willing submission execution (disposition _ acts.1) (keys _ acts.2.1) (reparation _ acts.2.2)

end Aquinas.TheActsOfOneSacramentAndTheirOrderTowardReconciliation
