import Scholasticism.Aquinas.ThePositiveGiftsOfBaptismAndTheirPossessionInInfancy

namespace Aquinas.OpeningTheKingdomAndReceivingBaptismWithoutInsincerity

/-- III.69.7, arg. 1. The objection reads the open door in Revelation 4 as the universal opening through the Passion. The premise that an open door need not be opened again settles only that universal respect. -/
theorem the_once_accomplished_opening_by_the_passion_excludes_another_opening_in_that_same_universal_respect
    {G : Type}
    (kingdom : G)
    (openNow requiresFreshUniversalOpening : G → Prop)
    (passion : openNow kingdom)
    (already : ∀ g, openNow g → ¬ requiresFreshUniversalOpening g) :
    ¬ requiresFreshUniversalOpening kingdom := already _ passion

/-- III.69.7, ad 1. Aquinas answers by treating incorporation as an application of the universal cause. Once the individual is pardoned and shares in satisfaction, the prior two-part obstacle test applies to this person. -/
theorem applying_the_power_of_the_passion_to_a_member_proves_a_personal_opening_under_the_universal_opening
    {P : Type}
    (subject : P)
    (fault debt barred shares : P → Prop)
    (pardon : ¬ fault subject)
    (union : shares subject)
    (satisfaction : ∀ p, shares p → ¬ debt p)
    (objectionGround : ∀ p, barred p → fault p ∨ debt p) :
    ¬ barred subject := Aquinas.Tertia.removing_both_fault_and_penal_debt_removes_the_specified_obstacle_to_entry P subject fault debt barred pardon (satisfaction _ union) objectionGround

/-- III.69.7, arg. 2. John 3 supplies the chronology. The objector imagines an early recipient dying before Christ opened the way. On the stated historical premise this case disproves immediate actual admission for every recipient at every time. -/
theorem a_baptism_before_the_passion_challenges_identification_of_its_effect_with_immediate_actual_entry
    {P : Type}
    (early : P)
    (baptized beforePassion entersThen : P → Prop)
    (caseGiven : baptized early ∧ beforePassion early)
    (chronology : ∀ p, beforePassion p → ¬ entersThen p) :
    ¬ (∀ p, baptized p → entersThen p) := fun h => chronology _ caseGiven.2 (h _ caseGiven.1)

/-- III.69.7, ad 2. The reply distinguishes the actual Passion from its prior presence in the faith of believers. Lombard IV.1 c.7 gives the same logical distinction for an earlier recipient at rest in Abraham’s bosom. Aquinas applies the distinction in the hypothetical case of someone baptized before the Passion. -/
theorem in_a_pre_passion_case_a_certain_hope_of_entry_can_coexist_with_pardon_and_actual_waiting
    {P : Type}
    (person : P)
    (remedy cleansed rested awaiting entered : P → Prop)
    (caseGiven : remedy person ∧ rested person)
    (remission : ∀ p, remedy p → cleansed p)
    (restRule : ∀ p, rested p → awaiting p)
    (hope : ∀ p, awaiting p → ¬ entered p) :
    (cleansed person ∧ rested person ∧ awaiting person ∧ ¬ entered person) ∧ ¬ (∀ p, cleansed p → entered p) := Lombard.bedes_expectant_rest_distinguishes_remission_from_immediate_entrance_into_heaven person remedy cleansed rested awaiting entered caseGiven remission restRule hope

/-- III.69.7, arg. 3. The objector analogizes from a debt discharged in purgatory to a continuing bodily condition. Identifying every temporal penalty with a bar to entry would indeed make mortality enough to bar the recipient. -/
theorem the_inference_from_mortality_to_an_unopened_kingdom_treats_every_penalty_like_a_purgatorial_obligation
    {P : Type}
    (person : P)
    (mortal penalty barred : P → Prop)
    (condition : mortal person)
    (classifies : ∀ p, mortal p → penalty p)
    (transfer : ∀ p, penalty p → barred p) :
    barred person := transfer _ (classifies _ condition)

/-- III.69.7, ad 3. Aquinas applies the earlier distinction between personal guilt and the condition of nature. A person under the burden of mortality who has neither fault nor personal debt supplies a counterexample to the proposal that mortality bars access. -/
theorem the_bodily_condition_that_ends_in_death_is_distinct_from_a_personal_barrier_to_entry
    {P : Type}
    (person : P)
    (mortal fault debt barred : P → Prop)
    (condition : mortal person)
    (pardon : ¬ fault person)
    (release : ¬ debt person)
    (basis : ∀ p, barred p → fault p ∨ debt p) :
    mortal person ∧ ¬ (∀ p, mortal p → barred p) := ⟨condition,fun h => Aquinas.Tertia.removing_both_fault_and_penal_debt_removes_the_specified_obstacle_to_entry P person fault debt barred pardon release basis (h _ condition)⟩

/-- III.69.7, s. c.. Bede excludes any need for heaven first to open for Christ at his own baptism. His exegesis reads what appeared there as manifesting the way for those who receive baptism. The formal distinction denoted here is between public manifestation for others and first possession for Christ. -/
theorem bedes_gloss_reads_the_open_heavens_at_the_jordan_as_a_sign_for_other_recipients
    {P : Type}
    (christ recipient : P)
    (neededOpening applicableSign : P → Prop)
    (prior : ¬ neededOpening christ)
    (signForMembers : applicableSign recipient)
    (caseGiven : neededOpening recipient) :
    applicableSign recipient ∧ christ ≠ recipient := ⟨signForMembers,fun he => prior (he ▸ caseGiven)⟩

/-- III.69.8, arg. 1. The objection counts the faults removed. If a fault present in an adult is absent in a child, removal of what each has yields unequal collections of forgiven offenses even when the clearing rule is the same. -/
theorem one_recipient_can_have_a_particular_fault_remitted_that_another_recipient_never_had
    {P F : Type}
    (adult child : P)
    (offense : F)
    (has forgiven : P → F → Prop)
    (difference : has adult offense ∧ ¬ has child offense)
    (scopeRule : ∀ p f, forgiven p f ↔ has p f) :
    forgiven adult offense ∧ ¬ forgiven child offense := ⟨(scopeRule _ _).2 difference.1,fun h => difference.2 ((scopeRule _ _).1 h)⟩

/-- III.69.8, ad 1. The reply locates differences in the subjects. An equal standard clears every fault it finds and can forgive a fault in only one person because only that person had it. -/
theorem a_common_rule_remitting_every_fault_present_can_extend_to_different_faults_in_different_people
    {P F : Type}
    (first second : P)
    (extra : F)
    (existed remitted : P → F → Prop)
    (cases : existed first extra ∧ ¬ existed second extra)
    (clearing : ∀ p f, existed p f ↔ remitted p f) :
    (∀ p f, existed p f → remitted p f) ∧ remitted first extra ∧ ¬ remitted second extra := ⟨fun p f => (clearing p f).1,(clearing _ _).1 cases.1,fun h => cases.2 ((clearing _ _).2 h)⟩

/-- III.69.8, arg. 2. The second objection infers unequal baptismal effects from later visible differences. The needed assumption is that equal initial gifts must yield equal later outcomes. -/
theorem a_later_disparity_in_virtue_would_fix_the_initial_disparity_only_if_later_development_were_identical
    {P D : Type}
    (first second : P)
    (initial later : P → D)
    (difference : later first ≠ later second)
    (inference : ∀ x y, initial x = initial y → later x = later y) :
    initial first ≠ initial second := fun he => difference (inference _ _ he)

/-- III.69.8, ad 2. Aquinas gives two routes to the observation. Initial devotion may differ. Even at equal initial grace, later diligence or neglect may differ. The latter case suffices to disprove an unrestricted retrospective inference. -/
theorem unequal_use_after_equal_initial_gifts_blocks_the_inference_back_from_later_virtue_alone
    {P D : Type}
    (first second : P)
    (gift laterUse : P → D)
    (equalStart : gift first = gift second)
    (later : laterUse first ≠ laterUse second) :
    ¬ (∀ p q, gift p = gift q → laterUse p = laterUse q) := Aquinas.Tertia.equality_of_the_principal_effect_does_not_imply_equality_of_every_accompanying_gift P D first second gift laterUse equalStart later

/-- III.69.8, arg. 3. The objection assumes the observed natural differences, even among children, are differences in receptivity to baptismal regeneration. Only that added bridge lets one carry bodily inequality into the theological conclusion. -/
theorem the_analogy_of_form_and_matter_predicts_unequal_gifts_only_if_the_comparison_measures_the_relevant_capacity
    {P D : Type}
    (a b : P)
    (bodily relevant gift : P → D)
    (different : bodily a ≠ bodily b)
    (transfer : ∀ x y, bodily x ≠ bodily y → relevant x ≠ relevant y)
    (ruleOfMeasure : ∀ x y, relevant x ≠ relevant y → gift x ≠ gift y) :
    gift a ≠ gift b := ruleOfMeasure _ _ (transfer _ _ different)

/-- III.69.8, ad 3. Aquinas assigns the variety in human natural capacities to bodily dispositions and identifies one specific form for human minds. His comparison with angels presupposes his doctrine that their species differ. The proof isolates the inference about human recipients. -/
theorem different_bodily_dispositions_are_compatible_with_a_common_specific_form_in_the_infant_recipients
    {P K D : Type}
    (a b : P)
    (form : P → K)
    (bodily : P → D)
    (human : form a = form b)
    (condition : bodily a ≠ bodily b) :
    ¬ (∀ p q, form p = form q → bodily p = bodily q) := fun h => condition (h _ _ human)

/-- III.69.8, arg. 4. The objection adduces a traditional account of Constantine alongside recipients who remained ill. Taken as an instance within the objection, it establishes variation in a bodily outcome. The theorem is conditional on the report. -/
theorem the_report_of_constantines_cure_would_show_that_some_accompanying_outcomes_vary
    {P : Type}
    (emperor other : P)
    (baptized recovered : P → Prop)
    (report : baptized emperor ∧ recovered emperor)
    (comparison : baptized other ∧ ¬ recovered other) :
    (∃ p, baptized p ∧ recovered p) ∧ ¬ (∀ p, baptized p → recovered p) := ⟨⟨emperor,report⟩,fun h => comparison.2 (h _ comparison.1)⟩

/-- III.69.8, ad 4. The reply allows a particular providential miracle while denying the bodily cure is an instituted effect. One baptized person without a cure is enough to rule out unconditional bodily healing. A report of one cure is not evidence against the distinction. -/
theorem a_reported_bodily_cure_need_not_be_a_proper_effect_of_the_sacrament
    {P : Type}
    (cured uncured : P)
    (baptized heals : P → Prop)
    (report : baptized cured ∧ heals cured)
    (comparison : baptized uncured ∧ ¬ heals uncured) :
    heals cured ∧ ¬ (∀ p, baptized p → heals p) := ⟨report.2,fun h => comparison.2 (h _ comparison.1)⟩

/-- III.69.8, s. c.. Ephesians 4 supplies the single baptism. Aquinas’s cause principle takes equal conditions of reception into account. The Church’s faith supplies the common condition in infants. Difference in the devotion of adults qualifies the extension of that result. -/
theorem one_baptism_and_equal_receptive_conditions_explain_equal_proper_effects_for_infants
    {P D : Type}
    (a b : P)
    (condition effect : P → D)
    (child : P → Prop)
    (both : child a ∧ child b)
    (ecclesialFaith : ∀ x y, child x → child y → condition x = condition y)
    (equalCause : ∀ x y, condition x = condition y → effect x = effect y) :
    effect a = effect b := equalCause _ _ (ecclesialFaith _ _ both.1 both.2)

/-- III.69.9, arg. 1. The first objection combines two readings of Galatians 3. If receiving the rite always clothed an adult with Christ and all such clothing were saving conformity, then every recipient would be justified. -/
theorem taking_every_instance_of_pauls_clothing_with_christ_as_saving_conformity_would_make_outward_reception_sufficient
    {P : Type}
    (receives clothed justified : P → Prop)
    (wording : ∀ p, receives p → clothed p)
    (oneSense : ∀ p, clothed p → justified p) :
    ∀ p, receives p → justified p := fun _ h => oneSense _ (wording _ h)

/-- III.69.9, ad 1. The reply reads Galatians 3:27 in two ways, by faith and charity or by the sacramental character. Lombard IV.4 c.3 already distinguished the grammatical scopes. An outward recipient lacking inward communion illustrates their different extensions. -/
theorem the_sacramental_clothing_of_galatians_three_and_conformity_by_grace_have_distinct_extensions
    {P : Type}
    (insincere : P)
    (baptized conforms indwelt outwardClothing : P → Prop)
    (external : baptized insincere)
    (obstacle : ¬ indwelt insincere)
    (signRule : ∀ p, baptized p → outwardClothing p)
    (grace : ∀ p, conforms p → indwelt p) :
    (∀ p, baptized p ∧ conforms p → indwelt p) ∧ (outwardClothing insincere ∧ ¬ conforms insincere) ∧ ¬ (∀ p, baptized p → indwelt p) := Lombard.the_two_readings_of_putting_on_christ_distinguish_conformity_in_grace_and_reception_of_the_sign insincere baptized conforms indwelt outwardClothing external obstacle signRule grace

/-- III.69.9, arg. 2. The objection appeals to divine power to change the will. Its conclusion would follow from the stronger premise that no barrier left removable by that power is in fact present. The reply disputes that transition. -/
theorem the_power_to_change_an_opposed_will_would_remove_every_obstacle_if_always_exercised_at_reception
    {P : Type}
    (candidate : P)
    (removable persists : P → Prop)
    (power : removable candidate)
    (everyCase : ∀ p, removable p → ¬ persists p) :
    ¬ persists candidate := everyCase _ power

/-- III.69.9, ad 2. Aquinas says someone whose will God has changed no longer approaches insincerely. He distinguishes that change from the ordained effect of baptism on the sincere recipient. An instance where a removable opposition persists defeats the modal inference. -/
theorem the_power_to_change_the_will_and_its_actual_change_in_a_particular_recipient_are_different_claims
    {P : Type}
    (candidate : P)
    (removable altered opposed : P → Prop)
    (caseGiven : removable candidate ∧ opposed candidate)
    (changedWill : ∀ p, altered p → ¬ opposed p) :
    removable candidate ∧ ¬ (∀ p, removable p → altered p) := ⟨caseGiven.1,fun h => changedWill _ (h _ caseGiven.1) caseGiven.2⟩

/-- III.69.9, arg. 3. The objector compares feigning with another graver fault which is said not to hinder. If every fault graver than an obstacle must itself obstruct, the conclusion follows. The reply considers present attachment to mortal sin. -/
theorem a_comparison_of_the_gravity_of_faults_cannot_classify_an_obstacle_without_a_principle_linking_gravity_and_obstruction
    {F : Type}
    (feigning graver : F)
    (moreSerious : F → F → Prop)
    (obstructs : F → Prop)
    (rank : moreSerious graver feigning)
    (exampleGiven : ¬ obstructs graver)
    (monotone : ∀ g f, moreSerious g f → obstructs f → obstructs g) :
    ¬ obstructs feigning := fun h => exampleGiven (monotone _ _ rank h)

/-- III.69.9, ad 3. Aquinas interprets insincerity as professing to will what one does not will. In the relevant mortal case, actual attachment contradicts the renunciation expressed in coming for baptism. Venial fault alone does not give the required opposition. -/
theorem an_actual_resolution_to_keep_a_mortal_fault_contradicts_the_professed_intention_to_leave_it
    {P : Type}
    (person : P)
    (professes adheres willsToLeave insincere : P → Prop)
    (rite : professes person)
    (mortalAttachment : adheres person)
    (contrary : ∀ p, adheres p → ¬ willsToLeave p)
    (discrepancy : ∀ p, professes p → ¬ willsToLeave p → insincere p) :
    insincere person ∧ ¬ willsToLeave person := ⟨discrepancy _ rite (contrary _ mortalAttachment),contrary _ mortalAttachment⟩

/-- III.69.9, s. c.. Wisdom 1:5 and the claim that the baptismal effect comes from the Holy Spirit are read in the light of Damascene’s refusal to ascribe coerced virtue to God. A determining will against the effect is incompatible with the acceptance required in an adult. -/
theorem opposition_to_the_effect_blocks_justification_on_the_reading_of_wisdom_one
    {P : Type}
    (person : P)
    (opposed embraces justified : P → Prop)
    (will : opposed person)
    (contradiction : ∀ p, opposed p → ¬ embraces p)
    (free : ∀ p, justified p → embraces p) :
    ¬ justified person := Aquinas.Tertia.a_will_opposed_to_the_effect_blocks_justification_in_the_recipient P person opposed embraces justified will contradiction free

end Aquinas.OpeningTheKingdomAndReceivingBaptismWithoutInsincerity
