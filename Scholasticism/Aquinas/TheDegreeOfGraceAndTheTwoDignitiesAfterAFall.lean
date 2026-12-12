import Scholasticism.Aquinas.TheRecoveredVirtuesAndTheDispositionOfTheirRecipient

namespace Aquinas.TheDegreeOfGraceAndTheTwoDignitiesAfterAFall

/-- III.89.2, arg. 1. Augustine says a fall can be turned to good for those called according to purpose. The objection would infer no decrease by identifying that good with at least the former degree. -/
theorem the_gloss_on_romans_excludes_a_lesser_degree_only_if_every_benefit_of_return_entails_that_degree
    {P : Type}
    (penitent : P)
    (called falls benefits keepsDegree : P → Prop)
    (caseFacts : called penitent ∧ falls penitent)
    (pauline : ∀ p, called p → falls p → benefits p)
    (proposed : ∀ p, benefits p → keepsDegree p) :
    keepsDegree penitent := proposed _ (pauline _ caseFacts.1 caseFacts.2)

/-- III.89.2, ad 1. Augustine restricts the promise in Romans 8 to its addressees. His example of Peter illustrates a better-founded hope of perseverance through humility. This good is distinguishable from a gain in habitual intensity. -/
theorem learning_humility_after_the_fall_can_improve_stability_without_requiring_a_higher_degree_of_habitual_grace
    {P : Type}
    (peter : P)
    (learnsHumility moreSteadfast benefits greaterDegree : P → Prop)
    (experience : learnsHumility peter)
    (caution : ∀ p, learnsHumility p → moreSteadfast p)
    (good : ∀ p, moreSteadfast p → benefits p)
    (lesserPossible : ¬ greaterDegree peter) :
    benefits peter ∧ ¬ (∀ p, benefits p → greaterDegree p) := by
  have h := good _ (caution _ experience)
  exact ⟨h,fun all => lesserPossible (all _ h)⟩

/-- III.89.2, arg. 2. The objection treats the Ambrose-attributed claim about the repair of every defect as actual in each recipient. Only with this quantifier does it follow that none falls short of the former degree. -/
theorem unqualified_actual_perfection_for_each_recipient_would_rule_out_recovery_in_a_lower_degree
    {P : Type}
    (restored complete atLeastFormer : P → Prop)
    (claim : ∀ p, restored p → complete p)
    (strength : ∀ p, complete p → atLeastFormer p) :
    ∀ p, restored p → atLeastFormer p := fun p h => strength _ (claim p h)

/-- III.89.2, ad 2. The reply locates variability on the side of the recipient, as in adult baptism. Two recipients can receive one efficacious remedy while only one is fully disposed. -/
theorem a_remedy_capable_of_full_restoration_can_meet_different_dispositions_in_adult_recipients
    {P R : Type}
    (fervent remiss : P)
    (rite : R)
    (receives : P → R → Prop)
    (disposed full : P → Prop)
    (both : receives fervent rite ∧ receives remiss rite)
    (readiness : disposed fervent ∧ ¬ disposed remiss)
    (ruleOfReception : ∀ p, receives p rite → (full p ↔ disposed p)) :
    full fervent ∧ ¬ full remiss := ⟨(ruleOfReception _ both.1).2 readiness.1,fun h => readiness.2 ((ruleOfReception _ both.2).1 h)⟩

/-- III.89.2, arg. 3. The objection transfers a comparison of brightness from morning and evening to recovered and earlier grace. This transfer depends on preserving magnitude in the figurative correspondence. -/
theorem a_larger_morning_light_would_imply_greater_grace_only_if_the_analogy_preserved_magnitude
    {L G : Type}
    (morning evening : L)
    (image : L → G)
    (brighter : L → L → Prop)
    (greater : G → G → Prop)
    (light : brighter morning evening)
    (transfer : ∀ x y, brighter x y → greater (image x) (image y)) :
    greater (image morning) (image evening) := transfer _ _ light

/-- III.89.2, ad 3. Evening is followed by night and morning by daylight. The gloss thus supplies an order of succession. More gratuitous pardon for a graver sin is a distinct comparison from a higher degree of habitual grace. -/
theorem a_correspondence_of_evening_and_morning_can_preserve_successors_without_preserving_the_magnitude_of_the_two_states
    {S : Type}
    (before afterFall night day : S)
    (followedBy : S → S → Prop)
    (greater : S → S → Prop)
    (orders : followedBy before night ∧ followedBy afterFall day)
    (equalOrLess : ¬ greater afterFall before) :
    (followedBy before night ∧ followedBy afterFall day) ∧ ¬ (followedBy before night → followedBy afterFall day → greater afterFall before) := ⟨orders,fun h => equalOrLess (h orders.1 orders.2)⟩

/-- III.89.2, s. c.. The Latin counterargument moves from sometimes to always. One lesser recovery refutes universal equality, while one greater recovery would refute its own universal conclusion. -/
theorem one_recovery_from_proficient_to_beginning_charity_can_establish_a_counterexample_without_proving_that_every_recovery_is_lesser
    {P : Type}
    (lower higher : P)
    (former restored : P → Nat)
    (less : restored lower < former lower)
    (more : former higher < restored higher) :
    ¬ (∀ p, restored p = former p) ∧ ¬ (∀ p, restored p < former p) := ⟨fun h => Nat.ne_of_lt less (h _),fun h => Nat.lt_asymm more (h higher)⟩

/-- III.89.2, ad 4. The closing reply turns Gregory’s account of Benedict’s already remarkable beginning against the cross-person generalization. A person’s own progression and a comparison between different people have different domains. -/
theorem a_comparison_of_beginning_and_progress_within_one_life_does_not_rank_every_beginner_below_every_proficient_person
    {P : Type}
    (benedict other : P)
    (begins progresses : P → Nat)
    (personalGrowth : ∀ p, begins p < progresses p)
    (highBeginning : progresses other < begins benedict) :
    begins benedict < progresses benedict ∧ ¬ (∀ a c, begins a < progresses c) := ⟨personalGrowth _,fun h => Nat.lt_asymm highBeginning (h _ _)⟩

/-- III.89.2, co.. Aquinas holds that the free movement in justification disposes the recipient at that same instant. Depending on its intensity it can be proportionate to greater, equal or lesser grace than was previously possessed. -/
theorem the_measure_of_the_final_disposition_allows_higher_equal_and_lesser_restorations_without_a_single_law_of_equality
    {P : Type}
    (high same low : P)
    (former disposition restored : P → Nat)
    (proportion : ∀ p, restored p = disposition p)
    (scale : former high < disposition high ∧ disposition same = former same ∧ disposition low < former low) :
    former high < restored high ∧ restored same = former same ∧ restored low < former low := by
  rw [proportion high,proportion same,proportion low]
  exact scale

/-- III.89.3, arg. 1. The Amos gloss allows standing again while denying the recovery of uninterrupted innocence. The objection reaches a permanent loss only under that historical description. -/
theorem the_recovered_sheep_does_not_recover_the_description_of_never_having_strayed
    {P : Type}
    (sheep : P)
    (strayed carried neverStrayed : P → Prop)
    (history : strayed sheep ∧ carried sheep)
    (innocent : ∀ p, neverStrayed p → ¬ strayed p) :
    carried sheep ∧ ¬ neverStrayed sheep := ⟨history.2,fun h => innocent _ h history.1⟩

/-- III.89.3, ad 1. The reply assigns the gloss concerning virginity to secondary dignity. The restored son of Luke 15 has the principal dignity of a child while his past wandering remains true. -/
theorem loss_of_the_history_of_innocence_can_coexist_with_restoration_to_filial_dignity
    {P : Type}
    (son : P)
    (reconciled child fell neverFell : P → Prop)
    (returnToFather : reconciled son)
    (adoption : ∀ p, reconciled p → child p)
    (wandering : fell son)
    (historical : ∀ p, neverFell p → ¬ fell p) :
    child son ∧ ¬ neverFell son := Aquinas.Tertia.recovered_filial_dignity_is_compatible_with_the_permanent_loss_of_never_having_fallen P son reconciled child fell neverFell returnToFather adoption wandering historical

/-- III.89.3, arg. 2. The objection joins Jerome’s judgment of difficulty to a canonical exclusion attributed to Nicaea by Innocent. The explicit prohibition, within its jurisdiction, supplies a stronger premise than difficulty. -/
theorem an_exclusion_extending_even_to_the_least_office_would_prevent_return_to_a_former_higher_office_within_its_jurisdiction
    {P : Type}
    (cleric : P)
    (subject permitted formerOffice : P → Prop)
    (covered : subject cleric)
    (prohibition : ∀ p, subject p → ¬ permitted p)
    (office : ∀ p, formerOffice p → permitted p) :
    ¬ formerOffice cleric := fun h => prohibition _ covered (office _ h)

/-- III.89.3, ad 2. Augustine on ecclesiastical discipline distinguishes pardon from reappointment. David retained honor and Peter remained an apostle. Those examples disprove intrinsic impossibility without determining every disciplinary case. -/
theorem davids_and_peters_retention_of_office_disprove_a_universal_incompatibility_between_repentance_and_holding_office
    {P : Type}
    (david peter restricted : P)
    (repented holdsOffice mayReturn : P → Prop)
    (examples : repented david ∧ holdsOffice david ∧ repented peter ∧ holdsOffice peter)
    (discipline : repented restricted ∧ ¬ mayReturn restricted) :
    ¬ (∀ p, repented p → ¬ holdsOffice p) ∧ ¬ (∀ p, repented p → mayReturn p) := ⟨fun h => h peter examples.2.2.1 examples.2.2.2,fun h => discipline.2 (h _ discipline.1)⟩

/-- III.89.3, arg. 3. The objection combines Ezekiel’s restriction on the Levites with a rule attributed to Lleida. In the canonical example restoration to an office and eligibility for promotion have different conditions. -/
theorem the_statute_returning_a_cleric_to_his_own_office_can_still_exclude_subsequent_promotion
    {P : Type}
    (cleric : P)
    (mayResume mayAdvance subject : P → Prop)
    (caseFacts : subject cleric)
    (canon : ∀ p, subject p → mayResume p ∧ ¬ mayAdvance p) :
    mayResume cleric ∧ ¬ (∀ p, mayResume p → mayAdvance p) := by
  have h := canon _ caseFacts
  exact ⟨h.1,fun all => h.2 (all _ h.1)⟩

/-- III.89.3, ad 3. Peter receives the commission of John 21 after denying Christ and repenting. Aquinas assigns the historical canonical restriction in question to persons doing public penance. -/
theorem peters_commission_after_his_denial_excludes_the_unrestricted_reading_of_the_rule_against_advancement
    {P : Type}
    (peter : P)
    (fell repented entrusted : P → Prop)
    (denial : fell peter)
    (tears : repented peter)
    (commission : entrusted peter) :
    ¬ (∀ p, fell p → repented p → ¬ entrusted p) := fun universal => universal peter denial tears commission

/-- III.89.3, s. c.. The counterauthority employs Gregory to Secundinus and the Council of Agde. The possibility of restoring a corrected cleric suffices against an unqualified prohibition. -/
theorem worthy_satisfaction_and_correction_in_the_cited_canons_supply_a_possible_case_of_return_to_office
    {P : Type}
    (corrected : P)
    (satisfies mayResume : P → Prop)
    (amends : satisfies corrected)
    (permission : ∀ p, satisfies p → mayResume p) :
    (∃ p, satisfies p ∧ mayResume p) ∧ ¬ (∀ p, satisfies p → ¬ mayResume p) := ⟨⟨corrected,amends,permission _ amends⟩,fun h => h _ amends (permission _ amends)⟩

/-- III.89.3, co.. Aquinas distinguishes grace, the historical predicate of innocence and the discipline governing clerical office. Among four barriers to office he includes an irregularity and public scandal that can remain after repentance. -/
theorem restored_sonship_can_coexist_with_a_remaining_canonical_impediment_after_the_fault_has_been_pardoned
    {P : Type}
    (person : P)
    (reconciled son historicallyFell innocent irregular eligible : P → Prop)
    (repaired : reconciled person)
    (adoption : ∀ p, reconciled p → son p)
    (past : historicallyFell person)
    (history : ∀ p, innocent p → ¬ historicallyFell p)
    (impediment : irregular person)
    (discipline : ∀ p, eligible p → ¬ irregular p) :
    (son person ∧ ¬ innocent person) ∧ ¬ eligible person := ⟨Aquinas.Tertia.recovered_filial_dignity_is_compatible_with_the_permanent_loss_of_never_having_fallen P person reconciled son historicallyFell innocent repaired adoption past history,fun h => discipline _ h impediment⟩

end Aquinas.TheDegreeOfGraceAndTheTwoDignitiesAfterAFall
