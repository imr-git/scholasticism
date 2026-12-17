import Scholasticism.Aquinas.NathanThePardonAndTheDebtOfSatisfaction

namespace Aquinas.JobAndTheManBornBlind

/-- I-II.87.7, arg. 1. John 9:2–3 asks whose sin caused this blindness. The denials are about that proposed causal link. They do not assert the absence of every fault over either person’s life. -/
theorem the_man_born_blind_refutes_the_disciples_disjunction_of_a_personal_offense_and_a_parental_offense_as_the_cause_of_every_such_condition
    {P : Type}
    (child parent : P)
    (blind : P → Prop)
    (faultExplains : P → P → Prop)
    (caseOfJohn : blind child)
    (reply : ¬ faultExplains child child ∧ ¬ faultExplains parent child) :
    blind child ∧ ¬ (faultExplains child child ∨ faultExplains parent child) ∧ ¬ (∀ p, blind p → faultExplains p p) := ⟨caseOfJohn,fun d => d.elim reply.1 reply.2,fun all => reply.1 (all _ caseOfJohn)⟩

/-- I-II.87.7, ad 1. Aquinas refers to q.85 for the persistence of bodily conditions after baptism and for their variation by constitution. The inference leaves the cause of any particular condition distinct from a personal act. -/
theorem equal_loss_of_the_original_preserving_gift_can_leave_unequal_bodily_conditions_even_among_subjects_whose_fault_has_been_remitted
    {P I N E : Type}
    (child other : P)
    (removal : P → I)
    (constitution : P → N)
    (resulting : N → E)
    (effect : P → E)
    (pardoned : P → Prop)
    (common : removal child = removal other)
    (nature : ∀ p, effect p = resulting (constitution p))
    (bodies : resulting (constitution child) ≠ resulting (constitution other))
    (remission : pardoned child ∧ pardoned other) :
    (pardoned child ∧ pardoned other ∧ effect child ≠ effect other) ∧ ¬ (∀ p q, removal p = removal q → effect p = effect q) := by
  have h := Aquinas.LossOfProtectionAndTheTwoTimesOfRestoration.the_same_removal_can_leave_different_effects_when_what_was_previously_protected_has_different_properties child other removal constitution resulting effect common nature bodies
  exact ⟨⟨remission.1,remission.2,h.1.2⟩,h.2⟩

/-- I-II.87.7, arg. 2. Job 21:7 and Psalm 72 describe prosperity among the unjust. Habakkuk asks why an oppressor may prevail against someone more just. -/
theorem job_and_the_psalmists_prosperous_wrongdoer_prevent_temporal_success_from_serving_as_a_test_for_justice
    {P : Type}
    (wrongdoer sufferer : P)
    (thrives just afflicted : P → Prop)
    (prosperity : thrives wrongdoer ∧ ¬ just wrongdoer)
    (hardship : just sufferer ∧ afflicted sufferer) :
    ¬ (∀ p, thrives p → just p) ∧ ¬ (∀ p, afflicted p → ¬ just p) := ⟨fun all => prosperity.2 (all _ prosperity.1),fun all => all _ hardship.2 hardship.1⟩

/-- I-II.87.7, ad 2. Psalm 72 supplies pride as an effect in those previously described as prosperous. Dionysius explains the contrasting case of the steadfast in conditions of hardship. -/
theorem the_psalmists_external_prosperity_can_coexist_with_growing_pride_while_temporal_hardship_can_coexist_with_fortitude
    {P : Type}
    (wealthy steadfast : P)
    (rich proud tested resolute : P → Prop)
    (exampleWealth : rich wealthy ∧ proud wealthy)
    (exampleTrial : tested steadfast ∧ resolute steadfast) :
    ¬ (∀ p, rich p → ¬ proud p) ∧ ¬ (∀ p, tested p → ¬ resolute p) := ⟨fun all => all _ exampleWealth.1 exampleWealth.2,fun all => all _ exampleTrial.1 exampleTrial.2⟩

/-- I-II.87.7, arg. 3. 1 Peter 2:21–22 joins suffering for others and the absence of deceit. The verses concern the same person. -/
theorem peters_pair_of_claims_about_christs_suffering_and_sinlessness_excludes_an_inference_from_suffering_to_the_sufferers_own_fault
    {P : Type}
    (Christ : P)
    (suffers guilty : P → Prop)
    (passion : suffers Christ)
    (innocence : ¬ guilty Christ) :
    (suffers Christ ∧ ¬ guilty Christ) ∧ ¬ (∀ p, suffers p → guilty p) := ⟨⟨passion,innocence⟩,fun all => innocence (all _ passion)⟩

/-- I-II.87.7, ad 3. Aquinas reads 1 Peter and the Passion under the category of satisfaction. Its persons need to be distinguished. -/
theorem bearing_satisfaction_for_the_offense_of_another_identifies_the_beneficiary_without_assigning_the_offense_to_the_bearer
    {P : Type}
    (Christ debtor : P)
    (guilty : P → Prop)
    (bearsFor : P → P → Prop)
    (offense : guilty debtor)
    (innocence : ¬ guilty Christ)
    (passion : bearsFor Christ debtor) :
    (bearsFor Christ debtor ∧ Christ ≠ debtor) ∧ ¬ (∀ p q, bearsFor p q → guilty p) := ⟨⟨passion,fun eq => innocence (eq.symm ▸ offense)⟩,fun all => innocence (all _ _ passion)⟩

/-- I-II.87.7, s. c.. The speaker in Job 4 is Eliphaz. Aquinas in the commentary on Job explicitly attributes to him the further view that temporal adversity proves personal wrongdoing. The restricted maxim about just punishment can remain intact. -/
theorem eliphazs_claim_about_the_innocent_does_not_survive_a_widening_from_strict_penalty_to_every_temporal_affliction
    {P : Type}
    (Job : P)
    (strictlyPunished guilty afflicted : P → Prop)
    (norm : ∀ p, strictlyPunished p → guilty p)
    (trial : afflicted Job)
    (innocence : ¬ guilty Job) :
    (afflicted Job ∧ ¬ strictlyPunished Job) ∧ ¬ (∀ p, afflicted p → guilty p) := ⟨⟨trial,fun h => innocence (norm _ h)⟩,fun all => innocence (all _ trial)⟩

/-- I-II.87.7, co.. The medicinal case presupposes loss of a lesser good and the end of growth. Aquinas distinguishes strict retribution, assumed satisfaction and hardship for a greater good. -/
theorem a_burden_that_serves_a_greater_good_can_be_medicinal_without_proving_present_personal_guilt_in_the_recipient
    {E : Type}
    (trial : E)
    (burdensome forGrowth personalRetribution medicinal : E → Prop)
    (rank : burdensome trial ∧ forGrowth trial)
    (innocent : ¬ personalRetribution trial)
    (healing : ∀ e, burdensome e → forGrowth e → medicinal e) :
    (medicinal trial ∧ ¬ personalRetribution trial) ∧ ¬ (∀ e, burdensome e → personalRetribution e) := by
  have h := Aquinas.MoralPenalDebt.a_medicinal_trial_does_not_infer_a_personal_fault burdensome forGrowth personalRetribution medicinal trial rank innocent healing
  exact ⟨h,fun all => innocent (all _ rank.1)⟩

end Aquinas.JobAndTheManBornBlind
