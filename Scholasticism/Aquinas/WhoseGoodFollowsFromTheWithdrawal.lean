import Scholasticism.Aquinas.GraceMeritAndTheOrderOfEffects
import Scholasticism.Aquinas.TheClosedWindowAndTheWithdrawalOfLight

namespace Aquinas.WhoseGoodFollowsFromTheWithdrawal

/-- I-II.79.4, arg. 1. The objection takes the Enchiridion’s account of the power to elicit good and applies it to a privation under judgment. Its desired conclusion identifies the beneficiary with the person afflicted. -/
theorem deriving_some_good_from_every_permitted_evil_does_not_locate_that_good_in_the_sufferer_without_a_further_identification
    {P : Type}
    (patient : P)
    (blinded : P → Prop)
    (profits : P → P → Prop)
    (privation : blinded patient)
    (good : ∀ p, blinded p → ∃ q, profits p q)
    (identityClaim : ∀ p q, profits p q → p = q) :
    profits patient patient := by
  obtain ⟨q,h⟩ := good _ privation
  have same := identityClaim _ _ h
  exact same.symm ▸ h

/-- I-II.79.4, ad 1. Aquinas varies the beneficiary or the good of the whole order. The account of providence does not in general say that the offender receives every good flowing from the event. -/
theorem a_good_realized_for_a_martyr_can_satisfy_an_existential_claim_about_good_without_realizing_the_good_for_the_person_whose_fault_is_permitted
    {P E : Type}
    (tyrant martyr : P)
    (harm : E)
    (hasFault : P → E → Prop)
    (getsGood : P → E → Prop)
    (wrong : hasFault tyrant harm)
    (outcome : getsGood martyr harm ∧ ¬ getsGood tyrant harm) :
    (∃ p, getsGood p harm) ∧ tyrant ≠ martyr ∧ ¬ (∀ p e, hasFault p e → (∃ q, getsGood q e) → getsGood p e) := ⟨⟨martyr,outcome.1⟩,fun e => outcome.2 (e ▸ outcome.1),fun all => outcome.2 (all _ _ wrong ⟨martyr,outcome.1⟩)⟩

/-- I-II.79.4, arg. 2. The objection joins Wisdom 1:13 to a comparison with the physician and a premise about delight if the particular patient’s welfare were not intended. -/
theorem the_physicians_bitter_medicine_implies_healing_for_every_patient_only_if_lack_of_that_aim_implies_delight_in_the_persons_loss
    {P : Type}
    (patient : P)
    (blinded healingFor delightsInLoss : P → Prop)
    (episode : blinded patient)
    (wisdom : ∀ p, ¬ delightsInLoss p)
    (analogy : ∀ p, blinded p → ¬ healingFor p → delightsInLoss p) :
    healingFor patient := by
  by_contra n
  exact wisdom _ (analogy _ episode n)

/-- I-II.79.4, ad 2. The response distinguishes the respect under which an event is approved. The loss suffered and the just order of the judgment are different objects of evaluation. -/
theorem approval_of_justice_in_a_judgment_can_coexist_with_the_absence_of_delight_in_the_loss_considered_in_itself
    {R : Type}
    (justice loss : R)
    (delightsIn : R → Prop)
    (approval : delightsIn justice)
    (wisdom : ¬ delightsIn loss) :
    justice ≠ loss ∧ (∃ x, delightsIn x) ∧ ¬ (∀ x, delightsIn x) := ⟨fun e => wisdom (e ▸ approval),⟨justice,approval⟩,fun all => wisdom (all _)⟩

/-- I-II.79.4, arg. 3. Acts 2:37 supplies compunction in some hearers. Augustine offers an interpretation of the preceding blindness in Matthew 13 and John 12. The objection adds a universal consequence from Acts 10:34. -/
theorem the_conversion_of_some_of_peters_hearers_reaches_every_blinded_person_only_if_impartiality_requires_an_identical_gratuitous_outcome
    {P : Type}
    (hearer : P)
    (blinded compunct converted : P → Prop)
    (impartial : Prop)
    (acts : blinded hearer ∧ compunct hearer)
    (conversion : ∀ p, compunct p → converted p)
    (peter : impartial)
    (uniformity : impartial → (∃ p, blinded p ∧ converted p) → ∀ q, blinded q → converted q) :
    ∀ q, blinded q → converted q := uniformity peter ⟨hearer,acts.1,conversion _ acts.2⟩

/-- I-II.79.4, ad 3. Aquinas refers to the Prima on the vineyard laborers to distinguish a gratuitous benefit from an injustice to another. This example explains the logic of his answer about mercy and partiality. -/
theorem different_gratuitous_benefits_can_coexist_with_each_persons_receiving_the_agreed_due
    {K : Type}
    (early late : K)
    (paid due : K → Nat)
    (coin : paid early = paid late)
    (fairEarly : due early ≤ paid early)
    (fairLate : due late ≤ paid late)
    (labor : due late < due early) :
    (due early ≤ paid early ∧ due late ≤ paid late) ∧ ¬ (paid early - due early = paid late - due late) := by
  have r := Aquinas.Prima.granting_unequal_surpluses_can_leave_each_workers_agreed_due_intact K early late paid due coin fairEarly fairLate labor
  exact ⟨⟨r.1,r.2.1⟩,Nat.ne_of_lt r.2.2⟩

/-- I-II.79.4, s. c.. The counterargument reads Romans 3:8 as excluding every evil for the sake of any good, then applies it to blindness. The final reply distinguishes the evil of fault from penalty. -/
theorem the_pauline_prohibition_of_doing_evil_for_good_reaches_judicial_deprivation_only_if_its_evil_has_the_same_sense_as_deliberate_wrong
    {E : Type}
    (withdrawal : E)
    (evil inflictedForGood : E → Prop)
    (loss : evil withdrawal)
    (universalReading : ∀ e, evil e → ¬ inflictedForGood e) :
    ¬ inflictedForGood withdrawal := universalReading _ loss

/-- I-II.79.4, ad 4. The fourth reply answers the argument on the other side by giving different normative rules for the two kinds of evil. -/
theorem the_prohibition_on_committing_a_fault_for_good_can_hold_alongside_a_penalty_ordered_to_a_good_end
    {E : Type}
    (judged : E)
    (fault penalty inflictedForGood : E → Prop)
    (romans : ∀ e, fault e → ¬ inflictedForGood e)
    (judgment : penalty judged ∧ inflictedForGood judged) :
    (penalty judged ∧ ¬ fault judged) ∧ ¬ (∀ e, penalty e → ¬ inflictedForGood e) := ⟨⟨judgment.1,fun f => romans _ f judgment.2⟩,fun all => all _ judgment.1 judgment.2⟩

/-- I-II.79.4, co.. Augustine describes some hearers humbled after their fault and others remaining unmoved. The Summa adds its restriction under Romans 8:28 and distinguishes the fault’s proper issue from the further act of mercy. -/
theorem temporary_blindness_can_be_ordered_to_healing_by_mercy_without_every_person_affected_by_it_sharing_the_same_outcome
    {P : Type}
    (healed persistent : P)
    (blinded orderedToHealing medicinal converted : P → Prop)
    (blind : blinded healed ∧ blinded persistent)
    (mercy : orderedToHealing healed)
    (remedy : ∀ p, orderedToHealing p → medicinal p)
    (healing : ∀ p, medicinal p → converted p)
    (contrast : ¬ converted persistent) :
    (∃ p, blinded p ∧ medicinal p) ∧ (converted healed ∧ ¬ converted persistent) ∧ ¬ (∀ p, blinded p → converted p) := by
  have ex := Aquinas.MoralDivineCausality.a_temporal_privation_can_serve_a_medicinal_end blinded orderedToHealing medicinal healed blind.1 mercy remedy
  exact ⟨ex,⟨healing _ (remedy _ mercy),contrast⟩,fun all => contrast (all _ blind.2)⟩

end Aquinas.WhoseGoodFollowsFromTheWithdrawal
