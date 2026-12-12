import Scholasticism.Aquinas.MoralForceOfLaw

namespace Aquinas.MoralChangeOfLaw

/-- I-II.97.1. A law once fitted to a community can lose that fitness when the relevant condition of the community changes. -/
theorem altered_circumstances_can_remove_a_laws_fitness
    {T : Type}
    (fit suitableConditions : T → Prop)
    (earlier later : T)
    (former : fit earlier)
    (change : ¬ suitableConditions later)
    (proportion : ∀ t, fit t → suitableConditions t) :
    fit earlier ∧ ¬ fit later := ⟨former, fun h => change (proportion later h)⟩

/-- I-II.97.2. A positive projected benefit can still be smaller
than the common cost of disturbing established custom. -/
theorem some_gain_can_fail_to_offset_loss :
    ∃ gain loss : Nat, 0 < gain ∧ ¬ loss ≤ gain := ⟨1, 2, by decide⟩

/-- I-II.97.3. Repeated conduct can express the judgment of a community with legislative authority and thereby acquire normative force. -/
theorem custom_can_show_the_communitys_deliberate_judgment
    {C : Type}
    (repeated authorized expressesJudgment customaryForce : C → Prop)
    (practice : C)
    (acts : repeated practice)
    (community : authorized practice)
    (sign : ∀ x, repeated x → expressesJudgment x)
    (authority : ∀ x, authorized x → expressesJudgment x → customaryForce x) :
    customaryForce practice := authority practice community (sign practice acts)

/-- I-II.97.4. The custodian may adapt the general rule when a particular case falls outside its beneficial operation. -/
theorem dispensation_requires_stewardship_and_a_fit_case
    {A : Type}
    (entrusted benefitsCommunity exceptional justifiedDispensation : A → Prop)
    (caseAtHand : A)
    (authority : entrusted caseAtHand)
    (purpose : benefitsCommunity caseAtHand)
    (difference : exceptional caseAtHand)
    (stewardship : ∀ x, entrusted x → benefitsCommunity x → exceptional x → justifiedDispensation x) :
    justifiedDispensation caseAtHand := stewardship caseAtHand authority purpose difference

end Aquinas.MoralChangeOfLaw
