import Scholasticism.Aquinas.HeavenlyGoodsMercyAndTheComparisonOfPersons

namespace Aquinas.Prima

/-- ST I. 19.5, ad 2 How a subordinate explanation can be true. -/
theorem an_eclipse_can_have_two_distinct_true_causes_without_giving_the_divine_will_a_prior_cause
    (Kind : Type)
    (will proximate conjecture eclipse : Kind)
    (causes prior : Kind → Kind → Prop)
    (first : ∀ x, ¬ prior x will)
    (causalOrder : ∀ x y, causes x y → prior x y)
    (divine : causes will eclipse)
    (natural : causes proximate eclipse)
    (error : ¬ causes conjecture eclipse)
    (distinct : proximate ≠ will)
    : (∃ x y, x ≠ y ∧ causes x eclipse ∧ causes y eclipse) ∧ ¬ (∀ x, causes x eclipse → x = will ∨ causes x will) := by
  have h := Lombard.a_true_proximate_cause_of_an_event_does_not_exclude_its_higher_cause_while_a_false_conjecture_explains_neither will proximate conjecture eclipse causes prior first causalOrder divine natural error distinct
  exact ⟨⟨proximate,will,h.1.2.2,h.1.2.1,h.1.1⟩,fun r => (r proximate h.1.2.1).elim h.1.2.2 h.2.2⟩

/-- ST I. 19.11, s. c. The two signs and their one referent. -/
theorem multiple_signs_can_truthfully_bear_the_name_of_one_will_without_identifying_any_sign_with_that_will
    (Kind : Type)
    (precept counsel will : Kind)
    (eternal calledWill : Kind → Prop)
    (signifies : Kind → Kind → Prop)
    (command : signifies precept will)
    (advice : signifies counsel will)
    (signOne : ¬ eternal precept)
    (signTwo : ¬ eternal counsel)
    (abiding : eternal will)
    (different : precept ≠ counsel)
    (naming : ∀ x, signifies x will → calledWill x)
    : (calledWill precept ∧ calledWill counsel ∧ precept ≠ will ∧ counsel ≠ will) ∧ (∃ x y, x ≠ y ∧ signifies x will ∧ signifies y will) := by
  have h := Lombard.two_distinct_temporal_signs_can_bear_the_plural_name_of_wills_while_both_signify_one_good_pleasure precept counsel will eternal signifies command advice signOne signTwo abiding different
  exact ⟨⟨naming _ command,naming _ advice,h.1⟩,h.2.1⟩

end Aquinas.Prima
