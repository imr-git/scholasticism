import Scholasticism.Aquinas.MeasureFormAndOrderAtFourLevelsOfGood

namespace Aquinas.LossOfProtectionAndTheTwoTimesOfRestoration

/-- I-II.85.5, arg. 1. The objection applies an equal-cause equal-effect maxim to differences in bodily weakness. The equality premise concerns original disorder alone. -/
theorem unequal_bodily_effects_despite_an_equal_inherited_condition_refute_a_determination_by_that_condition_alone
    {P C E : Type}
    (first second : P)
    (inherited : P → C)
    (condition : P → E)
    (common : inherited first = inherited second)
    (diverse : condition first ≠ condition second) :
    ¬ (∀ p q, inherited p = inherited q → condition p = condition q) := fun law => diverse (law _ _ common)

/-- I-II.85.5, ad 1. Removing a restraint exposes the nature of what was restrained. The proof uses two different resulting conditions without adopting the details of medieval mechanics. -/
theorem the_same_removal_can_leave_different_effects_when_what_was_previously_protected_has_different_properties
    {P I N E : Type}
    (first second : P)
    (removal : P → I)
    (constitution : P → N)
    (resulting : N → E)
    (effect : P → E)
    (equalRemoval : removal first = removal second)
    (natural : ∀ p, effect p = resulting (constitution p))
    (difference : resulting (constitution first) ≠ resulting (constitution second)) :
    (removal first = removal second ∧ effect first ≠ effect second) ∧ ¬ (∀ p q, removal p = removal q → effect p = effect q) := by
  have n := fun (h : effect first = effect second) => difference ((natural _).symm.trans (h.trans (natural _)))
  exact ⟨⟨equalRemoval,n⟩,fun all => n (all _ _ equalRemoval)⟩

/-- I-II.85.5, arg. 2. The objector appeals to baptism or penance. Its inference requires simultaneous removal of the original cause and all bodily effects. -/
theorem the_persistence_of_mortality_after_remission_refutes_the_assumption_that_every_effect_must_cease_when_guilt_ceases
    {S : Type}
    (baptized : S)
    (guilty mortal : S → Prop)
    (remission : ¬ guilty baptized)
    (flesh : mortal baptized) :
    ¬ (∀ s, ¬ guilty s → ¬ mortal s) := fun all => all _ remission flesh

/-- I-II.85.5, ad 2. Romans 8:11 speaks of the future quickening of mortal bodies through the indwelling Spirit. The interval of passibility has a distinct Christological explanation in the reply. -/
theorem the_same_divine_restorer_can_remit_present_guilt_and_later_give_life_to_the_body_without_requiring_simultaneous_recovery
    {S : Type}
    (present future : S)
    (spirit remitted passible quickened : S → Prop)
    (presentGift : spirit present ∧ remitted present)
    (conformity : passible present)
    (promise : spirit present → quickened future)
    (glory : ∀ s, quickened s → ¬ passible s) :
    (remitted present ∧ passible present) ∧ (quickened future ∧ ¬ passible future) ∧ present ≠ future := by
  have a := promise presentGift.1
  have n := glory _ a
  exact ⟨⟨presentGift.2,conformity⟩,⟨a,n⟩,fun eq => n (eq ▸ conformity)⟩

/-- I-II.85.5, arg. 3. The objector reasons from actual to original fault by comparing their share of personal culpability. It needs a rule ranking bodily effects by the same measure. -/
theorem lesser_personal_culpability_would_exclude_bodily_harm_only_if_that_harm_were_monotonic_in_the_gravity_of_personal_guilt
    {F : Type}
    (actual inherited : F)
    (stronger : F → F → Prop)
    (causesBodily : F → Prop)
    (culpability : stronger actual inherited)
    (noEffect : ¬ causesBodily actual)
    (comparison : ∀ x y, stronger x y → causesBodily y → causesBodily x) :
    ¬ causesBodily inherited := fun h => noEffect (comparison _ _ culpability h)

/-- I-II.85.5, ad 3. An episode of excessive eating is also a physical act. Aquinas distinguishes this from guilt as privation of grace ordered to right acts and from original justice as a bodily preservation. -/
theorem a_bodily_effect_of_an_immoderate_act_can_be_explained_through_its_material_action_without_making_ordinary_grace_a_guarantee_of_bodily_protection
    {A : Type}
    (eating : A)
    (excessive bodilyChange guilty losesGrace : A → Prop)
    (giftPreserves : Prop)
    (physical : excessive eating)
    (bodily : ∀ a, excessive a → bodilyChange a)
    (moral : guilty eating)
    (spiritual : ∀ a, guilty a → losesGrace a)
    (scope : ¬ giftPreserves) :
    (bodilyChange eating ∧ losesGrace eating) ∧ ¬ giftPreserves := ⟨⟨bodily _ physical,spiritual _ moral⟩,scope⟩

/-- I-II.85.5, s. c.. Romans 5:12 links one man with the entrance of sin and sin with death. The final inference here concerns mediation and leaves intention independent. -/
theorem the_two_links_in_pauls_romans_five_sentence_place_death_downstream_of_sin_without_making_it_the_sinners_intended_end
    {E : Type}
    (first sin death : E)
    (through remote : E → E → Prop)
    (entry : through first sin)
    (mortality : through sin death)
    (mediated : ∀ x y z, through x y → through y z → remote x z) :
    remote first death ∧ (∃ intermediate, through first intermediate ∧ through intermediate death) := ⟨mediated _ _ _ entry mortality,⟨sin,entry,mortality⟩⟩

/-- I-II.85.5, co.. The per accidens explanation removes a preventive cause. It requires both the original preservation and corruptible matter, plus the distinction between the sinner’s intention and the intended order of justice. -/
theorem removing_original_justice_can_expose_the_body_to_its_own_corruptibility_without_the_agent_intending_death_as_an_end
    {P : Type}
    (first : P)
    (losesJustice losesProtection corruptible exposed intendsDeath : P → Prop)
    (fault : losesJustice first)
    (matter : corruptible first)
    (gift : ∀ p, losesJustice p → losesProtection p)
    (vulnerability : ∀ p, corruptible p → losesProtection p → exposed p)
    (unintended : ¬ intendsDeath first) :
    (exposed first ∧ ¬ intendsDeath first) ∧ ¬ (∀ p, exposed p → intendsDeath p) := by
  have x := Aquinas.MoralWounds.loss_of_a_preserving_gift_can_account_for_mortality losesJustice losesProtection corruptible exposed first fault matter gift vulnerability
  exact ⟨⟨x,unintended⟩,fun all => unintended (all _ x)⟩

end Aquinas.LossOfProtectionAndTheTwoTimesOfRestoration
