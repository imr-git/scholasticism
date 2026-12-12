import Scholasticism.Aquinas.Will

namespace Aquinas.Prima

/-- ST I.20.1. Love as the first act of appetite. -/
theorem desire_and_joy_presuppose_love
    (E : Type)
    (desired enjoyed loved : E → Prop)
    (willInAct : ∃ x, desired x ∨ enjoyed x)
    (absentGood : ∀ x, desired x → loved x)
    (presentGood : ∀ x, enjoyed x → loved x)
    : ∃ x, loved x := by
  obtain ⟨x, d | j⟩ := willInAct
  · exact ⟨x, absentGood x d⟩
  · exact ⟨x, presentGood x j⟩

/-- ST I.20.2. Love expressed in giving existence. -/
theorem creative_love_of_existing_things
    (E F : Type)
    (existence : E → F)
    (occurs : E → Prop)
    (goodFor willedFor : F → E → Prop)
    (goodOfBeing : ∀ x, occurs x → goodFor (existence x) x)
    (causation : ∀ x, occurs x → willedFor (existence x) x)
    : ∀ x, occurs x → ∃ g, goodFor g x ∧ willedFor g x := fun x h => ⟨existence x, goodOfBeing x h, causation x h⟩

/-- ST I.20.3. Difference in the good willed. -/
theorem unequal_gifts_with_an_undivided_act
    (E F G : Type)
    (a b : E)
    (volition : E → F)
    (received willedGood : E → G)
    (greater : G → G → Prop)
    (oneAct : volition a = volition b)
    (difference : greater (received a) (received b))
    (gift : ∀ x, willedGood x = received x)
    : volition a = volition b ∧ greater (willedGood a) (willedGood b) := by
  refine ⟨oneAct, ?_⟩
  rw [gift a, gift b]
  exact difference

/-- ST I.20.4. A better creature and a greater gift. -/
theorem greater_good_entails_greater_love_as_to_effect
    (E F : Type)
    (given intended : E → F)
    (exceeds : F → F → Prop)
    (lovedMore : E → E → Prop)
    (causes : ∀ x, intended x = given x)
    (meaning : ∀ a b, exceeds (intended a) (intended b) → lovedMore a b)
    : ∀ a b, exceeds (given a) (given b) → lovedMore a b := by
  intro a b better
  apply meaning
  rw [causes a, causes b]
  exact better

/-- ST I.21.1. Distributive justice in the divine government. -/
theorem distributive_justice_without_exchange
    (E : Type)
    (creature : E → Prop)
    (proportionate : E → Prop)
    (repays previouslyGiven : E → Prop)
    (government : ∀ x, creature x → proportionate x)
    (exchange : ∀ x, repays x → previouslyGiven x)
    (firstGift : ∀ x, ¬ previouslyGiven x)
    : (∀ x, creature x → proportionate x) ∧ (∀ x, ¬ repays x) := ⟨government, fun x h => firstGift x (exchange x h)⟩

/-- ST I.21.2. Justice regarded as truth. -/
theorem justice_as_conformity_to_wisdom
    (E F : Type)
    (wisdom : F)
    (just : E → Prop)
    (orderedBy agreesWith : E → F → Prop)
    (distribution : ∀ x, just x → orderedBy x wisdom)
    (measure : ∀ x f, orderedBy x f → agreesWith x f)
    : ∀ x, just x → agreesWith x wisdom := fun x h => measure x wisdom (distribution x h)

/-- ST I.21.3. Mercy in its effect. -/
theorem mercy_in_the_effect_of_removing_defect
    (E F : Type)
    (defect : E → Prop)
    (lacks supplied : E → F → Prop)
    (relieved : E → Prop)
    (privation : ∀ x, defect x → ∃ p, lacks x p)
    (repair : ∀ x p, lacks x p → supplied x p → relieved x)
    : ∀ x, defect x → (∀ p, lacks x p → supplied x p) → relieved x := by
  intro x h gives
  obtain ⟨p, missing⟩ := privation x h
  exact repair x p missing (gives p missing)

/-- ST I.21.4. A free ground for what is due. -/
theorem a_claim_upon_a_gift_ultimately_has_a_free_ground
    (E : Type)
    (claim : E)
    (priorGround : E → E → Prop)
    (gratuitous : E → Prop)
    (order : WellFounded priorGround)
    (unowed : ∀ x, (¬ ∃ p, priorGround p x) → gratuitous x)
    : ∃ r, InSeries priorGround r claim ∧ gratuitous r := by
  obtain ⟨r, chain, first⟩ := series_has_first order claim
  exact ⟨r, chain, unowed r first⟩

/-- ST I.22.1. Providence as the intelligible order to an end. -/
theorem order_to_an_end_preexists_in_the_divine_intellect
    (E F : Type)
    (order : E)
    (plan : E → F)
    (good created : E → Prop)
    (presentToIntellect : F → Prop)
    (goodness : good order)
    (causality : ∀ x, good x → created x)
    (design : ∀ x, created x → presentToIntellect (plan x))
    : created order ∧ presentToIntellect (plan order) := ⟨causality order goodness, design order (causality order goodness)⟩

/-- ST I.22.2. Providential order extends to individuals. -/
theorem singulars_fall_under_providence
    (E : Type)
    (singular creature caused orderedToEnd : E → Prop)
    (individuals : ∀ x, singular x → creature x)
    (causality : ∀ x, creature x → caused x)
    (finality : ∀ x, caused x → orderedToEnd x)
    : ∀ x, singular x → orderedToEnd x := fun x h => finality x (causality x (individuals x h))

/-- ST I.22.3. An immediate plan with subordinate executors. -/
theorem direct_planning_and_mediated_execution
    (E F : Type)
    (effect : E → Prop)
    (inPlan : E → Prop)
    (empowered effects : F → E → Prop)
    (reason : ∀ x, effect x → inPlan x)
    (subordinate : ∃ c x, effect x ∧ empowered c x)
    (operation : ∀ c x, empowered c x → effects c x)
    : ∃ x c, inPlan x ∧ empowered c x ∧ effects c x := by
  obtain ⟨c, x, hx, granted⟩ := subordinate
  exact ⟨x, c, reason x hx, granted, operation c x granted⟩

/-- ST I.22.4. A providential order may contain contingent events. -/
theorem providence_orders_different_modes_of_event
    (E F : Type)
    (plannedNec plannedCont occursNec occursCont : E → Prop)
    (assigned : F → E → Prop)
    (necessary contingent : F → Prop)
    (firm : ∀ x, plannedNec x → ∃ c, assigned c x ∧ necessary c)
    (defeasible : ∀ x, plannedCont x → ∃ c, assigned c x ∧ contingent c)
    (efficacy : ∀ c x, assigned c x → (necessary c → occursNec x) ∧ (contingent c → occursCont x))
    : (∀ x, plannedNec x → occursNec x) ∧ (∀ x, plannedCont x → occursCont x) := by
  constructor
  · intro x h
    obtain ⟨c, a, n⟩ := firm x h
    exact (efficacy c x a).1 n
  · intro x h
    obtain ⟨c, a, k⟩ := defeasible x h
    exact (efficacy c x a).2 k

end Aquinas.Prima
