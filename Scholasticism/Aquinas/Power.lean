import Scholasticism.Aquinas.Election

namespace Aquinas.Prima

/-- ST I.25.1. Power to act and capacity to be acted upon. -/
theorem active_power_and_absence_of_passive_potency
    (E F : Type)
    (god : E)
    (actual impartible passiveCapacity : E → F → Prop)
    (operation : ∀ x f, actual x f → impartible x f)
    (purity : ∀ f, ¬ passiveCapacity god f)
    : ∀ f, actual god f → impartible god f ∧ ¬ passiveCapacity god f := fun f h => ⟨operation god f h, purity f⟩

/-- ST I.25.2. Infinity of active power. -/
theorem unlimited_act_excludes_a_bound_on_power
    (F : Type)
    (boundsPower boundsAct : F → Prop)
    (proportionality : ∀ b, boundsPower b → boundsAct b)
    (infinity : ∀ b, ¬ boundsAct b)
    : ¬ ∃ b, boundsPower b := by
  intro bounded
  obtain ⟨b, h⟩ := bounded
  exact infinity b (proportionality b h)

/-- ST I.25.3. The domain of omnipotence. -/
theorem omnipotence_and_consistency_of_the_object
    (E : Type)
    (contradictory intelligible achievable : E → Prop)
    (objectOfPower : ∀ x, achievable x → intelligible x)
    (consistency : ∀ x, contradictory x → ¬ intelligible x)
    (sufficiency : ∀ x, intelligible x → achievable x)
    : (∀ x, intelligible x → achievable x) ∧ (∀ x, contradictory x → ¬ achievable x) := ⟨sufficiency, fun x clash power => consistency x clash (objectOfPower x power)⟩

/-- ST I.25.4. A past fact and its supposed undoing. -/
theorem a_fixed_past_event_cannot_be_unhappened
    (E F : Type)
    (actualHistory : E)
    (event : F)
    (occurred : E → F → Prop)
    (samePast : E → E → Prop)
    (fact : occurred actualHistory event)
    (preserves : ∀ w v f, samePast w v → occurred w f → occurred v f)
    : ¬ ∃ h, samePast actualHistory h ∧ ¬ occurred h event := by
  intro candidate
  obtain ⟨h, same, undone⟩ := candidate
  exact undone (preserves actualHistory h event same fact)

/-- ST I.25.5. Possible orders beyond the actual order. -/
theorem other_fitting_orders_are_within_divine_power
    (E : Type)
    (chosen other : E)
    (fitting possible made : E → Prop)
    (different : other ≠ chosen)
    (goodness : fitting other)
    (scope : ∀ x, fitting x → possible x)
    (actualOrder : ∀ x, made x → x = chosen)
    : ∃ x, possible x ∧ ¬ made x := ⟨other, scope other goodness, fun h => different (actualOrder other h)⟩

/-- ST I.25.6. What can improve while a kind remains the same. -/
theorem essential_change_and_improvement_in_an_accident
    (E F : Type)
    (thing : E)
    (essenceAfter essence : E → F)
    (wiser unchangedKind : E → Prop)
    (species : ∀ x, unchangedKind x ↔ essenceAfter x = essence x)
    (improved : wiser thing ∧ essenceAfter thing = essence thing)
    : (∀ x, essenceAfter x ≠ essence x → ¬ unchangedKind x) ∧ (wiser thing ∧ unchangedKind thing) := ⟨fun x d same => d ((species x).mp same), ⟨improved.1, (species thing).mpr improved.2⟩⟩

/-- ST I.26.1. Blessedness of the first intellect. -/
theorem perfect_good_of_an_intellectual_nature
    (E F : Type)
    (god : E)
    (understands : E → F → Prop)
    (ownGood : E → F)
    (lacksDueGood : E → Prop)
    (blessed : E → Prop)
    (selfKnowledge : understands god (ownGood god))
    (perfection : ¬ lacksDueGood god)
    (criterion : ∀ x, understands x (ownGood x) → ¬ lacksDueGood x → blessed x)
    : blessed god := criterion god selfKnowledge perfection

/-- ST I.26.2. Beatitude under the aspect of understanding. -/
theorem beatitude_considered_as_intellectual_act
    (E F : Type)
    (god : E)
    (finalAct understanding being : E → F)
    (operation : ∀ x, finalAct x = understanding x)
    (identity : understanding god = being god)
    : finalAct god = understanding god ∧ finalAct god = being god := ⟨operation god, (operation god).trans identity⟩

/-- ST I.26.3. Object and act in created beatitude. -/
theorem one_object_and_created_acts_of_beatitude
    (E F : Type)
    (god : E)
    (blessed creature : E → Prop)
    (objectOf : E → E)
    (actOf : E → F)
    (created : F → Prop)
    (object : ∀ x, blessed x → objectOf x = god)
    (received : ∀ x, creature x → created (actOf x))
    : ∀ x, creature x → blessed x → objectOf x = god ∧ created (actOf x) := fun x h vision => ⟨object x vision, received x h⟩

/-- ST I.26.4. Goods of the happy life in the divine good. -/
theorem desirable_goods_preexist_in_divine_beatitude
    (E F : Type)
    (divineGood : E)
    (good : F → Prop)
    (desiredIn : F → E → Prop)
    (participatedFrom eminentlyIn : F → E → Prop)
    (desirability : ∀ f x, desiredIn f x → good f)
    (participation : ∀ f, good f → participatedFrom f divineGood)
    (perfection : ∀ f x, participatedFrom f x → eminentlyIn f x)
    : ∀ f x, desiredIn f x → eminentlyIn f divineGood := fun f x h => perfection f divineGood (participation f (desirability f x h))

end Aquinas.Prima
