import Scholasticism.Aquinas.MoralGospelPrecepts

namespace Aquinas.MoralNeedForGrace

/-- I-II.109.1. Ordinary natural understanding depends on divine motion while requiring no further light beyond the natural intellectual power. -/
theorem divine_motion_and_further_illumination_have_different_scopes
    {A : Type}
    (understands divineMotion addedLight : A → Prop)
    (ordinary : A)
    (knowledge : understands ordinary)
    (firstCause : ∀ x, understands x → divineMotion x)
    (naturalLight : ¬ addedLight ordinary) :
    divineMotion ordinary ∧ ¬ addedLight ordinary := ⟨firstCause ordinary knowledge, naturalLight⟩

/-- I-II.109.2. An agent may accomplish a particular natural good while still needing healing for the complete order of action. -/
theorem a_particular_natural_good_does_not_establish_self_sufficiency
    {A : Type}
    (particularGood wounded needsHealing : A → Prop)
    (agent : A)
    (work : particularGood agent)
    (condition : wounded agent)
    (medicine : ∀ x, wounded x → needsHealing x) :
    particularGood agent ∧ needsHealing agent := ⟨work, medicine agent condition⟩

/-- I-II.109.3. Where the will consistently prefers a private good to the common divine good, nature requires healing to recover its due love. -/
theorem preference_for_private_good_impedes_natural_love_of_god_above_self
    {A : Type}
    (privateFirst healed lovesGodAboveSelf : A → Prop)
    (a : A)
    (disorder : privateFirst a)
    (restoration : ∀ x, privateFirst x → lovesGodAboveSelf x → healed x)
    (unhealed : ¬ healed a) :
    ¬ lovesGodAboveSelf a := fun h => unhealed (restoration a disorder h)

/-- I-II.109.4. The substance of an observed act and its performance from charity have different conditions. -/
theorem fulfilling_a_command_in_charity_requires_grace
    {A : Type}
    (outward meetsInCharity hasCharity grace : A → Prop)
    (a : A)
    (obedience : outward a)
    (modeOfAction : meetsInCharity a)
    (charity : ∀ x, meetsInCharity x → hasCharity x)
    (gift : ∀ x, hasCharity x → grace x) :
    outward a ∧ grace a := ⟨obedience, gift a (charity a modeOfAction)⟩

/-- I-II.109.5. An act proportioned only to nature cannot be proportioned to eternal life as a meritorious act. -/
theorem natural_acts_alone_do_not_merit_a_supernatural_end
    {A : Type}
    (merelyNatural proportionateToGlory meritsGlory : A → Prop)
    (act : A)
    (principle : merelyNatural act)
    (proportion : ∀ x, merelyNatural x → ¬ proportionateToGlory x)
    (merit : ∀ x, meritsGlory x → proportionateToGlory x) :
    ¬ meritsGlory act := fun h => proportion act principle (merit act h)

/-- I-II.109.6. Preparing to receive grace entails turning to God, and that very turning of the will requires God’s motion. -/
theorem preparation_for_grace_itself_requires_divine_motion
    {A : Type}
    (prepares turnsToGod divinelyMoved : A → Prop)
    (a : A)
    (preparation : prepares a)
    (conversion : ∀ x, prepares x → turnsToGod x)
    (mover : ∀ x, turnsToGod x → divinelyMoved x) :
    divinelyMoved a := mover a (conversion a preparation)

/-- I-II.109.7. Restoring the soul’s light and its orientation requires the habitual gift and divine movement of the will. -/
theorem recovery_from_sin_requires_both_renewal_and_motion
    {A : Type}
    (rises lightRestored turnsToGod habitualGift divineMotion : A → Prop)
    (a : A)
    (returnFromSin : rises a)
    (aspects : ∀ x, rises x → lightRestored x ∧ turnsToGod x)
    (light : ∀ x, lightRestored x → habitualGift x)
    (mover : ∀ x, turnsToGod x → divineMotion x) :
    habitualGift a ∧ divineMotion a := ⟨light a (aspects a returnFromSin).1, mover a (aspects a returnFromSin).2⟩

/-- I-II.109.8. Avoidability of each single fault need not yield a
single course on which all faults are avoided. This finite model checks
the scope of the quantifiers used in the article's first distinction. -/
theorem particular_avoidability_is_not_joint_avoidability :
    (∀ event : Bool, ∃ course : Bool, course = event) ∧
    ¬ (∃ course : Bool, ∀ event : Bool, course = event) := by
  refine ⟨fun e => ⟨e, rfl⟩, ?_⟩
  rintro ⟨c, h⟩
  have impossible : false = true := (h false).symm.trans (h true)
  cases impossible

/-- I-II.109.9. The justified person retains limitations of foresight and can still need divine direction. -/
theorem habitual_grace_does_not_remove_the_need_for_present_guidance
    {A : Type}
    (inGrace limitedForesight needsDirection : A → Prop)
    (person : A)
    (state : inGrace person)
    (limitation : limitedForesight person)
    (guidance : ∀ x, limitedForesight x → needsDirection x) :
    inGrace person ∧ needsDirection person := ⟨state, guidance person limitation⟩

/-- I-II.109.10. Some recipients of grace do not continue in it to the end, so present justification alone does not guarantee the gift of final perseverance. -/
theorem present_grace_is_distinct_from_final_perseverance
    {A : Type}
    (grace continuesToEnd perseverance : A → Prop)
    (person : A)
    (gift : grace person)
    (lapse : ¬ continuesToEnd person)
    (finality : ∀ x, perseverance x → continuesToEnd x) :
    ¬ (∀ x, grace x → perseverance x) := fun h => lapse (finality person (h person gift))

end Aquinas.MoralNeedForGrace
