import Scholasticism.Aquinas.MoralPenalDebt

namespace Aquinas.MoralVenialMortal

/-- I-II.88.1. Loss of the internal principle can leave room for repair by divine power. -/
theorem reparability_is_relative_to_an_internal_principle
    {A : Type}
    (losesEnd internallyReparable divinelyReparable : A → Prop)
    (a : A)
    (aversion : losesEnd a)
    (internal : ∀ x, losesEnd x → ¬ internallyReparable x)
    (mercy : divinelyReparable a) :
    ¬ internallyReparable a ∧ divinelyReparable a := ⟨internal a aversion, mercy⟩

/-- I-II.88.2. A trifling utterance can be deliberately ordered to an end contrary to the last end. -/
theorem an_end_can_give_a_light_act_a_grave_orientation
    {A : Type}
    (lightByObject forGraveEnd aversion : A → Prop)
    (speech : A)
    (words : lightByObject speech)
    (purpose : forGraveEnd speech)
    (finality : ∀ x, forGraveEnd x → aversion x) :
    ∃ x, lightByObject x ∧ aversion x := ⟨speech, words, finality speech purpose⟩

/-- I-II.88.3. Repeated failure to observe lesser order can weaken the disposition to obey greater order. -/
theorem habitual_small_disorders_can_remove_a_restraint
    {A : Type}
    (accustomedToOmit weakensRestraint disposedToGrave : A → Prop)
    (a : A)
    (practice : accustomedToOmit a)
    (habit : ∀ x, accustomedToOmit x → weakensRestraint x)
    (opportunity : ∀ x, weakensRestraint x → disposedToGrave x) :
    disposedToGrave a := opportunity a (habit a practice)

/-- I-II.88.4. Where each listed act preserves the end, counting additional such acts supplies no individual act of aversion. -/
theorem aggregation_alone_cannot_supply_aversion_from_the_end
    {A : Type}
    (present retainsEnd aversion : A → Prop)
    (venial : ∀ a, present a → retainsEnd a)
    (incompatible : ∀ a, retainsEnd a → ¬ aversion a) :
    ¬ (∃ a, present a ∧ aversion a) := by
  rintro ⟨a, h, turns⟩
  exact incompatible a (venial a h) turns

/-- I-II.88.5. A circumstance that introduces aversion from the last end becomes a specific moral difference. -/
theorem a_species_changing_condition_exceeds_a_mere_circumstance
    {C : Type}
    (merelyCircumstantial newSpecificDifference introducesAversion : C → Prop)
    (c : C)
    (difference : introducesAversion c)
    (objectChange : ∀ x, introducesAversion x → newSpecificDifference x)
    (formal : ∀ x, merelyCircumstantial x → ¬ newSpecificDifference x) :
    ¬ merelyCircumstantial c := fun h => formal c h (objectChange c difference)

/-- I-II.88.6. An act grave in kind can fail to have the full character of a mortal human act through suddenness. -/
theorem lack_of_deliberation_prevents_full_mortal_imputation
    {A : Type}
    (graveKind deliberate fullyMortal : A → Prop)
    (a : A)
    (objectClass : graveKind a)
    (sudden : ¬ deliberate a)
    (humanAct : ∀ x, fullyMortal x → deliberate x) :
    graveKind a ∧ ¬ fullyMortal a := ⟨objectClass, fun h => sudden (humanAct a h)⟩

end Aquinas.MoralVenialMortal
