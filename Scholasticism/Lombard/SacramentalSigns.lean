universe u

namespace Lombard

/-- A test for efficacy, with the effect fixed as sanctifying grace. -/
theorem no_grace_without_sanctification {Rite : Type u} {r : Rite}
    {confersGrace cleansesSoul : Rite → Prop}
    (grace_sanctifies : ∀ x, confersGrace x → cleansesSoul x)
    (no_cleansing : ¬ cleansesSoul r) : ¬ confersGrace r :=
  fun h => no_cleansing (grace_sanctifies r h)

/-- The restriction to bodily cleansing belongs to Lombard's reading
    of the verse about the ashes, not to the definition of a bodily effect. -/
theorem ashes_do_not_confer_grace {Rite : Type u} {ashes : Rite}
    {confersGrace cleansesSoul cleansesFlesh : Rite → Prop}
    (grace_sanctifies : ∀ r, confersGrace r → cleansesSoul r)
    (hebrews_9_13 : cleansesFlesh ashes)
    (lombards_reading : cleansesFlesh ashes → ¬ cleansesSoul ashes) :
    ¬ confersGrace ashes :=
  no_grace_without_sanctification grace_sanctifies (lombards_reading hebrews_9_13)

/-- Sentences IV, d. 1, c. 4 (Quaracchi 1916). The witness is the purification
    with ashes discussed under Heb 9:13. The reading concerns this observance. -/
theorem proper_sacraments_among_signs
    {Rite : Type u} (ashes : Rite)
    (properSacrament sacredSign confersGrace cleansesSoul cleansesFlesh : Rite → Prop)
    (proper_sign : ∀ r, properSacrament r → sacredSign r)
    (proper_efficacy : ∀ r, properSacrament r → confersGrace r)
    (grace_sanctifies : ∀ r, confersGrace r → cleansesSoul r)
    (figure : sacredSign ashes)
    (hebrews_9_13 : cleansesFlesh ashes)
    (lombards_reading : cleansesFlesh ashes → ¬ cleansesSoul ashes) :
    (∀ r, properSacrament r → sacredSign r) ∧
      ∃ r, sacredSign r ∧ ¬ properSacrament r := by
  refine ⟨proper_sign, ashes, figure, ?_⟩
  have lacksGrace := ashes_do_not_confer_grace grace_sanctifies hebrews_9_13 lombards_reading
  exact fun proper => lacksGrace (proper_efficacy ashes proper)

/-- Bodily purification alone leaves open a model where the same act also
    sanctifies the soul and every sacred sign is a proper sacrament. -/
theorem bodily_cleansing_allows_spiritual_cleansing :
    ∃ (proper sign grace soul flesh : Unit → Prop),
      (∀ r, proper r → sign r) ∧ (∀ r, proper r → grace r) ∧
      (∀ r, grace r → soul r) ∧ sign () ∧ flesh () ∧ soul () ∧
      (∀ r, sign r → proper r) := by
  let holds : Unit → Prop := fun _ => True
  exact ⟨holds, holds, holds, holds, holds, fun _ h => h, fun _ h => h,
    fun _ h => h, True.intro, True.intro, True.intro, fun _ h => h⟩

end Lombard
