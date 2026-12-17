import Scholasticism.Lombard
import Scholasticism.Aquinas

universe u

namespace ScholasticTheology

/-- The two readings use one sense of "confers grace": genuine efficient
    causality for this effect, including instrumental causality. Signification
    is given separately for each rite. -/
theorem sacred_signs_differ_in_efficacy
    {Agent : Type u} {god ashes washing : Agent}
    {sacredSign confersGrace cleansesFlesh cleansesSoul : Agent → Prop}
    {created withinOwnPower principal instrumental : Agent → Prop}
    {actsThrough : Agent → Agent → Prop} {savedThroughWashing : Prop}
    (ashes_sign : sacredSign ashes) (washing_sign : sacredSign washing)
    (grace_sanctifies : ∀ r, confersGrace r → cleansesSoul r)
    (hebrews_9_13 : cleansesFlesh ashes)
    (lombards_reading : cleansesFlesh ashes → ¬ cleansesSoul ashes)
    (creator_or_creature : ∀ a, a = god ∨ created a)
    (principal_power : ∀ a, principal a → withinOwnPower a)
    (grace_exceeds_nature : ∀ a, created a → ¬ withinOwnPower a)
    (titus_3_5 : savedThroughWashing)
    (aquinas_reading : savedThroughWashing → actsThrough god washing)
    (operation : ∀ a i, actsThrough a i → confersGrace i)
    (causal_division : ∀ a, confersGrace a → principal a ∨ instrumental a)
    (washing_distinct : washing ≠ god) :
    (∃ r, sacredSign r ∧ confersGrace r ∧ instrumental r ∧ ¬ principal r) ∧
    (∃ r, sacredSign r ∧ ¬ confersGrace r) := by
  have ashes_effect := Lombard.ashes_do_not_confer_grace grace_sanctifies hebrews_9_13 lombards_reading
  have washing_effect := Aquinas.baptismal_efficacy_from_created_power
    creator_or_creature principal_power grace_exceeds_nature titus_3_5 aquinas_reading
    operation causal_division washing_distinct
  exact ⟨⟨washing, washing_sign, washing_effect⟩, ⟨ashes, ashes_sign, ashes_effect⟩⟩

end ScholasticTheology
