import Scholasticism.Aquinas.MoralKindsOfLaw
import Scholasticism.Aquinas.MoralOldPrecepts

namespace Aquinas.TheDivisionsOfLaw

/-- I–II.91 and 93 prologues read with 91.6. In the transition to individual laws the fomes is sent back to original sin. Taking this penal consequence as a sixth directly rational standard would erase the distinction on which its denomination as law depends. -/
theorem the_law_of_sin_can_be_named_in_the_division_without_becoming_a_rule_of_right_conduct {Principle : Type}
    (fomes standard : Principle)
    (opposesReason direct penal named : Principle → Prop)
    (rebellion : opposesReason fomes)
    (penalty : penal fomes)
    (norm : ∀ x, direct x → ¬ opposesReason x)
    (byPenalty : ∀ x, penal x → named x)
    (proper : direct standard) :
    named fomes ∧ direct standard ∧ fomes ≠ standard ∧ ¬ (∀ x, named x → direct x) := by
  obtain ⟨p, no⟩ := Aquinas.MoralKindsOfLaw.the_fomes_has_the_name_of_law_only_under_a_penal_description opposesReason direct penal fomes rebellion penalty norm
  exact ⟨byPenalty _ p, proper, fun eq => no (eq ▸ proper), fun all => no (all _ (byPenalty _ p))⟩

/-- I–II.99–100 prologues. The threefold division applies to the precepts. In 99.5 Aquinas distinguishes a stated reason or exhortation from a further precept. Applying the division to every sentence in the law would require a stronger premise. -/
theorem a_threefold_division_of_commands_leaves_room_for_reasons_given_for_observance {Passage : Type}
    (exhortation : Passage)
    (included command natural worship civil moral ceremonial judicial : Passage → Prop)
    (recognized : included exhortation)
    (recommendation : ¬ command exhortation)
    (division : ∀ x, command x → natural x ∨ worship x ∨ civil x)
    (nRule : ∀ x, natural x → moral x)
    (wRule : ∀ x, worship x → ceremonial x)
    (cRule : ∀ x, civil x → judicial x)
    (kinds : ∀ x, moral x ∨ ceremonial x ∨ judicial x → command x) :
    (∀ x, command x → moral x ∨ ceremonial x ∨ judicial x) ∧ ¬ (∀ x, included x → moral x ∨ ceremonial x ∨ judicial x) := by
  refine ⟨fun x h => Aquinas.MoralOldPrecepts.the_three_kinds_of_precept_follow_the_form_of_direction natural worship civil moral ceremonial judicial x (division x h) nRule wRule cRule, ?_⟩
  exact fun all => recommendation (kinds _ (all _ recognized))

end Aquinas.TheDivisionsOfLaw
