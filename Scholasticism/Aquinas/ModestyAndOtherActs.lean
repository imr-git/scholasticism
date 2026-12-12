import Scholasticism.Aquinas.CrueltyAndClemency

namespace Aquinas.ModestyAndOtherActs

/-- II-II.160.1, co.. The special exercise of temperance in the hardest matters leaves other acts to be governed under modesty. -/
theorem lesser_matters_of_moderation_still_require_a_virtue
    {A : Type}
    (needsModeration temperancesStrictMatter fallsUnderModesty : A → Prop)
    (conduct : A)
    (regulation : needsModeration conduct)
    (secondary : ¬ temperancesStrictMatter conduct)
    (province : ∀ a, needsModeration a → (¬ temperancesStrictMatter a) → fallsUnderModesty a) :
    fallsUnderModesty conduct := province conduct regulation secondary

/-- II-II.160.2, co.. Different enumerations set apart special objects, whereas the broad term can cover a movement of hope and an outward gesture. -/
theorem modesty_in_ciceros_broad_sense_can_extend_to_inner_as_well_as_exterior_actions
    {A : Type}
    (internal externalAct broadModesty : A → Prop)
    (hope gesture : A)
    (inward : internal hope ∧ broadModesty hope)
    (outward : externalAct gesture ∧ broadModesty gesture) :
    (∃ a, internal a ∧ broadModesty a) ∧ (∃ a, externalAct a ∧ broadModesty a) := ⟨⟨hope, inward⟩, ⟨gesture, outward⟩⟩

end Aquinas.ModestyAndOtherActs
