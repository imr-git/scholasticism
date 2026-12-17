import Scholasticism.Aquinas.MoralBeautyAndHonor

namespace Aquinas.AbstinenceAndFood

/-- II-II.146.1, co.. Aquinas distinguishes merely eating less from regulating food under reason in light of need and circumstances. -/
theorem reducing_food_is_insufficient_for_abstinence_as_a_virtue
    {A : Type}
    (reducesFood fittingToNeed virtuousAbstinence : A → Prop)
    (omission : A)
    (lessFood : reducesFood omission)
    (mismatch : ¬ fittingToNeed omission)
    (measure : ∀ a, virtuousAbstinence a → fittingToNeed a) :
    ¬ (∀ a, reducesFood a → virtuousAbstinence a) := fun h => mismatch (measure omission (h omission lessFood))

/-- II-II.146.2, co.. The natural necessity and attraction attached to food are premises in Aquinas’s case for a special virtue. -/
theorem necessity_and_pleasure_of_food_ground_a_distinct_problem_of_moderation
    {G : Type}
    (necessaryForLife attractive createsDistinctDifficulty : G → Prop)
    (food : G)
    (need : necessaryForLife food)
    (pleasure : attractive food)
    (impulse : ∀ g, necessaryForLife g → attractive g → createsDistinctDifficulty g) :
    createsDistinctDifficulty food := impulse food need pleasure

end Aquinas.AbstinenceAndFood
