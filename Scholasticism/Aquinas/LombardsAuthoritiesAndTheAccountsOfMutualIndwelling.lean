import Scholasticism.Aquinas.ThePlacesOfTrialAndTheContinuityOfPunishment
import Scholasticism.Lombard.EqualityAndExclusionArguments

namespace Aquinas.Prima

/-- ST I. 42.5, co. How Aquinas classifies the Master’s witnesses. -/
theorem the_whole_common_nature_gives_reciprocal_indwelling_without_making_mutual_spatial_enclosure_or_reversed_origin_follow
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (entireIn : Kind → Person → Prop)
    (indwells enclosed begottenOf : Person → Person → Prop)
    (different : father ≠ son)
    (shares : nature father = nature son)
    (third : nature father = nature spirit)
    (whole : ∀ p, entireIn (nature p) p)
    (presence : ∀ x y, entireIn (nature x) y → indwells x y)
    (bodies : ∀ x y, enclosed x y → enclosed y x → x = y)
    (birth : begottenOf son father ∧ ¬ begottenOf father son)
    : (indwells father son ∧ indwells son father) ∧ ¬ (∀ x y, indwells x y → enclosed x y) ∧ ¬ (∀ x y, indwells x y → begottenOf x y) := by
  have h := Lombard.the_ground_of_indwelling_in_the_whole_common_nature_covers_the_sons_two_directions_as_well_as_those_of_father_and_spirit father son spirit nature entireIn indwells different shares third whole presence
  have pair := And.intro h.1.1 h.2.1.1
  have space := Lombard.hilarys_reciprocal_indwelling_cannot_mean_that_each_of_two_distinct_persons_is_spatially_enclosed_by_the_other father son indwells enclosed different pair bodies
  exact ⟨pair,space.2.1,fun all => birth.2 (all _ _ pair.1)⟩

end Aquinas.Prima
