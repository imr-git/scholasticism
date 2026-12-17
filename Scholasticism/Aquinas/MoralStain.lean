import Scholasticism.Aquinas.MoralWounds

namespace Aquinas.MoralStain

/-- I-II.86.1. Adherence against reason and divine law lessens the soul’s splendor, an effect Aquinas describes by analogy as a stain. -/
theorem disordered_attachment_explains_the_metaphor_of_stain
    {A : Type}
    (adheresAgainstRule losesSplendor stained : A → Prop)
    (a : A)
    (attachment : adheresAgainstRule a)
    (light : ∀ x, adheresAgainstRule x → losesSplendor x)
    (metaphor : ∀ x, losesSplendor x → stained x) :
    stained a := metaphor a (light a attachment)

inductive Orientation where | toward | away deriving DecidableEq
inductive Change where | depart | cease | returnToGood deriving DecidableEq

def afterChange (position : Orientation) : Change → Orientation
  | .depart => .away
  | .cease => position
  | .returnToGood => .toward

/-- I-II.86.2. Cessation by itself leaves the orientation previously
reached, whereas an actual return restores the former orientation. -/
theorem cessation_and_return_differ :
    afterChange (afterChange .toward .depart) .cease = .away ∧
    afterChange (afterChange .toward .depart) .returnToGood = .toward := ⟨rfl, rfl⟩

end Aquinas.MoralStain
