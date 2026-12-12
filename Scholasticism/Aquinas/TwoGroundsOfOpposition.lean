import Scholasticism.Aquinas.MoralPassions

namespace Aquinas.TwoGroundsOfOpposition

open Aquinas.MoralPassions

/-- The three irascible examples used in I-II.23.2. Aquinas cites hope and fear for opposed objects, hope and despair for opposite movements about a good, and daring and fear for opposite movements about an evil. -/
inductive Ground where
  | opposedObjects
  | directionAboutOneObject
  deriving DecidableEq

inductive AttestedContrast : Ground → Passion → Passion → Prop where
  | hopeAndFear : AttestedContrast .opposedObjects .hope .fear
  | hopeAndDespair : AttestedContrast .directionAboutOneObject .hope .despair
  | daringAndFear : AttestedContrast .directionAboutOneObject .daring .fear
  | reverse {g a b} : AttestedContrast g a b → AttestedContrast g b a

/-- I-II.23.2 s.c. and co. The same fear has a contrary about its own arduous object and a contrary by opposition of objects. The previously selected pairing supplies the former equality of objects. -/
theorem fear_has_contraries_on_two_grounds_and_the_objects_agree_only_on_one_of_them :
    AttestedContrast .opposedObjects .fear .hope ∧ objectOf .fear ≠ objectOf .hope ∧
    AttestedContrast .directionAboutOneObject .fear .daring ∧ objectOf .fear = objectOf .daring := by
  have same := (Aquinas.MoralPassions.paired_objects .fear .daring rfl).2 rfl
  exact ⟨.reverse .hopeAndFear, by decide, .reverse .daringAndFear, same⟩

/-- I-II.23.2 co. No single-valued choice of a partner records every irascible opposition explicitly given in the text. This includes the two contrasts of hope as well as the two contrasts of fear. -/
theorem no_single_partner_can_record_all_the_contraries_aquinas_gives_for_fear :
    AttestedContrast .directionAboutOneObject .hope .despair ∧
    ¬ ∃ partner : Passion → Passion, ∀ g a b, AttestedContrast g a b → partner a = b := by
  refine ⟨.hopeAndDespair, ?_⟩
  rintro ⟨partner, all⟩
  obtain ⟨byObject, _, byDirection, _⟩ := fear_has_contraries_on_two_grounds_and_the_objects_agree_only_on_one_of_them
  have first := all _ _ _ byObject
  have second := all _ _ _ byDirection
  exact (by decide : (Passion.hope ≠ Passion.daring)) (first.symm.trans second)

/-- I–II.23.2 arg. 2 and co. Generation and corruption are compared by coming to and departing from being. Whitening and blackening reverse starting and finishing colors. The same definition of opposed endpoints cannot express both examples. -/
theorem approach_and_withdrawal_can_concern_one_terminus_while_other_changes_reverse_two_positive_termini {Change Terminus : Type}
    (generation corruption whitening blackening : Change)
    (being white black : Terminus)
    (startsAt endsAt : Change → Terminus → Prop)
    (coming : endsAt generation being)
    (going : startsAt corruption being)
    (lightening : startsAt whitening black ∧ endsAt whitening white)
    (darkening : startsAt blackening white ∧ endsAt blackening black)
    (different : white ≠ black) :
    (∃ t, endsAt generation t ∧ startsAt corruption t) ∧ (∃ a, ∃ b, a ≠ b ∧ startsAt whitening a ∧ endsAt whitening b ∧ startsAt blackening b ∧ endsAt blackening a) := by
  exact ⟨⟨_, coming, going⟩, ⟨black, white, Ne.symm different, lightening.1, lightening.2, darkening.1, darkening.2⟩⟩

/-- I–II.23.2 arg. 3 and co. A good under its goodness attracts. The difficulty of that same good supplies an aspect under which an agent can give up. Reversing orientation therefore need not reverse which good is at issue. -/
theorem retreat_from_a_good_can_be_explained_by_its_difficulty_and_need_not_be_retreat_from_good_as_good {Aspect Thing : Type}
    (prize : Thing)
    (goodness difficulty : Aspect)
    (attractive daunting : Thing → Aspect → Prop)
    (approaches withdraws : Thing → Aspect → Prop)
    (worth : attractive prize goodness)
    (obstacle : daunting prize difficulty)
    (attraction : ∀ g a, attractive g a → approaches g a)
    (despair : ∀ g a, daunting g a → withdraws g a)
    (quaGood : ¬ withdraws prize goodness) :
    (approaches prize goodness ∧ withdraws prize difficulty) ∧ goodness ≠ difficulty ∧ ¬ (∀ g a b, approaches g a → ¬ withdraws g b) := by
  have coming := attraction _ _ worth
  have retreat := despair _ _ obstacle
  exact ⟨⟨coming, retreat⟩, fun eq => quaGood (eq ▸ retreat), fun claim => claim _ _ _ coming retreat⟩

/-- I–II.23.2 arg. 1. The passions serving a concupiscible end can oppose one another by approach and retreat about a single arduous evil even though the opposition of the final joys and sorrows concerns different objects. -/
theorem ordering_one_passion_to_another_does_not_require_it_to_inherit_every_ground_of_opposition {EndState Episode Thing : Type}
    (fear daring : Episode)
    (endOf : Episode → EndState)
    (danger : Thing)
    (about : Episode → Thing → Prop)
    (approaches withdraws : Episode → Prop)
    (concupiscibleEnd : EndState → Prop)
    (shared : about fear danger ∧ about daring danger)
    (orientation : withdraws fear ∧ approaches daring)
    (distinct : ∀ e, withdraws e → ¬ approaches e)
    (service : concupiscibleEnd (endOf fear) ∧ concupiscibleEnd (endOf daring)) :
    (concupiscibleEnd (endOf fear) ∧ concupiscibleEnd (endOf daring)) ∧ fear ≠ daring ∧ (∃ g, about fear g ∧ about daring g) := by
  exact ⟨service, fun eq => distinct _ orientation.1 (eq ▸ orientation.2), ⟨_, shared⟩⟩

end Aquinas.TwoGroundsOfOpposition
