import Scholasticism.Aquinas.FaithConfession

namespace Aquinas.FaithAsVirtue

/-- II-II.4.1, co.. Firm assent to what is not apparent and the beginning in the believer of the hoped-for end give Aquinas’s two readings of Hebrews 11. -/
theorem hebrews_identifies_two_features_of_faith
    {A : Type}
    (beginsHope assentsUnseen firmlyGrounded evidenceOfUnseen : A → Prop)
    (a : A)
    (basis : beginsHope a ∧ assentsUnseen a)
    (endOfFaith : ∀ x, beginsHope x → firmlyGrounded x)
    (intellect : ∀ x, assentsUnseen x → evidenceOfUnseen x) :
    firmlyGrounded a ∧ evidenceOfUnseen a := ⟨endOfFaith a basis.1, intellect a basis.2⟩

/-- II-II.4.2, co.. A habit belongs to the immediate power eliciting its proper act, and assenting to truth belongs immediately to intellect. -/
theorem the_immediate_subject_of_faith_is_the_intellect
    {H P : Type}
    (subjectOf immediatePower : H → P)
    (faith : H)
    (intellect : P)
    (assent : immediatePower faith = intellect)
    (habit : ∀ h, subjectOf h = immediatePower h) :
    subjectOf faith = intellect := (habit faith).trans assent

/-- II-II.4.3, co.. The proper good of charity gives the act of faith its order to the divine end and in that respect its form. -/
theorem charity_forms_faith_through_the_end_of_willing
    {A : Type}
    (fromCharity orderedToDivineEnd formed : A → Prop)
    (a : A)
    (love : fromCharity a)
    (finality : ∀ x, fromCharity x → orderedToDivineEnd x)
    (voluntaryAct : ∀ x, orderedToDivineEnd x → formed x) :
    formed a := voluntaryAct a (finality a love)

/-- II-II.4.4, co.. The same intellectual assent can remain while the charity in the will that forms its use changes. -/
theorem a_change_in_charity_need_not_replace_the_intellectual_habit
    {T H : Type}
    (intellectualHabit : T → H)
    (charity : T → Prop)
    (earlier later : T)
    (sameAssent : intellectualHabit earlier = intellectualHabit later)
    (change : ¬ charity earlier ∧ charity later) :
    earlier ≠ later ∧ intellectualHabit earlier = intellectualHabit later := ⟨fun h => change.1 (h ▸ change.2), sameAssent⟩

/-- II-II.4.5, co.. An act of faith requires both truth in the assenting intellect and a will properly ordering assent. -/
theorem formed_faith_meets_the_conditions_for_a_good_human_act
    {A : Type}
    (trueAssent rightWill perfectAct : A → Prop)
    (act : A)
    (intellect : trueAssent act)
    (charity : rightWill act)
    (twoPowers : ∀ x, trueAssent x → rightWill x → perfectAct x) :
    perfectAct act := twoPowers act intellect charity

/-- II-II.4.6, co.. The First Truth gives faith one formal object across different believers whose habits remain numerically distinct. -/
theorem unity_of_formal_ground_does_not_merge_distinct_bearers
    {H P G : Type}
    (bearer : H → P)
    (ground : H → G)
    (a b : H)
    (firstTruth : G)
    (subjects : bearer a ≠ bearer b)
    (truth : ground a = firstTruth ∧ ground b = firstTruth) :
    a ≠ b ∧ ground a = ground b := ⟨fun eq => subjects (congrArg bearer eq), truth.1.trans truth.2.symm⟩

/-- II-II.4.7, co.. A disposition removing fear can precede assent in one respect while faith remains first by its presentation of the ultimate end. -/
theorem removing_an_obstacle_and_giving_a_principle_are_distinct_kinds_of_priority
    {H : Type}
    (removesObstacle presentsEnd preparatoryPriority intrinsicPriority : H → Prop)
    (courage faith : H)
    (remedy : removesObstacle courage)
    (principle : presentsEnd faith)
    (preparation : ∀ x, removesObstacle x → preparatoryPriority x)
    (finality : ∀ x, presentsEnd x → intrinsicPriority x) :
    preparatoryPriority courage ∧ intrinsicPriority faith := ⟨preparation courage remedy, finality faith principle⟩

/-- II-II.4.8, co.. Faith has the surer source while another kind of knowledge can be more evident to a human knower. -/
theorem certainty_by_source_can_exceed_certainty_to_us
    {H : Type}
    (surerSource moreEvident : H → H → Prop)
    (faith science : H)
    (veracity : surerSource faith science)
    (humanMode : moreEvident science faith)
    (contrast : ∀ x y, moreEvident x y → ¬ moreEvident y x) :
    ¬ (∀ x y, surerSource x y → moreEvident x y) := fun h => contrast science faith humanMode (h faith science veracity)

end Aquinas.FaithAsVirtue
