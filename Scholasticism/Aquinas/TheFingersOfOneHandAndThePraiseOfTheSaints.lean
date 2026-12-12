import Scholasticism.Aquinas.TheArchersTargetAndTheMeasureOfGrace
import Scholasticism.Lombard.VirtuesAndLaw

namespace Aquinas.TheFingersOfOneHandAndThePraiseOfTheSaints

/-- I-II.66.2 co. The one measure of growth illustrated by the fingers of
one hand is compatible with a standing inequality of their lengths. -/
theorem the_fingers_of_a_hand_may_keep_their_ratio_as_the_hand_grows :
    ∃ short long factor : Nat, short < long ∧ 1 < factor ∧
      short * (factor * long) = long * (factor * short) ∧ factor * short < factor * long := by
  obtain ⟨a,b,k,_,initial,increase,ratio,final⟩ :=
    TheArchersTargetAndTheMeasureOfGrace.proportional_growth_need_not_make_the_magnitudes_equal
  exact ⟨a,b,k,initial,increase,ratio,final⟩

/-- I-II.66.2 s.c. and co. On Augustine's account, equal courage as a
virtue includes equality of the prudence with which that courage acts.
A difference in this constitutive condition defeats the proposed equality. -/
theorem augustines_comparison_of_courage_tests_the_prudence_in_it
    {P : Type} (courage : P → Nat) (prudenceInCourage : P → Nat)
    (complete : ∀ p q, courage p = courage q → prudenceInCourage p = prudenceInCourage q)
    (p q : P) (wiser : prudenceInCourage p < prudenceInCourage q) :
    courage p ≠ courage q :=
  fun equal => Nat.ne_of_lt wiser (complete p q equal)

/-- I-II.66.2 co. In the account assigning the virtues distinct matters,
right reason gives them one formal measure while practice, nature or a gift
of grace may dispose the same person unequally to their particular acts. -/
theorem a_common_rule_of_right_reason_allows_a_saint_to_excel_in_a_particular_act
    {V R : Type} (ruleOf : V → R) (facility : V → Nat) (first second : V) (prudent : R)
    (standard : ∀ v, ruleOf v = prudent) (preference : facility first < facility second) :
    (ruleOf first = ruleOf second ∧ facility first ≠ facility second) ∧
    ¬ (∀ x y, ruleOf x = ruleOf y → facility x = facility y) := by
  have contrast := MoralVirtueComparisons.common_prudence_does_not_equalize_facility
    ruleOf facility first second prudent (standard first) (standard second) (Nat.ne_of_lt preference)
  exact ⟨contrast, Lombard.equal_habits_can_be_distinguished_in_their_outward_exercise
    first second ruleOf facility contrast.1 contrast.2⟩

/-- I-II.66.2 arg. 1 and ad 1. The gratuitously given gift can be proper
to a recipient while the moral perfections formally measured by sanctifying
grace remain connected. Hence particularity alone does not decide which
sort of gift Paul has in view. -/
theorem a_particular_gift_is_consistent_with_every_virtue_following_a_common_measure :
    ∃ (particular : Bool → Prop) (formal : Bool → Bool → Nat),
      particular true ∧ ¬ particular false ∧
      (∀ p a b, formal p a = formal p b) ∧ (∀ v, formal false v < formal true v) := by
  exact ⟨(· = true),(fun p _ => if p then 2 else 1), rfl, Bool.noConfusion,
    fun _ _ _ => rfl, fun _ => (by decide : (1 : Nat) < 2)⟩

/-- I-II.66.2 arg. 2 and ad 2–3. Praise may follow relative facility of
acting. Two saints can accordingly receive different praise while all
their virtues are governed by equally good judgment. -/
theorem distinct_virtues_may_be_especially_praised_in_two_saints_with_the_same_formal_measure :
    ∃ (ease : Bool → Bool → Nat) (judgment : Bool → Nat),
      ease true false < ease true true ∧ ease false true < ease false false ∧
        judgment true = judgment false := by
  exact ⟨(fun p v => if p = v then 2 else 1),(fun _ => 1),by decide⟩

/-- I-II.66.2 co. The acknowledged preeminence of charity in its species
can coexist with proportional growth in the subject holding all three. -/
theorem the_rank_of_charity_in_kind_and_proportional_growth_answer_different_questions
    {V : Type} (rank : V → Nat) (charity faith hope : V) (scale : Nat)
    (faithBelow : rank faith < rank charity) (hopeBelow : rank hope < rank charity)
    (positive : 0 < scale) :
    scale * rank faith < scale * rank charity ∧ scale * rank hope < scale * rank charity :=
  ⟨Nat.mul_lt_mul_of_pos_left faithBelow positive, Nat.mul_lt_mul_of_pos_left hopeBelow positive⟩

/-- I-II.66.2 co. In the four-condition account the coordinates are
discretion, rectitude, firmness and moderation, in that order. -/
theorem equal_firmness_can_accompany_unequal_courage_when_discretion_is_constitutive
    (less more rectitude firmness moderation : Nat) (distinction : less < more) :
    let first := (less, rectitude, firmness, moderation)
    let second := (more, rectitude, firmness, moderation)
    first.2 = second.2 ∧ first ≠ second := by
  refine ⟨rfl, fun equal => ?_⟩
  exact Nat.ne_of_lt distinction (congrArg Prod.fst equal)

end Aquinas.TheFingersOfOneHandAndThePraiseOfTheSaints
