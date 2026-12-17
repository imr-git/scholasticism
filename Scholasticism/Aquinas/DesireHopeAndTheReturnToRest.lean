import Scholasticism.Aquinas.MoralPassionOrder

namespace Aquinas.DesireHopeAndTheReturnToRest

open Aquinas.MoralPassions Aquinas.MoralPassionOrder

/-- I-II.25.1 arg. 1, s.c., ad 1. Hard goods form a restriction of
the range of goods. Being good considered without restriction is
compatible with its being arduous, and an easy good separates the ranges. -/
theorem the_range_of_simple_good_includes_arduous_goods_and_can_exceed_their_range
    {Object : Type} (good arduous : Object → Prop) (prize easy : Object)
    (worth : good prize) (hard : arduous prize) (worthwhile : good easy) (accessible : ¬ arduous easy) :
    (∀ x, good x ∧ arduous x → good x) ∧ (∃ x, good x ∧ arduous x) ∧
    ¬ (∀ x, good x → arduous x) ∧ ¬ (∀ x, good x → ¬ arduous x) :=
  ⟨fun _ h => h.1, ⟨prize, worth, hard⟩,
   fun all => accessible (all easy worthwhile), fun all => all prize worth hard⟩

/-- I-II.25.1 co. Keep the order of attaining the hoped-for object and
the priority of the intended end in different relations. -/
theorem the_joy_intended_first_can_follow_hope_in_the_order_of_execution :
    (stage .desire < stage .joy) ∧ (∃ intention : Passion → Nat,
      intention .joy < intention .hope ∧ stage .hope < stage .joy) := by
  have h := hope_between_desire_and_joy
  exact ⟨Nat.lt_trans h.1 h.2, fun p => match p with | .joy => 0 | _ => 1, by decide, h.2⟩

/-- I-II.25.1 co. Sorrow following a realized fear can itself be the
motive for anger at injury. The abstract rank used for the sequence of
attainment cannot order every event of this second history. -/
theorem sorrow_can_follow_fear_and_precede_anger_in_the_same_course_of_events :
    ∃ occurrence : Passion → Nat,
      occurrence .fear < occurrence .sorrow ∧ occurrence .sorrow < occurrence .anger ∧
      occurrence .anger < occurrence .joy ∧ ¬ (stage .sorrow < stage .anger) := by
  let occurrence : Passion → Nat := fun p => match p with
    | .fear => 0 | .sorrow => 1 | .anger => 2 | .joy => 3 | _ => 0
  exact ⟨occurrence, by decide, by decide, by decide, by decide⟩

/-- I-II.25.1 arg. 2, ad 2. Removing an obstacle enables possession but
presupposes the desire whose possession was blocked. The remover's
priority to enjoyment does not make it prior to that desire. -/
theorem removing_what_blocks_enjoyment_can_come_after_the_desire_it_serves
    (desiring clearing resting : Nat) (already : desiring < clearing)
    (opensWay : clearing < resting) :
    clearing < resting ∧ desiring < resting ∧ ¬ clearing < desiring :=
  ⟨opensWay, Nat.lt_trans already opensWay, Nat.lt_asymm already⟩

end Aquinas.DesireHopeAndTheReturnToRest
