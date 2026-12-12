import Scholasticism.Aquinas.MoralLoveEffects

namespace Aquinas.TheBelovedPresentAndAbsent

open Aquinas.MoralPassions Aquinas.MoralPassionOrder

/-- I-II.25.2 co., arg. 3, ad 3. An anticipated pleasure can explain why
one loves this good even though realized pleasure follows love and desire. -/
theorem enjoyment_as_intended_can_precede_love_while_realized_joy_follows_desire :
    (stage .love < stage .desire ∧ stage .desire < stage .joy) ∧
    ∃ intention : Passion → Nat, intention .joy < intention .love ∧ stage .love < stage .joy := by
  have order := love_desire_enjoyment
  exact ⟨order, fun p => match p with | .joy => 0 | _ => 1, by decide, Nat.lt_trans order.1 order.2⟩

/-- I-II.25.2 arg. 2, ad 2. One can already be united in affection to
a friend who is absent. Desire aims at further, actual presence. -/
theorem an_existing_bond_of_love_can_ground_the_search_for_an_absent_friend
    {P : Type} (loves bond absent desires seeks present : P → P → Prop) (p q : P)
    (love : loves p q) (away : absent p q) (affection : ∀ x y, loves x y → bond x y)
    (inclination : ∀ x y, bond x y → absent x y → desires x y)
    (pursuit : ∀ x y, desires x y → seeks x y)
    (absence : ∀ x y, absent x y → ¬ present x y) :
    (bond p q ∧ seeks p q) ∧ ¬ present p q ∧ ¬ (∀ x y, bond x y → present x y) := by
  have joined := Aquinas.MoralLoveEffects.affective_union_and_sought_presence
    loves bond absent desires seeks p q love away affection inclination pursuit
  exact ⟨joined, absence p q away, fun all => absence p q away (all p q joined.1)⟩

/-- I-II.25.2 arg. 1, ad 1. Desire can be the more readily perceived
effect from which the faculty is named while love retains causal priority.
Acquisition and recognition order the same pair in opposite directions. -/
theorem a_faculty_can_be_named_from_the_more_obvious_effect_of_love :
    ∃ (recognition origin : Bool → Nat),
      recognition true < recognition false ∧ origin false < origin true ∧
      ¬ (∀ x y, recognition x < recognition y → origin x < origin y) := by
  let recognition : Bool → Nat := fun desire => if desire then 0 else 1
  let origin : Bool → Nat := fun desire => if desire then 1 else 0
  have observed : recognition true < recognition false := by
    change 0 < (1 : Nat)
    decide
  have causes : origin false < origin true := by
    change 0 < (1 : Nat)
    decide
  exact ⟨recognition, origin, observed, causes, fun all => Nat.lt_asymm causes (all true false observed)⟩

/-- I-II.25.2 s.c., co. Rejection of the opposing evil depends on a
good sought. The dependency is pairwise. It need not order an aversion
after all pursuits of entirely different goods. -/
theorem aversion_can_presuppose_a_particular_good_without_presupposing_every_good
    {Aim : Type} (pursues : Aim → Prop) (opposes : Aim → Aim → Prop) (avoids : Aim → Prop)
    (evil good other : Aim) (aversion : avoids evil) (opposition : opposes evil good)
    (privation : ∀ e g, avoids e → opposes e g → pursues g) (unrelated : ¬ pursues other) :
    pursues good ∧ (∃ g, opposes evil g ∧ pursues g) ∧ ¬ (∀ g, avoids evil → pursues g) := by
  have aim := privation evil good aversion opposition
  exact ⟨aim, ⟨good, opposition, aim⟩, fun all => unrelated (all other aversion)⟩

end Aquinas.TheBelovedPresentAndAbsent
