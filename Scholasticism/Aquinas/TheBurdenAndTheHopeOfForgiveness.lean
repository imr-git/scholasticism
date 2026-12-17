import Scholasticism.Aquinas.MoralSorrowEffects
import Scholasticism.Aquinas.WhatTheFourKindsOfSorrowDistinguish

namespace Aquinas.TheBurdenAndTheHopeOfForgiveness

/-- A load impedes the movement proper to a body. In the
application, the evil prevents present enjoyment of a desired good.
The further movement toward a remedy can nevertheless remain. -/
theorem loss_of_present_enjoyment_can_burden_appetite_while_room_for_a_remedy_remains
    {P G : Type} (p : P) (good : G) (wants presentObstacle enjoys : P → G → Prop)
    (hopes seeksRelief : P → Prop) (love : wants p good) (evil : presentObstacle p good)
    (privation : ∀ x g, presentObstacle x g → ¬ enjoys x g) (hope : hopes p)
    (remedy : ∀ x g, wants x g → presentObstacle x g → hopes x → seeksRelief x) :
    ((wants p good ∧ ¬ enjoys p good) ∧ seeksRelief p) ∧
      ¬ (∀ x g, wants x g → ¬ enjoys x g → ¬ seeksRelief x) := by
  have loss := privation p good evil
  have pursuit := remedy p good love evil hope
  exact ⟨⟨⟨love,loss⟩,pursuit⟩, fun all => all p good love loss pursuit⟩

/-- The threshold in the respondeo concerns a hope of escape.
Only the stronger hypothesis excludes the inward pursuit of relief. -/
theorem the_availability_of_hope_distinguishes_two_responses_to_a_present_burden
    {P : Type} (a b : P) (burdened hopes overwhelmed seeks : P → Prop)
    (first : burdened a ∧ hopes a) (second : burdened b ∧ overwhelmed b)
    (motive : ∀ x, burdened x → hopes x → seeks x)
    (extinguishes : ∀ x, overwhelmed x → ¬ hopes x) (requiresHope : ∀ x, seeks x → hopes x) :
    (burdened a ∧ seeks a) ∧ (burdened b ∧ ¬ seeks b) := by
  have stopped := MoralSorrowEffects.grief_without_hope_can_suppress_response
    overwhelmed hopes seeks b second.2 extinguishes requiresHope
  exact ⟨⟨first.1,motive a first.1 first.2⟩,⟨second.1,stopped⟩⟩

/-- The fourfold classification supplies the further distinction
between inward loss of refuge and the occasional arrest of an outward
act. Loss of voice is a test case for the latter in I-II.35.8. -/
theorem an_inwardly_overwhelmed_person_need_not_lose_all_outward_expression
    {P : Type} (speaking silent : P) (noRefuge seeks immobile speaks burdened : P → Prop)
    (distress : noRefuge speaking ∧ noRefuge silent) (block : ∀ p, noRefuge p → ¬ seeks p)
    (stillness : immobile silent) (voice : ∀ p, immobile p → ¬ speaks p)
    (canSpeak : speaks speaking) (weight : ∀ p, noRefuge p → burdened p) :
    (burdened speaking ∧ speaks speaking ∧ ¬ seeks speaking) ∧
    (burdened silent ∧ ¬ speaks silent) ∧ ¬ (∀ p, noRefuge p → immobile p) := by
  have profiles := WhatTheFourKindsOfSorrowDistinguish.failure_to_see_a_refuge_and_the_further_loss_of_outward_action_are_distinct_effects
    speaking silent noRefuge seeks immobile speaks distress block stillness voice canSpeak
  exact ⟨⟨weight speaking distress.1, profiles.1.2, profiles.1.1⟩,
    ⟨weight silent distress.2, profiles.2.1.2⟩,profiles.2.2⟩

/-- Paul describes an earnest activity arising in those who grieve
according to God. Aquinas adds the intermediate premise of hope of
forgiveness. The good grieved for can still be lacking now. -/
theorem hope_of_remission_can_explain_earnest_action_while_a_penitent_is_burdened
    {P : Type} (p : P) (regretsFault lacksReconciliation hopesForgiveness takesCare raised burdened : P → Prop)
    (sorrow : regretsFault p ∧ lacksReconciliation p) (hope : hopesForgiveness p)
    (penitence : ∀ x, regretsFault x → hopesForgiveness x → takesCare x)
    (activity : ∀ x, takesCare x → raised x)
    (weight : ∀ x, regretsFault x → lacksReconciliation x → burdened x) :
    (burdened p ∧ raised p ∧ takesCare p) ∧ ¬ (∀ x, burdened x → ¬ raised x) := by
  have work := penitence p sorrow.1 hope
  have response := activity p work
  have burden := weight p sorrow.1 sorrow.2
  exact ⟨⟨burden,response,work⟩,fun all => all p burden response⟩

/-- A weight pressing from above and a thing swallowed inside another
give different spatial pictures. The common restriction of appetite
allows both descriptions to apply to the selfsame grief. -/
theorem different_spatial_images_can_apply_to_one_loss_of_freedom_of_movement
    {B P : Type} (load swallowed : B) (pressed enclosed : B → Prop)
    (p : P) (overcomes noRefuge hindered weighedDown absorbed : P → Prop)
    (images : (pressed load ∧ ¬ enclosed load) ∧ (enclosed swallowed ∧ ¬ pressed swallowed))
    (overwhelmed : overcomes p) (despair : ∀ x, overcomes x → noRefuge x)
    (closure : ∀ x, noRefuge x → hindered x) (weight : ∀ x, hindered x → weighedDown x)
    (engulfs : ∀ x, overcomes x → noRefuge x → absorbed x) :
    (¬ (∀ b, pressed b → enclosed b) ∧ ¬ (∀ b, enclosed b → pressed b)) ∧
      (weighedDown p ∧ absorbed p) := by
  have shut := despair p overwhelmed
  exact ⟨⟨fun all => images.1.2 (all load images.1.1),fun all => images.2.2 (all swallowed images.2.1)⟩,
    ⟨weight p (closure p shut),engulfs p overwhelmed shut⟩⟩

/-- Constriction and weight are compared through the motion they
impede. No literal contraction or spatial diminution of the soul
is required. -/
theorem restricted_outward_pursuit_can_explain_both_weight_and_constriction
    {P : Type} (p : P) (burdened movesFreely withdraws constricted physicallySmaller : P → Prop)
    (weight : burdened p) (impedes : ∀ x, burdened x → ¬ movesFreely x)
    (retreat : ∀ x, ¬ movesFreely x → withdraws x) (narrow : ∀ x, withdraws x → constricted x)
    (sameSize : ¬ physicallySmaller p) :
    (¬ movesFreely p ∧ constricted p) ∧ ¬ (∀ x, constricted x → physicallySmaller x) := by
  have blocked := impedes p weight
  have closes := narrow p (retreat p blocked)
  exact ⟨⟨blocked,closes⟩,fun all => sameSize (all p closes)⟩

end Aquinas.TheBurdenAndTheHopeOfForgiveness
