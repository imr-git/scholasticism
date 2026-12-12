import Scholasticism.Aquinas.MoralHatred
import Scholasticism.Aquinas.ActionForAnEnd

namespace Aquinas.TheEndOfTheActAndItsNearerCause

/-- I-II.28.6 arg. 1, co., ad 1. An agent can choose an action for an
end under a mistake about a circumstance. A real loved end does not
validate that belief or require an outbreak of sensitive passion. -/
theorem a_chosen_action_under_an_erroneous_belief_can_still_have_a_loved_end
    {P A G : Type} (person : P) (act : A) (acts chooses stirred : P → A → Prop)
    (forEnd : P → A → G → Prop) (loves : P → G → Prop) (believes obtains : A → Prop)
    (choice : chooses person act) (performed : ∀ p a, chooses p a → acts p a)
    (calm : ¬ stirred person act) (mistake : believes act ∧ ¬ obtains act)
    (purpose : ∀ p a, acts p a → ∃ g, forEnd p a g)
    (attractive : ∀ p a g, forEnd p a g → loves p g) :
    (∃ g, forEnd person act g ∧ loves person g) ∧ ¬ stirred person act ∧
    ¬ (∀ a, believes a → obtains a) := by
  have goal := Aquinas.MoralLoveEffects.all_agency_has_a_loved_end acts forEnd loves person act
    (performed person act choice) purpose attractive
  exact ⟨goal, calm, fun always => mistake.2 (always act mistake.1)⟩

/-- I-II.28.6 s.c., co., ad 1. Direction to an end, including the
natural inclination called love in this article, does not introduce a
judgment about the end in the agent being directed. -/
theorem natural_love_of_an_end_can_be_present_without_apprehension_of_the_end_by_the_directed_agent
    {P G : Type} (director directed : P) (g : G)
    (orders : P → P → G → Prop) (aims knows naturalLove : P → G → Prop)
    (command : orders director directed g) (realized : ∀ a b x, orders a b x → aims b x)
    (noKnowledge : ¬ knows directed g) (inclination : ∀ x, aims directed x → naturalLove directed x) :
    (aims directed g ∧ naturalLove directed g) ∧ ¬ (∀ a x, naturalLove a x → knows a x) := by
  have result := Aquinas.ActionForAnEnd.receiving_direction_to_an_end_can_leave_the_directors_end_unknown
    director directed g orders aims knows command realized noKnowledge
  have love := inclination g result.1
  exact ⟨⟨result.1, love⟩, fun all => noKnowledge (all directed g love)⟩

/-- I-II.28.6 arg. 2, ad 2. Keep a loved good fixed while its possession
changes. Desire can then be the nearer cause of seeking, and enjoyment
the nearer cause of resting. Sharing a first cause does not fix the action. -/
theorem one_persisting_love_can_move_through_desire_to_pursuit_and_through_joy_to_rest
    (loves has desires rejoices seeks rests : Bool → Prop) (steady : ∀ t, loves t)
    (absent : ¬ has false) (obtained : has true)
    (lack : ∀ t, loves t → ¬ has t → desires t) (presence : ∀ t, loves t → has t → rejoices t)
    (pursuit : ∀ t, desires t → seeks t) (repose : ∀ t, rejoices t → rests t)
    (opposed : ∀ t, rests t → ¬ seeks t) :
    (desires false ∧ seeks false) ∧ (rejoices true ∧ rests true) ∧
    ¬ (∀ t, loves t → seeks t) := by
  have want := lack false (steady false) absent
  have joy := presence true (steady true) obtained
  have rest := repose true joy
  exact ⟨⟨want, pursuit false want⟩, ⟨joy, rest⟩, fun all => opposed true rest (all true (steady true))⟩

/-- I-II.28.6 arg. 3, ad 3. An act of avoiding a hated obstacle can
proceed from love of the good that the obstacle threatens. The premises
exclude identifying the obstacle with that good. -/
theorem the_avoidance_of_a_hated_obstacle_can_be_traced_to_love_of_a_different_good
    {P G : Type} (person : P) (bad : G) (hates loves fitting avoids : P → G → Prop)
    (obstructs : G → G → Prop) (repels : ∀ p x, hates p x → ∃ g, obstructs x g ∧ fitting p g)
    (affection : ∀ p g, fitting p g → loves p g) (hatred : hates person bad)
    (avoidance : ∀ p x, hates p x → avoids p x) (separate : ∀ g, ¬ obstructs g g) :
    avoids person bad ∧ ∃ g, loves person g ∧ obstructs bad g ∧ bad ≠ g := by
  obtain ⟨g, love, blocked⟩ := Aquinas.MoralHatred.hatred_presupposes_a_loved_good
    hates loves fitting obstructs person bad repels affection hatred
  exact ⟨avoidance person bad hatred, g, love, blocked, fun same => separate g (same ▸ blocked)⟩

end Aquinas.TheEndOfTheActAndItsNearerCause
