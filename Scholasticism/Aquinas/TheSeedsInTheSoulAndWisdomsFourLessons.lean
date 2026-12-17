import Scholasticism.Aquinas.MoralVirtueOrigins
import Scholasticism.Aquinas.MoralTheologicalVirtues

namespace Aquinas.TheSeedsInTheSoulAndWisdomsFourLessons

/-- A person may already be directed immediately to God. Other actions
toward created goods can still need a proportionate habit. The distinction
of subject matter is what makes the additional habit nonredundant. -/
theorem immediate_direction_to_god_does_not_supply_all_the_fitting_dispositions_concerning_other_things
    {G H : Type} (p : G) (theological : G → Prop) (corresponds : H → G → Prop) (infused : H → Prop)
    (neededForOther : H → Prop) (given : theological p)
    (fitting : ∀ g, theological g → ∃ h, corresponds h g)
    (origin : ∀ h g, corresponds h g → theological g → infused h)
    (otherWork : ∀ h, corresponds h p → neededForOther h) :
    theological p ∧ ∃ h, corresponds h p ∧ infused h ∧ neededForOther h := by
  obtain ⟨h,cor,gift⟩ := MoralVirtueOrigins.supernatural_principle_calls_for_proportionate_operative_habit
    theological corresponds infused p given fitting origin
  exact ⟨given,h,cor,gift,otherWork _ cor⟩

/-- Being able to produce one moral habit does not make secondary causes
adequate to every habit bearing the same broad name. -/
theorem the_production_of_one_moral_habit_by_practice_does_not_settle_the_source_of_another
    {H : Type} (moral practice higher directGift : H → Prop) (trained received : H)
    (first : moral trained ∧ practice trained) (second : moral received ∧ higher received)
    (scope : ∀ h, higher h → ¬ practice h) (necessary : ∀ h, higher h → directGift h) :
    (moral trained ∧ practice trained) ∧ (moral received ∧ directGift received ∧ ¬ practice received) ∧
    ¬ (∀ h, moral h → practice h) :=
  ⟨first,⟨second.1,necessary _ second.2,scope _ second.2⟩,fun all => scope _ second.2 (all _ second.1)⟩

/-- Wisdom's list identifies four things taught. The manner in which the
learner receives the corresponding habit is an additional premise. -/
theorem wisdoms_teaching_of_four_virtues_requires_a_further_premise_to_establish_infusion
    {V : Type} (teaches infused : V → Prop) (temperance justice prudence courage : V)
    (lesson : teaches temperance ∧ teaches justice ∧ teaches prudence ∧ teaches courage)
    (infusion : ∀ v, teaches v → infused v) :
    infused temperance ∧ infused justice ∧ infused prudence ∧ infused courage :=
  ⟨infusion _ lesson.1,infusion _ lesson.2.1,infusion _ lesson.2.2.1,infusion _ lesson.2.2.2⟩

/-- A witness model for the last reply. Adequate natural seeds at a natural
end and a required addition at a supernatural end can be true together.
Replacing the latter end by the former introduces an extra claim. -/
theorem the_two_readings_of_the_end_in_the_last_reply_have_different_consequences_for_natural_seeds
    {E : Type} (within seedEnough additionRequired : E → Prop) (ordinary higher : E)
    (own : within ordinary ∧ seedEnough ordinary) (above : ¬ within higher)
    (bounded : ∀ e, seedEnough e → within e)
    (need : ∀ e, ¬ seedEnough e → additionRequired e)
    (adequate : ∀ e, seedEnough e → ¬ additionRequired e) :
    (¬ seedEnough higher ∧ additionRequired higher) ∧ (seedEnough ordinary ∧ ¬ additionRequired ordinary) ∧
    ordinary ≠ higher := by
  have fallsShort := fun enough => above (bounded higher enough)
  exact ⟨⟨fallsShort,need _ fallsShort⟩,⟨own.2,adequate _ own.2⟩,fun eq => above (eq ▸ own.1)⟩

/-- Natural and supernatural direction are claims of different scope. The
supernatural end may receive a principle that is neither a duplication of
the ordinary seeds nor attributable to them. -/
theorem an_operative_principle_added_for_a_higher_end_is_distinct_from_a_natural_seed
    {P E : Type} (natural : P → Prop) (directs : P → E → Prop) (within : E → Prop) (e : E) (seed : P)
    (initial : natural seed) (above : ¬ within e) (bound : ∀ p g, natural p → directs p g → within g)
    (provided : ∃ p, directs p e) :
    ∃ p, directs p e ∧ ¬ natural p ∧ seed ≠ p := by
  obtain ⟨p,role,added⟩ := MoralTheologicalVirtues.supernatural_end_requires_a_superadded_principle
    natural directs within e above bound provided
  exact ⟨p,role,added,fun eq => added (eq ▸ initial)⟩

end Aquinas.TheSeedsInTheSoulAndWisdomsFourLessons
