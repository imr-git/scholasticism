import Scholasticism.Aquinas.BodyAndPleasure

namespace Aquinas.HealthWisdomAndTheMemoryOfPleasure

/-- I–II.2.5 arg. 1 and ad 1, 2.6 co. Sirach compares health with material resources. Wisdom 7:10 supplies a further comparison. The common measure of preference and its transitivity are interpretive premises. -/
theorem the_comparisons_in_sirach_and_wisdom_exclude_health_as_the_greatest_good
    {G : Type} (gold health wisdom : G) (preferred : G → G → Prop)
    (sirach : preferred health gold) (wisdomText : preferred wisdom health)
    (trans : ∀ x y z, preferred x y → preferred y z → preferred x z)
    (wealth : G → Prop)
    (healthAboveRiches : ∀ g, wealth g → preferred health g)
    (strict : ∀ x, ¬ preferred x x) :
    preferred wisdom gold ∧ (∀ g, wealth g → preferred health g) ∧
      ¬ wealth wisdom ∧ ¬ (∀ g, ¬ preferred g health) := by
  obtain ⟨aboveGold, exceedsHealth⟩ :=
    Aquinas.BodyAndPleasure.health_can_outrank_wealth_and_still_have_a_superior_good
      gold health wisdom preferred sirach wisdomText trans
  have outside : ¬ wealth wisdom := fun hw =>
    strict wisdom (trans _ _ _ wisdomText (healthAboveRiches _ hw))
  exact ⟨aboveGold, healthAboveRiches, outside, exceedsHealth⟩

/-- I–II.2.6 s.c. Boethius III prose 7.3–4 invites recollection of the outcome, then tests sufficiency against an animal. The two times can be distinct even when the memory and subsequent regret belong to one subject. -/
theorem a_remembered_pleasure_can_end_in_regret_without_regret_during_its_enjoyment
    (enjoyment outcome : Nat) (later : enjoyment < outcome) :
    ∃ (enjoys regrets remembers : Nat → Prop),
      enjoys enjoyment ∧ remembers outcome ∧ regrets outcome ∧
      (∀ t, remembers t → ∃ s, s < t ∧ enjoys s) ∧
      ¬ (∃ t, enjoys t ∧ regrets t) := by
  refine ⟨fun t => t = enjoyment, fun t => t = outcome, fun t => t = outcome,
    rfl, rfl, rfl, ?_, ?_⟩
  · intro t ht
    subst t
    exact ⟨enjoyment, later, rfl⟩
  · rintro ⟨t, h₁, h₂⟩
    exact Nat.ne_of_lt later (h₁.symm.trans h₂)

end Aquinas.HealthWisdomAndTheMemoryOfPleasure
