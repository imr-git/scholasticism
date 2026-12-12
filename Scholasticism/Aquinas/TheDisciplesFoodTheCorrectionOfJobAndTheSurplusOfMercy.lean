import Scholasticism.Aquinas.MoralGifts

namespace Aquinas.TheDisciplesFoodTheCorrectionOfJobAndTheSurplusOfMercy

/-- I-II.69.1 ad 1. The higher place of a gift among perfections supplies the ranking of the two teachings. A further pedagogical premise is needed to infer a fitting audience from that rank. -/
theorem ranking_gifts_above_cardinal_virtues_does_not_by_itself_assign_a_sermon_to_an_audience
    {H P : Type} (unites receptive rational : H → Prop) (higher : H → H → Prop)
    (faith gift cardinal : H) (student : P) (advanced : P → Prop) (fits : H → P → Prop)
    (u : unites faith) (d : receptive gift) (r : rational cardinal)
    (governs : ∀ x y, unites x → receptive y → higher x y)
    (elevates : ∀ x y, receptive x → rational y → higher x y)
    (formation : advanced student) (pedagogy : ∀ h, higher h cardinal → advanced student → fits h student) :
    (advanced student ∧ fits gift student) ∧
      (∃ alternate : H → P → Prop, higher gift cardinal ∧ ¬ alternate gift student) := by
  have rank := MoralGifts.gifts_are_intermediate_in_two_comparisons
    unites receptive rational higher faith gift cardinal u d r governs elevates
  exact ⟨⟨formation, pedagogy gift rank.2 formation⟩, fun _ _ => False, rank.2, id⟩

/-- I-II.69.2 ad 3. John 4:34 describes Christ's mission as food. Its application to a disciple requires a premise of imitation, while the bodily question raised by the disciples in verse 33 concerns another object. -/
theorem doing_the_will_of_the_sender_can_satisfy_a_disciple_still_in_need_of_bread
    {P : Type} (obeys spirituallyFed needsBread : P → Prop) (christ disciple : P)
    (saying : spirituallyFed christ ∧ obeys christ) (work : obeys disciple)
    (imitation : ∀ x, obeys x → spirituallyFed x) (hunger : needsBread disciple) :
    (spirituallyFed disciple ∧ needsBread disciple) ∧
    ¬ (∀ x, spirituallyFed x → ¬ needsBread x) ∧ (spirituallyFed christ ∧ obeys christ) := by
  have meal := imitation _ work
  exact ⟨⟨meal, hunger⟩, fun all => all _ meal hunger, saying⟩

/-- I-II.69.3 arg. 4 and ad 4. Job 5:17 blesses a person corrected by God. Assigning that saying to mourning presupposes how a recipient responds; the proposed interpretation need not cover every person who mourns in the reverse direction. -/
theorem receiving_correction_can_be_read_under_mourning_without_making_all_sorrow_a_divine_rebuke
    {P : Type} (corrected accepts grieves : P → Prop) (learner mourner : P)
    (rebuke : corrected learner) (welcome : accepts learner)
    (effect : ∀ p, corrected p → accepts p → grieves p)
    (loss : grieves mourner ∧ ¬ corrected mourner) :
    (corrected learner ∧ grieves learner) ∧ ¬ (∀ p, grieves p → corrected p) ∧ learner ≠ mourner := by
  exact ⟨⟨rebuke, effect _ rebuke welcome⟩, fun all => loss.2 (all _ loss.1),
    fun eq => loss.2 (eq ▸ rebuke)⟩

/-- I-II.69.3 ad 6. Being poor, hungry, weeping and hated for the Son of Man furnishes four distinct counterinstances to four proposed requirements for the corresponding blessings. Hatred from another cause is outside the fourth premise. -/
theorem the_distinct_qualifications_of_lukes_four_promises_refute_four_temporal_requirements
    {P : Type} (saysBlessed wealth fed cheerful favored : P → Prop)
    (poor hungry mourning persecuted : P)
    (a : saysBlessed poor ∧ ¬ wealth poor) (b : saysBlessed hungry ∧ ¬ fed hungry)
    (c : saysBlessed mourning ∧ ¬ cheerful mourning) (hatedForSon : P → Prop)
    (d : hatedForSon persecuted ∧ ¬ favored persecuted)
    (promise : ∀ p, hatedForSon p → saysBlessed p) :
    (¬ (∀ p, saysBlessed p → wealth p) ∧ ¬ (∀ p, saysBlessed p → fed p)) ∧
    (¬ (∀ p, saysBlessed p → cheerful p) ∧ ¬ (∀ p, saysBlessed p → favored p)) :=
  ⟨⟨fun w => a.2 (w _ a.1), fun w => b.2 (w _ b.1)⟩,
   ⟨fun w => c.2 (w _ c.1), fun w => d.2 (w _ (promise _ d.1))⟩⟩

/-- I-II.69.4 ad 3. Satisfaction of desire and exceeding the measure of merit are independent descriptions. Bare sufficiency does not itself imply a surplus under either description. -/
theorem a_gift_may_exceed_what_was_merited_or_anticipated_even_where_desire_is_satisfied : (∃ deserved wanted received : Nat,
      wanted = received ∧ deserved < received) ∧
    (∃ deserved wanted received : Nat,
      deserved = received ∧ wanted < received) ∧
    ¬ (∀ deserved wanted received : Nat, wanted ≤ received →
      deserved < received ∨ wanted < received) := by
  refine ⟨⟨1, 2, 2, rfl, by decide⟩, ⟨2, 1, 2, rfl, by decide⟩, ?_⟩
  intro all
  exact (all 1 1 1 (Nat.le_refl 1)).elim (Nat.lt_irrefl 1) (Nat.lt_irrefl 1)

end Aquinas.TheDisciplesFoodTheCorrectionOfJobAndTheSurplusOfMercy
