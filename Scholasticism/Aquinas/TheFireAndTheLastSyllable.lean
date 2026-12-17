import Scholasticism.Aquinas.MoralDelightCauses
import Scholasticism.Aquinas.TheUseOfAThingAlreadyMade

namespace Aquinas.TheFireAndTheLastSyllable

/-- I-II.32.2 co. A single fire can suit a cold person and cease to
suit someone already hot. The recipient's condition matters even with
the received object held fixed. -/
theorem the_same_fire_need_not_suit_its_recipient_in_both_seasons :
    ∃ (fire : Bool → Nat) (warmingFits : Bool → Prop),
      fire false = fire true ∧ warmingFits false ∧ ¬ warmingFits true ∧
      ¬ ∃ rule : Nat → Prop, ∀ t, warmingFits t ↔ rule (fire t) := by
  refine ⟨fun _ => 1, fun t => t = false, rfl, rfl, by decide, ?_⟩
  rintro ⟨rule,h⟩
  exact Bool.noConfusion ((h true).mpr ((h false).mp rfl))

/-- I-II.32.2 co., ad 2. Continuation increases the effect on the
recipient. Welcome removal after excess is compatible with the same
source having been welcome at first. -/
theorem accumulated_heat_can_make_leaving_a_fire_fitting_after_approach_was_welcome
    {P G : Type} (p : P) (fire : G) (threshold before after : Nat)
    (excess restores welcomes : P → G → Prop) (initiallyFits : before ≤ threshold)
    (later : threshold < after) (criterion : threshold < after → excess p fire)
    (measure : ∀ x y, excess x y → restores x y) (fitting : ∀ x y, restores x y → welcomes x y) :
    before < after ∧ ¬ threshold < before ∧ welcomes p fire := by
  exact ⟨Nat.lt_of_le_of_lt initiallyFits later, Nat.not_lt_of_ge initiallyFits,
    Aquinas.MoralDelightCauses.change_can_restore_due_measure
      excess restores welcomes p fire (criterion later) measure fitting⟩

/-- I-II.32.2 arg. 1, co., ad 1. Hearing a word in due order is
presently attainable only if the first syllable gives way. The prefix
is already heard though the whole has not been heard yet. -/
theorem keeping_the_first_syllable_sounding_cannot_deliver_the_two_syllable_word
    {S : Type} (first last : S) (different : first ≠ last) :
    [first].length < [first,last].length ∧
    [first] ++ [last] = [first,last] ∧ [first,first] ≠ [first,last] := by
  refine ⟨by change 1 < 2; decide, rfl, ?_⟩
  intro h
  exact different (List.cons.inj (List.cons.inj h).2).1

/-- I-II.32.2 arg. 2 and 3, ad 2 and 3. An activity made fitting by
habit may remain so at its normal dose. An interruption after excessive
continuation can preserve the very standard that made repetition welcome. -/
theorem an_ordinary_practice_and_a_break_after_excess_can_serve_the_same_measure
    (limit normal continued : Nat) (fits tiring welcomeBreak habitual : Nat → Prop)
    (usedToIt : habitual normal) (within : normal ≤ limit) (above : limit < continued)
    (scope : ∀ n, fits n ↔ n ≤ limit) (load : ∀ n, limit < n → tiring n)
    (release : ∀ n, tiring n → welcomeBreak n) :
    (habitual normal ∧ fits normal) ∧ (¬ fits continued ∧ welcomeBreak continued) ∧ normal ≠ continued := by
  have h := Aquinas.TheUseOfAThingAlreadyMade.exceeding_the_measure_of_work_can_make_its_cessation_welcome
    limit normal continued fits tiring welcomeBreak within above scope load release
  exact ⟨⟨usedToIt,h.1⟩, ⟨h.2.1,h.2.2.2.1⟩, h.2.2.2.2⟩

/-- I-II.32.2 s.c., co. The authority distinguishes eternal joy in God
from the creature's alternating experience. Aquinas's limiting case
excludes the three specific ways a transition could help. -/
theorem a_good_seen_whole_without_excess_by_an_unchanging_subject_needs_no_transition_for_enjoyment
    {A : Type} (x : A) (newNeed excess partialView enjoysChange enjoys : A → Prop)
    (stable : ¬ newNeed x) (measured : ¬ excess x) (whole : ¬ partialView x)
    (routes : ∀ a, enjoysChange a → newNeed a ∨ excess a ∨ partialView a)
    (presentJoy : enjoys x) :
    enjoys x ∧ ¬ enjoysChange x ∧ ¬ (∀ a, enjoys a → enjoysChange a) := by
  have noChange : ¬ enjoysChange x := by
    intro j
    rcases routes x j with h | h | h
    · exact stable h
    · exact measured h
    · exact whole h
  exact ⟨presentJoy, noChange, fun all => noChange (all x presentJoy)⟩

end Aquinas.TheFireAndTheLastSyllable
