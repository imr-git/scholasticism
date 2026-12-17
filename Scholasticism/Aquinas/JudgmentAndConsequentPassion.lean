import Scholasticism.Aquinas.MoralMeasuredPassion
import Scholasticism.Aquinas.SufferingCompassionAndMercyDisputed

namespace Aquinas.JudgmentAndConsequentPassion

/-- I-II.24.3 arg. 1, s.c., ad 1. Sallust's rule for obstructed deliberation
can coexist with Augustine's example of pity in aid governed by justice. -/
theorem the_counsel_against_clouded_judgment_leaves_room_for_just_mercy
    {Act : Type} (clouds permits virtuous compassionate preservesJustice aids : Act → Prop)
    (prejudiced relief : Act) (partiality : clouds prejudiced)
    (obstruction : ∀ x, clouds x → ¬ permits x) (sound : ∀ x, virtuous x → permits x)
    (pity : compassionate relief) (fair : preservesJustice relief) (gives : aids relief)
    (service : ∀ x, compassionate x → preservesJustice x → aids x → virtuous x) :
    ¬ virtuous prejudiced ∧ ¬ clouds relief ∧ ¬ ∀ x, compassionate x → ¬ virtuous x := by
  have excluded := Aquinas.SufferingCompassionAndMercyDisputed.sallusts_account_of_compassion_disrupting_deliberation_excludes_it_only_under_that_description
    clouds permits virtuous prejudiced partiality obstruction sound
  have v := service relief pity fair gives
  exact ⟨excluded, fun h => obstruction relief h (sound relief v), fun all => all relief pity v⟩

/-- I-II.24.3 co., arg. 2, ad 2. To extend the rational good to another
faculty presupposes the subject possesses that faculty. -/
theorem the_good_of_ordering_human_affection_depends_on_which_powers_the_agent_has
    {Being Power : Type} (human angel : Being) (will appetite : Power)
    (possesses ordered : Being → Power → Prop) (distinct : will ≠ appetite)
    (willing : ordered human will) (feeling : ordered human appetite)
    (requiresPower : ∀ b p, ordered b p → possesses b p)
    (incorporeal : ¬ possesses angel appetite) :
    (∃ x y, x ≠ y ∧ ordered human x ∧ ordered human y) ∧ ¬ ordered angel appetite :=
  ⟨Aquinas.MoralMeasuredPassion.regulated_affection_extends_rational_good
    ordered will appetite human distinct willing feeling,
    fun h => incorporeal (requiresPower angel appetite h)⟩

/-- I-II.24.3 ad 1. Overflow indicates the intensity already present in
the will. Chosen cooperation adds a distinct contribution to the act.
The additive scale is a witness to the difference between the two claims. -/
theorem an_overflow_can_signal_existing_intensity_while_a_chosen_assist_adds_to_execution
    (willing cooperation : Nat) (intense : 1 < willing) (effective : 0 < cooperation) :
    ∃ (measure : Bool → Nat) (signal : Bool → Prop),
      signal false ∧ (signal false → 1 < willing) ∧
      measure false = willing ∧ measure false < measure true := by
  refine ⟨fun chosen => if chosen then willing + cooperation else willing,
    fun chosen => chosen = false ∧ 1 < willing, ⟨rfl, intense⟩, fun h => h.2, rfl, ?_⟩
  exact Nat.lt_add_of_pos_right effective

/-- I-II.24.3 arg. 3 and ad 3. An antecedent impediment can mitigate fault.
Deliberately sustaining the same inclination to evil can increase it.
Overflow can also disclose the greater fault already present in willing. -/
theorem antecedent_mitigation_does_not_extend_to_all_passion_directed_toward_evil
    (antecedent deliberate chosen overflow : Nat)
    (impeded : antecedent < deliberate) (enlisted : deliberate < chosen)
    (reveals : overflow = deliberate) :
    antecedent < chosen ∧ antecedent < overflow ∧ ¬ chosen ≤ deliberate :=
  ⟨Nat.lt_trans impeded enlisted, reveals ▸ impeded, Nat.not_le_of_gt enlisted⟩

/-- The Leonine apparatus to arg. 3 varies both the comparative and the
allocation of “with” and “without”. Reversing both preserves the order;
reversing just the comparative gives the converse. -/
theorem reversing_both_comparative_and_subject_preserves_the_objections_order
    (withPassion withoutPassion : Nat) (comparison : withPassion < withoutPassion) :
    withoutPassion > withPassion ∧ withPassion < withoutPassion ∧
    ¬ withoutPassion < withPassion :=
  ⟨comparison, comparison, Nat.lt_asymm comparison⟩

end Aquinas.JudgmentAndConsequentPassion
