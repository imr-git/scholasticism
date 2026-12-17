import Scholasticism.Aquinas.Contrition
import Scholasticism.Aquinas.SupplementKeys

namespace Aquinas.SupplementPrintedReplies

/-- Suppl. 1.3 ad 2, printed second solution. An act originates once.
    Matter's reception of a later form does not imply a later origin of
    the same act from a habit absent from its original elicitation. -/
theorem an_act_with_one_origin_cannot_acquire_a_different_eliciting_habit {A H : Type}
    (prior formed : A) (graced : H) (t : Nat) (begins : A → Nat → Prop)
    (available : H → Nat → Prop) (formedFrom : A → H → Prop)
    (initial : begins prior t) (notYet : ¬ available graced t) (elicited : formedFrom formed graced)
    (origin : ∀ a h, formedFrom a h → ∃ u, begins a u ∧ available h u)
    (once : ∀ a i j, begins a i → begins a j → i = j) :
    ¬ formedFrom prior graced ∧ prior ≠ formed := by
  have impossible : ¬ formedFrom prior graced := by
    intro h
    obtain ⟨u, started, hadHabit⟩ := origin prior graced h
    exact notYet (once prior u t started initial ▸ hadHabit)
  exact ⟨impossible, fun eq => impossible (eq ▸ elicited)⟩

/-- Suppl. 1.3 ad 2. A persisting subject can have a form on only
    the later occasion, while a thing originates in being only once. -/
theorem acquiring_a_form_on_a_later_occasion_can_leave_origin_fixed :
    ∃ (hasForm begins : Nat → Prop),
      ¬ hasForm 0 ∧ hasForm 1 ∧ begins 0 ∧ ¬ begins 1 ∧
      (∀ i j, begins i → begins j → i = j) := by
  refine ⟨fun t => t > 0, fun t => t = 0, by decide, by decide, rfl, by decide, ?_⟩
  exact fun _ _ hi hj => hi.trans hj.symm

/-- Suppl. 20.3 ad 3, second solution. Rank under jurisdiction can
    differ between priests with equal power of order. A confessor can
    receive a commission concerning a superior without thereby obtaining
    authority to censure him in the external forum. -/
theorem equality_in_order_and_unequal_jurisdiction_distinguish_two_forums {P O : Type}
    (superior confessor : P) (order : P → O)
    (commission confessionalAuthority externalJurisdiction mayCensure : P → P → Prop)
    (equalOrder : order confessor = order superior) (allowed : commission superior confessor)
    (keys : ∀ p, order p = order superior → commission superior p → confessionalAuthority p superior)
    (censure : ∀ p q, mayCensure p q → externalJurisdiction p q)
    (limit : ¬ externalJurisdiction confessor superior) :
    order confessor = order superior ∧ confessionalAuthority confessor superior ∧
      ¬ mayCensure confessor superior :=
  ⟨equalOrder, keys confessor equalOrder allowed, fun h => limit (censure _ _ h)⟩

/-- Suppl. 97.7 arg. 4 and ad 4. An instrument common to the act and
    penalty imposes no identity of location. The two relations have
    different domains even if the same person and instruments are involved. -/
theorem retaining_the_principal_instruments_of_an_act_leaves_the_sites_distinct :
    ∃ (actsWith affected : Bool → Prop) (placeOfAct placeOfPenalty : Bool),
      (∀ i, actsWith i ∧ affected i) ∧ placeOfAct ≠ placeOfPenalty :=
  ⟨fun _ => True, fun _ => True, false, true, fun _ => ⟨True.intro, True.intro⟩, by decide⟩

/-- Suppl. 97.7 ad 4, printed second solution. On the proposed reading
    of Wisdom 11, present disorder entails an attached penalty during
    life. The same premise leaves the subsequent site underdetermined. -/
theorem an_immanent_penalty_during_life_leaves_the_site_after_death_open :
    ∃ (disorder presentPenalty : Bool → Prop) (laterPlace₁ laterPlace₂ : Bool → Bool),
      disorder true ∧ (∀ p, disorder p → presentPenalty p) ∧
      presentPenalty true ∧ laterPlace₁ true ≠ laterPlace₂ true := by
  exact ⟨fun p => p = true, fun p => p = true, fun _ => false, fun _ => true,
    rfl, fun _ h => h, rfl, by decide⟩

end Aquinas.SupplementPrintedReplies
