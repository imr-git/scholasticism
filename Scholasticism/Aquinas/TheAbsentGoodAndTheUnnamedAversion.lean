import Scholasticism.Aquinas.MoralDesire

namespace Aquinas.TheAbsentGoodAndTheUnnamedAversion

open Aquinas.MoralPassions

/-- I-II.30.2 arg. 1, co., ad 1. One object considered as absent and
then present can change how it moves appetite. Different absent objects
can occasion numerically distinct desires of the very same kind. -/
theorem possession_can_change_the_kind_of_affection_while_a_change_of_absent_object_need_not
    {P G : Type} (p : P) (a b : G) (desires enjoys present : P → G → Prop)
    (movement : ∀ x g, desires x g → ¬ present x g)
    (repose : ∀ x g, enjoys x g → present x g)
    (first : desires p a) (second : desires p b) (different : a ≠ b) :
    (¬ enjoys p a ∧ ¬ enjoys p b) ∧ (p, a) ≠ (p, b) ∧
      (∃ g, desires p g ∧ ¬ present p g) := by
  have excludes := Aquinas.MoralDesire.absent_good_moves_present_good_quiets desires enjoys present p
  exact ⟨⟨excludes a movement repose first, excludes b movement repose second⟩,
    fun same => different (congrArg Prod.snd same), a, first, movement p a first⟩

/-- I-II.30.2 arg. 2, s.c., ad 2. Calling the movement love by its
cause leaves three distinguishable acts, love, desire and enjoyment.
An increasing explanatory order witnesses the two nonidentities. -/
theorem ordering_desire_after_love_and_toward_delight_distinguishes_all_three_movements
    {A : Type} (love desire delight : A) (stage : A → Nat)
    (produces tendsToward : A → A → Prop)
    (cause : produces love desire) (aim : tendsToward desire delight)
    (effect : ∀ a b, produces a b → stage a < stage b)
    (fulfilment : ∀ a b, tendsToward a b → stage a < stage b) :
    love ≠ desire ∧ desire ≠ delight ∧ love ≠ delight := by
  have first := effect love desire cause
  have second := fulfilment desire delight aim
  exact ⟨fun eq => Nat.lt_irrefl _ (eq ▸ first), fun eq => Nat.lt_irrefl _ (eq ▸ second),
    fun eq => Nat.lt_irrefl _ (eq ▸ Nat.lt_trans first second)⟩

/-- I-II.30.2 arg. 3, ad 3. The unnamed recoil is designated by aversion
in the earlier division. Sharing futurity with fear does not make fear
the direct opposite of desire. -/
theorem the_unlabelled_recoil_from_a_simple_future_evil_and_fear_have_different_faculties :
    objectOf .desire ≠ objectOf .aversion ∧ paired .desire = some .aversion ∧
      faculty .aversion = .concupiscible ∧ faculty .fear = .irascible ∧
      paired .desire ≠ some .fear := by
  have distinct := (Aquinas.MoralPassions.paired_objects .desire .aversion rfl).1 rfl
  exact ⟨distinct, rfl, rfl, rfl, by decide⟩

/-- I-II.30.2 ad 2. The alternative explanation reads cupiditas broadly
enough to cover love and hope. A single broad name can include both
without making love and hope the same species. -/
theorem a_name_covering_love_and_hope_supplies_no_identity_of_their_species :
    ∃ wide : Passion → Prop, wide .love ∧ wide .desire ∧ wide .hope ∧
      faculty .love ≠ faculty .hope ∧ ¬ (∀ p, wide p → p = .desire) := by
  refine ⟨fun p => p = .love ∨ p = .desire ∨ p = .hope, Or.inl rfl,
    Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by decide, ?_⟩
  intro narrows
  exact (by decide : Passion.hope ≠ .desire) (narrows _ (Or.inr (Or.inr rfl)))

/-- I-II.30.2 co., ad 1. Keep the good fixed and vary its presence.
The appetite can come to rest in the very object it sought. The two
occasions then differ, just as a past perception can be an object of
memory precisely with its temporal qualification. -/
theorem a_single_sensible_good_can_be_desired_before_it_is_enjoyed
    {T G : Type} (before after : T) (g : G) (present desires enjoys : T → G → Prop)
    (draws : ∀ t x, desires t x → ¬ present t x) (rests : ∀ t x, enjoys t x → present t x)
    (longing : desires before g) (enjoyment : enjoys after g) :
    ¬ enjoys before g ∧ ¬ desires after g ∧ before ≠ after := by
  have noRest := Aquinas.MoralDesire.absent_good_moves_present_good_quiets desires enjoys present before g draws rests longing
  exact ⟨noRest, fun h => draws after g h (rests after g enjoyment),
    fun same => noRest (same.symm ▸ enjoyment)⟩

end Aquinas.TheAbsentGoodAndTheUnnamedAversion
