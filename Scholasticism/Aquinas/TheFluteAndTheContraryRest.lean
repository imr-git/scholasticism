import Scholasticism.Aquinas.MoralDelight
import Scholasticism.Aquinas.TheAbsentGoodAndTheUnnamedAversion

namespace Aquinas.TheFluteAndTheContraryRest

/-- I-II.31.8 co. Carry the rule for opposed termini over to the two
resting acts. Irreflexivity also rules out interpreting them as one act. -/
theorem repose_at_opposed_termini_gives_two_distinct_opposed_delights
    {A G : Type} (endOf : A → G) (opposite : G → G → Prop) (opposed : A → A → Prop)
    (p q : A) (high low : G) (up : endOf p = high) (down : endOf q = low)
    (ends : opposite high low) (carry : ∀ a b, opposite (endOf a) (endOf b) → opposed a b)
    (irreflexive : ∀ g, ¬ opposite g g) :
    opposed p q ∧ p ≠ q := by
  have h := Aquinas.MoralDelight.contrary_delights_from_contrary_ends endOf opposite opposed
    p q high low up down ends carry
  exact ⟨h, fun eq => irreflexive low ((up.symm.trans ((congrArg endOf eq).trans down)) ▸ ends)⟩

/-- I-II.31.8 arg. 1, ad 1. Heat is good for fire and cold for water.
A good under different relations can have an opposite which is also
good. Virtue's standard instead fixes one recipient and respect. -/
theorem two_opposite_qualities_can_each_be_fitting_without_fitting_the_same_recipient :
    ∃ goodFor opposite : Bool → Bool → Prop,
      (∀ r q, goodFor r q ↔ r = q) ∧ opposite true false ∧
      goodFor true true ∧ goodFor false false ∧
      ¬ (∃ r, goodFor r true ∧ goodFor r false) :=
  ⟨fun r q => r = q, fun p q => p ≠ q, fun _ _ => Iff.rfl,
    by decide, rfl, rfl, by decide⟩

/-- I-II.31.8 arg. 2, ad 2. Keep the subject and change from fitting
to forced rest, or change to a subject fitted to the opposite end.
Uniqueness of the opposite within a fixed comparison is preserved. -/
theorem changing_the_mode_of_repose_and_changing_its_end_define_two_different_oppositions :
    ∃ modeEnd otherEnd : Bool × Bool → Bool × Bool,
      (∀ p, modeEnd (modeEnd p) = p ∧ otherEnd (otherEnd p) = p) ∧
      (∀ p, modeEnd p ≠ otherEnd p) ∧
      modeEnd (true,true) = (true,false) ∧ otherEnd (true,true) = (false,true) := by
  refine ⟨fun p => (p.1, !p.2), fun p => (!p.1, p.2), ?_, ?_, rfl, rfl⟩
  · intro p; rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide
  · intro p; rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

/-- I-II.31.8 s.c. Being strongly taken up with listening to a flute
may prevent attention to an argument. This is an obstruction between
activities, even though listening is welcome rather than painful. -/
theorem a_welcome_competing_activity_can_exclude_the_attention_needed_for_an_argument
    {S : Type} (now : S) (enjoysMusic listening attentive followsArgument : S → Prop)
    (music : enjoysMusic now) (occupied : ∀ t, enjoysMusic t → listening t)
    (interferes : ∀ t, listening t → ¬ attentive t)
    (needs : ∀ t, followsArgument t → attentive t) :
    enjoysMusic now ∧ ¬ followsArgument now ∧ ¬ (∀ t, enjoysMusic t → followsArgument t) := by
  have exclusion := fun h => interferes now (occupied now music) (needs now h)
  exact ⟨music, exclusion, fun all => exclusion (all now music)⟩

/-- I-II.31.8 arg. 3, ad 3. As Cajetan notes, I-II.30.2 supplied an
instance of materially distinct objects with the same appetitive mode.
This is consistent with a difference in the formal ground of delight
where the termini make for opposed reposes. -/
theorem material_difference_can_leave_desire_of_one_kind_while_an_opposed_ground_differentiates_delight
    {P G : Type} (p : P) (a b upper lower : G) (desires enjoys present : P → G → Prop)
    (toward : ∀ x g, desires x g → ¬ present x g) (rest : ∀ x g, enjoys x g → present x g)
    (first : desires p a) (second : desires p b) (different : a ≠ b)
    {K : Type} (aspect : G → K) (sameMode : aspect a = aspect b)
    (opposed : K → K → Prop) (contrast : opposed (aspect upper) (aspect lower))
    (irreflexive : ∀ k, ¬ opposed k k) :
    ((p,a) ≠ (p,b) ∧ aspect a = aspect b ∧ ¬ enjoys p a) ∧ aspect upper ≠ aspect lower := by
  have old := Aquinas.TheAbsentGoodAndTheUnnamedAversion.possession_can_change_the_kind_of_affection_while_a_change_of_absent_object_need_not
    p a b desires enjoys present toward rest first second different
  exact ⟨⟨old.2.1, sameMode, old.1.1⟩, fun eq => irreflexive _ (eq ▸ contrast)⟩

/-- I-II.31.8 ad 1. Under the same rule for the same act and circumstances,
excess and defect are opposed deviations. Two conforming acts cannot be
opposed precisely by departure in those two directions. -/
theorem opposing_excess_and_defect_do_not_make_two_virtuous_reposes_contrary
    {A : Type} (virtuous : A → Prop) (degree : A → Nat) (mean : Nat)
    (measure : ∀ a, virtuous a → degree a = mean) (tooLittle tooMuch : A)
    (defect : degree tooLittle < mean) (excess : mean < degree tooMuch) :
    ¬ virtuous tooLittle ∧ ¬ virtuous tooMuch ∧
      (∀ a b, virtuous a → virtuous b → degree a = degree b) := by
  exact ⟨fun h => (Nat.ne_of_lt defect) (measure _ h),
    fun h => (Nat.ne_of_lt excess) (measure _ h).symm,
    fun a b ha hb => (measure a ha).trans (measure b hb).symm⟩

end Aquinas.TheFluteAndTheContraryRest
