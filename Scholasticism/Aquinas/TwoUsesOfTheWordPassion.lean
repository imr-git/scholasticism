import Scholasticism.Aquinas.MoralMeasuredPassion

namespace Aquinas.TwoUsesOfTheWordPassion

/-- I-II.24.2 co. Cicero's medical comparison works for perturbations
once identified as disorders. Extending it to the whole range of sensitive
movements fails at a regulated movement, which the Stoic usage excludes. -/
theorem ciceros_diagnosis_can_hold_of_every_perturbation_and_fail_of_some_sensitive_motion
    {Episode : Type} (p : Episode) (sensitive regulated wide narrow diseased : Episode → Prop)
    (movement : sensitive p) (measure : regulated p)
    (broadName : ∀ x, sensitive x → wide x) (narrowName : ∀ x, narrow x → ¬ regulated x)
    (diagnosis : ∀ x, narrow x → diseased x) (healthy : ∀ x, regulated x → ¬ diseased x) :
    (∀ x, narrow x → diseased x) ∧ (wide p ∧ ¬ narrow p) ∧ ¬ ∀ x, wide x → diseased x := by
  have names := Aquinas.MoralMeasuredPassion.two_senses_of_passion sensitive regulated wide narrow
    p movement measure broadName narrowName
  exact ⟨diagnosis, names, fun all => healthy p measure (all p names.1)⟩

/-- I-II.24.2 arg. 2 and ad 2. A deviation from a baseline of cardiac
motion and a deviation from rational order concern different measures. -/
theorem a_change_from_the_hearts_baseline_can_accompany_rational_order :
    ∃ (rate : Bool → Nat) (disordered : Bool → Prop),
      rate false < rate true ∧ ¬ disordered true ∧
      ¬ (∀ moment, rate moment ≠ rate false → disordered moment) := by
  let rate : Bool → Nat := fun heightened => if heightened then 2 else 1
  have faster : rate false < rate true := by
    change 1 < 2
    decide
  have changed : rate true ≠ rate false := (Nat.ne_of_lt faster).symm
  exact ⟨rate, fun _ => False, faster, id, fun all => all true changed⟩

/-- I-II.24.2 arg. 3, s.c., ad 3. Distinguish a passion inclining to sin
from an ordered fear of sin or desire for perseverance. One such ordered
episode suffices to disprove the universal generalization. -/
theorem disordered_passions_can_incline_to_sin_while_ordered_fear_belongs_to_virtue
    {Episode : Type} (fear : Episode) (passion deviates inclinesToSin ordered servesVirtue : Episode → Prop)
    (moves : passion fear) (order : ordered fear) (inclination : ∀ x, passion x → deviates x → inclinesToSin x)
    (cooperates : ∀ x, passion x → ordered x → servesVirtue x)
    (excludes : ∀ x, servesVirtue x → ¬ deviates x) :
    (∀ x, passion x → deviates x → inclinesToSin x) ∧
    servesVirtue fear ∧ ¬ ∀ x, passion x → deviates x := by
  have virtue := cooperates fear moves order
  exact ⟨inclination, virtue, fun every => excludes fear virtue (every fear moves)⟩

/-- I-II.24.2 arg. 1 and co. In the Ciceronian comparison a slight disease
remains a disease. A rule about reducing the degree of an illness leaves
untouched the different case of a sensitive movement wholly under measure. -/
theorem rejection_of_mild_disease_does_not_reject_a_measured_movement :
    ∃ (severity : Bool → Nat) (movement : Bool → Prop),
      (∀ x, 0 < severity x → severity x ≠ 0) ∧
      (∃ x, movement x ∧ severity x = 1) ∧ (∃ x, movement x ∧ severity x = 0) := by
  exact ⟨fun mild => if mild then 1 else 0, fun _ => True,
    fun _ h => (Nat.ne_of_lt h).symm, ⟨true, trivial, rfl⟩, ⟨false, trivial, rfl⟩⟩

end Aquinas.TwoUsesOfTheWordPassion
