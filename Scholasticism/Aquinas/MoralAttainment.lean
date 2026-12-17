import Scholasticism.Aquinas.MoralCandidates

namespace Aquinas.MoralAttainment

/-- I-II.3.1. The object and its attainment have different relations to creation. -/
theorem uncreated_object_created_attainment
    {G : Type}
    (created inheres : G → Prop)
    (god object attainment : G)
    (target : object = god)
    (uncreated : ¬ created god)
    (acquired : inheres attainment)
    (creaturely : ∀ x, inheres x → created x) :
    ¬ created object ∧ created attainment ∧ object ≠ attainment := by
  have hc := creaturely attainment acquired
  have hu : ¬ created object := target ▸ uncreated
  exact ⟨hu, hc, fun eq => hu (eq ▸ hc)⟩

/-- I-II.3.2. Ultimate perfection rules out possession of an idle capacity. -/
theorem operation_as_second_act
    {G : Type}
    (form operation stillPotential ultimateAct : G → Prop)
    (happiness : G)
    (division : form happiness ∨ operation happiness)
    (idle : ∀ x, form x → stillPotential x)
    (full : ultimateAct happiness)
    (actual : ∀ x, ultimateAct x → ¬ stillPotential x) :
    operation happiness := division.resolve_left (fun h => actual happiness full (idle happiness h))

/-- I-II.3.3. Sense reaches corporeal goods whereas the object of perfect happiness is uncreated. -/
theorem sensation_cannot_unite_to_uncreated_good
    {Act G : Type}
    (sense essential : Act → Prop)
    (corporeal : G → Prop)
    (reaches : Act → G → Prop)
    (god : G)
    (a : Act)
    (range : ∀ x g, sense x → reaches x g → corporeal g)
    (union : ∀ x, essential x → reaches x god)
    (incorporeal : ¬ corporeal god)
    (s : sense a) :
    ¬ essential a := fun h => incorporeal (range a god s (union a h))

/-- I-II.3.4. Desire concerns an absent object and delight presupposes its presence. -/
theorem attainment_precedes_delight
    {Act : Type}
    (intellectual desire delight bringsPresent presupposes : Act → Prop)
    (a : Act)
    (division : intellectual a ∨ desire a ∨ delight a)
    (missing : ∀ x, desire x → ¬ bringsPresent x)
    (enjoyment : ∀ x, delight x → presupposes x)
    (priority : ∀ x, presupposes x → ¬ bringsPresent x)
    (acquisition : bringsPresent a) :
    intellectual a := by
  cases division with
  | inl i => exact i
  | inr will =>
    cases will with
    | inl d => exact (missing a d acquisition).elim
    | inr j => exact (priority a (enjoyment a j) acquisition).elim

/-- I-II.3.5. Practical intellection serves a further action and fails the finality test. -/
theorem contemplation_and_finality
    {G : Type}
    (practical contemplative : G → Prop)
    (subordinate : G → G → Prop)
    (act : G)
    (division : practical act ∨ contemplative act)
    (ordered : ∀ x, practical x → ∃ y, subordinate x y)
    (last : Aquinas.MoralCandidates.Final subordinate act) :
    contemplative act := by
  apply division.resolve_left
  intro hp
  obtain ⟨y, hy⟩ := ordered act hp
  exact last y hy

/-- I-II.3.6. What natural speculative sciences can establish is bounded by the reach of their sensible principles. -/
theorem scope_of_speculative_science
    {G : Type}
    (byScience throughPrinciples fromSense : G → Prop)
    (separateEssence : G)
    (inference : ∀ g, byScience g → throughPrinciples g)
    (origin : ∀ g, throughPrinciples g → fromSense g)
    (beyond : ¬ fromSense separateEssence) :
    ¬ byScience separateEssence := fun h => beyond (origin separateEssence (inference separateEssence h))

/-- I-II.3.7. Participated being entails participated truth and limits the perfection of angelic contemplation. -/
theorem angelic_truth_participated
    {G : Type}
    (angel receivedBeing receivedTruth completes : G → Prop)
    (g : G)
    (angelic : angel g)
    (creation : ∀ x, angel x → receivedBeing x)
    (convertible : ∀ x, receivedBeing x → receivedTruth x)
    (essential : ∀ x, completes x → ¬ receivedTruth x) :
    ¬ completes g := fun h => essential g h (convertible g (creation g angelic))

/-- I-II.3.8. Knowing that the first cause exists leaves inquiry open until its essence is known. -/
theorem first_cause_must_be_known_in_essence
    {P : Type}
    (knowsCause seesEssence seeksEssence satisfied : P → Prop)
    (p : P)
    (causal : knowsCause p)
    (wonder : ∀ x, knowsCause x → ¬ seesEssence x → seeksEssence x)
    (rest : ∀ x, satisfied x → ¬ seeksEssence x)
    (complete : satisfied p) :
    seesEssence p := Classical.byContradiction (fun h => rest p complete (wonder p causal h))

end Aquinas.MoralAttainment
