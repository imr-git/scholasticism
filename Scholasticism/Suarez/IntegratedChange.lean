import Mathlib.Data.Real.Basic
import Scholasticism.Suarez.IntegratedWorld
import Scholasticism.Suarez.AccidentsXLIX

namespace Suarez.Integrated.Change

/-- The observation at zero is the shared model. Before zero the fruit is
    absent. After zero it persists when the generator has ceased to act.
    XXI.2 §§8–11 and XXI.3 §§2–6 supply the changed-conserver example. -/
def atTime (t : ℝ) : World Topic := { sample with
  actual := fun x => sample.existsHere x ∧ (x = .fruit → 0 ≤ t)
  efficient := fun a x => sample.produces a x ∧ (x = .fruit → 0 ≤ t ∧ (a = .tree → t = 0))
  dependsOn := fun x a => sample.dependsOn x a ∧ (x = .fruit → 0 ≤ t ∧ (a = .tree → t = 0)) }

theorem at_generation_is_sample : atTime 0 = sample := by simp [atTime]

/-- Fruit matter is the presupposed recipient of generation. The fruit is
    its substantial terminus. These occupy different roles in XLVIII.4,6.
    Exercises include the other ongoing efficient influences in the sample. -/
inductive Bearer where | fruitMatter | treeMatter
  deriving DecidableEq

inductive Exercise where | generateFruit | conserveFruit | conserveTree | conserveSize
  deriving DecidableEq

def term : Exercise → Topic
  | .generateFruit | .conserveFruit => .fruit
  | .conserveTree => .tree
  | .conserveSize => .quantity

def bearer : Exercise → Bearer
  | .generateFruit | .conserveFruit => .fruitMatter
  | .conserveTree | .conserveSize => .treeMatter

def occurs : Exercise → ℝ → Prop
  | .generateFruit, t => t = 0
  | .conserveFruit, t => 0 < t
  | .conserveTree, _ | .conserveSize, _ => True

/-- XXII.3 §§2–5, 7–12. The sources of an external exercise can occupy
    different causal orders. The tree's substantial fruit survives its
    productive influence. The conserving exercise then proceeds from God alone. -/
def proceedsFrom (a : Exercise) (s : Topic) : Prop :=
  s = .god ∨ (a = .generateFruit ∧ s = .tree)

private theorem exercise_exists (P : Exercise → Prop) :
    (∃ a, P a) ↔ P .generateFruit ∨ P .conserveFruit ∨ P .conserveTree ∨ P .conserveSize := by
  constructor
  · rintro ⟨a, h⟩
    cases a <;> aesop
  · rintro (h | h | h | h) <;> exact ⟨_, h⟩

/-- Every exercised efficient edge, at every instant, has the indicated
    real action as witness. Two sources can witness one exercise. -/
theorem efficient_iff_exercised (t : ℝ) (s x : Topic) :
    (atTime t).produces s x ↔ ∃ a, occurs a t ∧ proceedsFrom a s ∧ term a = x := by
  rw [exercise_exists]
  cases s <;> cases x <;> simp [atTime, sample, occurs, proceedsFrom, term]
  all_goals
    first
    | exact ⟨fun h => h.eq_or_lt.imp Eq.symm id, fun h => h.elim (fun e => e ▸ le_rfl) le_of_lt⟩
    | exact fun h => h ▸ le_rfl

/-- Characterizations reach an exercise independently from the producer's
    side and the patient's side. The same bearer and term can persist after
    the original exercise has ceased. -/
def fromTree (e : Exercise) : Prop := occurs e 0 ∧ proceedsFrom e .tree ∧ term e = .fruit
def receivedInFruitMatter (e : Exercise) : Prop := occurs e 0 ∧ bearer e = .fruitMatter

private theorem unique_generation (e : Exercise) (h : occurs e 0 ∧ term e = .fruit) :
    e = .generateFruit := by cases e <;> simp_all [occurs, term]

/-- XLVIII.1 §§14–20, XLIX.1 §§3–10 and XXII.3 §§2–5, 7–12.
    Action from the tree, passion in matter and divine concurrence pick out
    one external generation. The term, patient and cooperating sources are explicit. -/
theorem active_passive_and_concurrent (a p : Exercise) (active : fromTree a)
    (passive : receivedInFruitMatter p) :
    a = p ∧ proceedsFrom a .god ∧ proceedsFrom a .tree ∧ bearer p = .fruitMatter ∧
    (atTime 0).produces .tree (term p) ∧ (atTime 0).produces .god (term p) := by
  have receivedTerm : term p = .fruit := by
    cases p <;> simp_all [receivedInFruitMatter, occurs, bearer, term]
  have shared := Accidents.dm_49_1_one_change_two_respects
    fromTree (fun e => proceedsFrom e .tree) receivedInFruitMatter (fun e => bearer e = .fruitMatter)
    (fun e c => occurs e 0 ∧ term e = term c) a .generateFruit p
    ⟨⟨active.1, active.2.2⟩, passive.1, receivedTerm⟩
    (fun u v h => (unique_generation u h.1).trans (unique_generation v h.2).symm)
    (fun h => h.2.1) (fun h => h.2) ⟨by simp [fromTree, proceedsFrom, occurs, term],
      by simp [receivedInFruitMatter, occurs, bearer]⟩
  have same := shared.1
  have first : proceedsFrom a .god := Or.inl rfl
  have eff (s : Topic) (src : proceedsFrom a s) :=
    (efficient_iff_exercised 0 s (term p)).mpr ⟨a, active.1, src, congrArg term same⟩
  exact ⟨same, first, active.2.1, passive.2, eff .tree active.2.1, eff .god first⟩

/-- L.2 §§10–16. A permanent thing perseveres at t when it has existed
    throughout a nondegenerate interval ending at t. The time coordinate is
    continuous, and the fruit's existence is tested throughout the interval. -/
def perseveres (x : Topic) (t : ℝ) : Prop :=
  ∃ u, u < t ∧ ∀ v, u ≤ v → v ≤ t → (atTime v).existsHere x

theorem fruit_perseveres_iff (t : ℝ) : perseveres .fruit t ↔ 0 < t := by
  constructor
  · rintro ⟨u, earlier, interval⟩
    exact lt_of_le_of_lt ((interval u le_rfl earlier.le).2 rfl) earlier
  · intro later
    exact ⟨0, later, fun v nonneg _ => ⟨by simp [sample], fun _ => nonneg⟩⟩

/-- XXI.2 §§8–11 and XXI.3 §§2–6. With the same formal term, loss of the
    secondary source distinguishes the later conservation from joint generation.
    The difference follows from the source, without an inference from dates alone. -/
theorem generation_and_later_conservation {t : ℝ} (later : 0 < t)
    {production conservation : Exercise} (made : fromTree production)
    (kept : occurs conservation t ∧ term conservation = .fruit) :
    production ≠ conservation ∧ term production = term conservation ∧
    proceedsFrom production .god ∧ proceedsFrom conservation .god ∧
    ¬ proceedsFrom conservation .tree ∧ (atTime t).existsHere .fruit ∧
    (atTime t).dependsOn .fruit .god ∧ ¬ (atTime t).dependsOn .fruit .tree ∧
    ¬ perseveres .fruit 0 ∧ perseveres .fruit t := by
  have stopped : ¬ proceedsFrom conservation .tree := by
    rintro (impossible | ⟨eq, _⟩)
    · cases impossible
    · exact later.ne' (eq ▸ kept.1 : occurs .generateFruit t)
  refine ⟨fun eq => stopped (eq ▸ made.2.1), made.2.2.trans kept.2.symm, Or.inl rfl,
    Or.inl rfl, stopped, ?_, ?_, ?_, ?_, (fruit_perseveres_iff t).mpr later⟩
  · simp [atTime, sample, later.le]
  · simp [atTime, sample, later.le]
  · simp [atTime, sample, later.ne']
  · simp [fruit_perseveres_iff]

theorem fruit_generation_witness :
    ∃ a p, fromTree a ∧ receivedInFruitMatter p ∧ a = p ∧ proceedsFrom a .god := by
  have act : fromTree .generateFruit := by simp [fromTree, occurs, proceedsFrom, term]
  have received : receivedInFruitMatter .generateFruit := by simp [receivedInFruitMatter, occurs, bearer]
  have joint := active_passive_and_concurrent _ _ act received
  exact ⟨_, _, act, received, joint.1, joint.2.1⟩

end Suarez.Integrated.Change
