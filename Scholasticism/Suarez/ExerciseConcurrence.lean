import Scholasticism.Suarez.CoreResiduals

namespace Suarez.Integrated

variable {α : Type u} {Act : Type v} {w : World α}

/-- The first source participates in each occurring act of a secondary producer. -/
def Exercises.firstSourceConcurs (e : Exercises w Act) : Prop :=
  ∀ k c, e.occurs k → e.proceedsFrom k c → c ≠ w.god → e.proceedsFrom k w.god

/-- The product of every secondary producer is also produced by the first source. -/
def sourceSharesProducts (w : World α) : Prop :=
  ∀ c x, c ≠ w.god → w.produces c x → w.produces w.god x

/-- An act is indexed by an ordered pair. The first coordinate always participates.
    With sharing enabled, the first source also participates whenever it produces the effect. -/
def pairExercises (w : World α) (share : Prop) : Exercises w (α × α) where
  occurs k := w.produces k.1 k.2
  effect := Prod.snd
  proceedsFrom k c := c = k.1 ∨ (share ∧ c = w.god ∧ w.produces w.god k.2)
  realizes c x := by
    constructor
    · intro edge
      exact ⟨(c, x), edge, Or.inl rfl, rfl⟩
    · rintro ⟨⟨p, y⟩, edge, origin, rfl⟩
      rcases origin with rfl | ⟨_, rfl, shared⟩
      · exact edge
      · exact shared

theorem shared_products_of_concurrence (e : Exercises w Act) (all : e.firstSourceConcurs) :
    sourceSharesProducts w := by
  intro c x other edge
  obtain ⟨k, occurs, origin, term⟩ := (e.realizes c x).mp edge
  exact (e.realizes w.god x).mpr ⟨k, occurs, all k c occurs origin other, term⟩

/-- If producing an act's real mode is treated as an ordinary production edge
    and that mode differs from the effect, a different exercise realizes the edge. -/
theorem distinct_mode_requires_distinct_exercise (e : Exercises w Act) {k : Act} {m : α}
    (distinct : m ≠ e.effect k) (edge : w.produces w.god m) :
    ∃ j, j ≠ k ∧ e.occurs j ∧ e.proceedsFrom j w.god ∧ e.effect j = m := by
  obtain ⟨j, occurs, source, term⟩ := (e.realizes _ _).mp edge
  exact ⟨j, fun eq => distinct (term.symm.trans (congrArg e.effect eq)), occurs, source, term⟩

private theorem joint_concurrence (coverage : sourceSharesProducts w) :
    (pairExercises w True).firstSourceConcurs := by
  intro k c occurs origin other
  rcases origin with rfl | ⟨_, eq, _⟩
  · exact Or.inr ⟨trivial, rfl, coverage k.1 k.2 other occurs⟩
  · exact (other eq).elim

theorem some_exercises_concur_iff :
    (∃ e : Exercises w (α × α), e.firstSourceConcurs) ↔ sourceSharesProducts w :=
  ⟨fun ⟨e, h⟩ => shared_products_of_concurrence e h,
   fun h => ⟨pairExercises w True, joint_concurrence h⟩⟩

private theorem separate_act_excludes_source {c x : α} (other : c ≠ w.god) (edge : w.produces c x) :
    ¬ (pairExercises w False).firstSourceConcurs := by
  intro all
  have origin := all (c, x) c edge (Or.inl rfl) other
  exact origin.elim (fun eq => other eq.symm) (fun extra => extra.1)

theorem concurrence_in_absence_of_secondary_production (e : Exercises w Act)
    (none : ¬ ∃ c x, c ≠ w.god ∧ w.produces c x) : e.firstSourceConcurs := by
  intro k c occurs origin other
  exact (none ⟨c, e.effect k, other, (e.realizes c _).mpr ⟨k, occurs, origin, rfl⟩⟩).elim

theorem every_exercise_interpretation_concurs_iff :
    (∀ e : Exercises w (α × α), e.firstSourceConcurs) ↔
      ¬ ∃ c x, c ≠ w.god ∧ w.produces c x := by
  constructor
  · rintro all ⟨c, x, other, edge⟩
    exact separate_act_excludes_source other edge (all (pairExercises w False))
  · exact fun none e => concurrence_in_absence_of_secondary_production e none

/-- In a core world every actual non-source has some producer, so the criterion
    for admitting concurrence is precisely the direct-production condition of A.11. -/
theorem shared_products_iff_direct_production (h : WorldBasis w) :
    sourceSharesProducts w ↔ ∀ x, w.existsHere x → x ≠ w.god → w.produces w.god x := by
  constructor
  · intro coverage x actual other
    obtain ⟨c, edge⟩ := h.expansion.being.actual_creature_has_cause x actual other
    by_cases eq : c = w.god
    · exact eq ▸ edge
    · exact coverage c x eq edge
  · intro direct c x _ edge
    have facts := h.endpoints c x edge
    exact direct x facts.2.1 (fun eq => h.sourceUnproducible (eq ▸ facts.2.2))

/-- Changing the attribution of acts preserves the other fields of any full system. -/
def System.withPairExercises {a : Attributes α} (s : System w a Act) (share : Prop) :
    System w a (α × α) := { s with actions := pairExercises w share }

theorem admits_concurrence_iff_direct {a : Attributes α} (s : System w a Act) :
    (∃ s' : System w a (α × α), s'.actions.effect = Prod.snd ∧
      s'.actions.occurs = (fun k => w.produces k.1 k.2) ∧ s'.actions.firstSourceConcurs) ↔
      ∀ x, w.existsHere x → x ≠ w.god → w.produces w.god x := by
  rw [← shared_products_iff_direct_production s.worldBasis]
  exact ⟨fun ⟨s', _, _, all⟩ => shared_products_of_concurrence s'.actions all,
    fun h => ⟨s.withPairExercises True, rfl, rfl, joint_concurrence h⟩⟩

theorem forces_concurrence_iff_no_secondary_production {a : Attributes α} (s : System w a Act) :
    (∀ s' : System w a (α × α), s'.actions.firstSourceConcurs) ↔
      ¬ ∃ c x, c ≠ w.god ∧ w.produces c x := by
  constructor
  · rintro all ⟨c, x, other, edge⟩
    exact separate_act_excludes_source other edge (all (s.withPairExercises False))
  · intro none s'
    exact every_exercise_interpretation_concurs_iff.mpr none s'.actions

/-- In both full systems the pair (tree, fruit) occurs and the tree produces its
    effect. The systems have identical events and effects. Only one assigns the
    source to that very act, even though both assign the fruit to the source. -/
theorem same_orchard_opposite_concurrence :
    ∃ joint separate : System sample (illustration sample) (Topic × Topic),
      joint.actions.effect = separate.actions.effect ∧
      joint.actions.occurs = separate.actions.occurs ∧
      (∀ x, sample.existsHere x → x ≠ sample.god → sample.produces sample.god x) ∧
      joint.actions.firstSourceConcurs ∧ ¬ separate.actions.firstSourceConcurs ∧
      joint.actions.occurs (.tree, .fruit) ∧ joint.actions.proceedsFrom (.tree, .fruit) .tree ∧
      separate.actions.proceedsFrom (.tree, .fruit) .tree ∧
      joint.actions.proceedsFrom (.tree, .fruit) .god ∧ ¬ separate.actions.proceedsFrom (.tree, .fruit) .god := by
  have direct : ∀ x, sample.existsHere x → x ≠ sample.god → sample.produces sample.god x := by
    intro x actual other
    cases x <;> simp_all [sample]
  have coverage := (shared_products_iff_direct_production sampleSystem.worldBasis).mpr direct
  have tree : sample.produces .tree .fruit := by simp [sample]
  have other : Topic.tree ≠ sample.god := by simp [sample]
  exact ⟨sampleSystem.withPairExercises True, sampleSystem.withPairExercises False, rfl, rfl, direct,
    joint_concurrence coverage, separate_act_excludes_source other tree, tree, Or.inl rfl, Or.inl rfl,
    Or.inr ⟨trivial, rfl, coverage _ _ other tree⟩,
    fun origin => origin.elim (fun eq => other eq.symm) (fun extra => extra.1)⟩

end Suarez.Integrated
