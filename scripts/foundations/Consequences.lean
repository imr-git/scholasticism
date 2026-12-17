import Scholasticism.Aquinas.Existence
import Scholasticism.Aquinas.BaptismalCausality
import Scholasticism.Lombard.SacramentalSigns
import Scholasticism.Suarez.IntegratedCauses

/-! Audit consequences, kept separate from the three historical libraries. -/
namespace FoundationsAudit
open Suarez Suarez.Integrated Aquinas.Prima

/-- ST I.2.3. In the existing formal statement, well-foundedness itself
    excludes self-causation. There is no need to supply a priority relation. -/
theorem second_way_reduced {E : Type} (causes : E → E → Prop) (effect : E)
    (observed : ∃ c, causes c effect) (order : WellFounded causes) :
    (∀ x, ¬ causes x x) ∧
    ∃ r, (∃ y, causes r y) ∧ InSeries causes r effect ∧ ¬ ∃ p, causes p r := by
  apply second_way causes causes effect observed (fun _ _ h => h) _ order
  intro x
  induction x using order.induction with
  | h a ih => exact fun loop => ih a loop loop

/-- Neither remaining premise can simply be deleted. The empty relation is
    well-founded but has no active cause. The universal relation has an
    incoming edge at every node. -/
theorem second_way_deletions :
    (WellFounded (fun _ _ : Unit => False) ∧ ¬ ∃ _r _y : Unit, False) ∧
    ((∃ _ : Unit, True) ∧ ¬ ∃ _r : Unit, ¬ ∃ _ : Unit, True) := by
  exact ⟨⟨⟨fun x => .intro x (fun _ h => False.elim h)⟩,
    fun ⟨_, _, h⟩ => h⟩, ⟨⟨(), trivial⟩, fun ⟨_, h⟩ => h ⟨(), trivial⟩⟩⟩

/-- If Aquinas's ordered series is instantiated by production, the collection
    laws used for Suárez XXIX can be supplied, without any named first being. -/
theorem collection_from_order {E : Type} {w : World E}
    (actual : ∀ c x, w.produces c x → w.existsHere c)
    (order : WellFounded w.produces) : Nonempty (TotalityLaws w) := by
  apply (totality_laws_iff_source_reachability actual).mpr
  intro x hx
  obtain ⟨r, series, first⟩ := series_has_first order x
  have reached := series (fun y => w.existsHere y ∧ ProductionPath w y x)
    ⟨hx, .same x⟩ (fun p c h hc => ⟨actual p c h, .step h hc.2⟩)
  exact ⟨r, reached.1, first, reached.2⟩

theorem unity_iff_unique_first {E : Type} {w : World E}
    (actual : ∀ c x, w.produces c x → w.existsHere c)
    (order : WellFounded w.produces)
    (inhabited : ∃ x, w.existsHere x) :
    CommonAncestry w ↔ ∃! r, w.existsHere r ∧ Unproduced w r := by
  obtain ⟨laws⟩ := collection_from_order actual order
  exact common_ancestry_iff_unique_source laws inhabited

/-- Specialize the principal-cause rule to actual agents. The world may
    contain nonactual topics. No universal creator/creature disjunction is
    assumed for them. Here "produced" is efficient production in w. -/
theorem actual_principal {E : Type} {w : World E} {g : E}
    {principal power : E → Prop}
    (common : CommonAncestry w) (present : w.existsHere g) (first : Unproduced w g)
    (real : ∀ a, principal a → w.existsHere a)
    (own : ∀ a, principal a → power a)
    (limit : ∀ a, (∃ p, w.produces p a) → ¬ power a) :
    ∀ a, principal a → a = g := by
  let agent := {a // w.existsHere a}
  have division (a : agent) : a = (⟨g, present⟩ : agent) ∨ ∃ p, w.produces p a.val := by
    have last {u v : E} (path : ProductionPath w u v) : u = v ∨ ∃ p, w.produces p v := by
      induction path with
      | same => exact Or.inl rfl
      | @step x y z edge _ ih =>
        rcases ih with rfl | p
        · exact Or.inr ⟨x, edge⟩
        · exact Or.inr p
    exact (last (source_reaches_of_common common present first a.property)).imp_left
      (fun h => Subtype.eq h.symm)
  intro a h
  have eq := Aquinas.principal_cause_of_grace_is_god
    (principal := fun b : agent => principal b.val)
    (withinOwnPower := fun b : agent => power b.val)
    (created := fun b : agent => ∃ p, w.produces p b.val)
    division (fun b => own b.val) (fun b => limit b.val) ⟨a, real a h⟩ h
  exact congrArg Subtype.val eq

/-- A new comparison. One vocabulary for efficient production and one
    effect of grace are explicit interpretive choices for this application. -/
theorem two_rites {E : Type} {w : World E} {g ash wash : E}
    {principal power instrument grace soul flesh : E → Prop}
    {through : E → E → Prop} {saved : Prop}
    (common : CommonAncestry w) (present : w.existsHere g) (first : Unproduced w g)
    (real : ∀ a, principal a → w.existsHere a)
    (own : ∀ a, principal a → power a)
    (limit : ∀ a, (∃ p, w.produces p a) → ¬ power a)
    (sanctifies : ∀ a, grace a → soul a) (hebrews : flesh ash)
    (readingH : flesh ash → ¬ soul ash) (titus : saved)
    (readingT : saved → through g wash) (operation : ∀ a i, through a i → grace i)
    (modes : ∀ a, grace a → principal a ∨ instrument a) (distinct : wash ≠ g) :
    ¬ grace ash ∧ grace wash ∧ instrument wash ∧ ¬ principal wash ∧ ash ≠ wash := by
  have only := actual_principal common present first real own limit
  have no := Lombard.ashes_do_not_confer_grace sanctifies hebrews readingH
  have yes := operation g wash (readingT titus)
  have mode := Aquinas.baptism_is_an_instrument g wash saved through grace principal instrument
    titus readingT operation modes only distinct
  exact ⟨no, yes, mode.1, mode.2, fun eq => no (eq.symm ▸ yes)⟩

/-- Each row of the independence test keeps three premises and falsifies
    uniqueness. Only actuality and production vary in the examples. -/
def frame (A : Bool → Prop) (R : Bool → Bool → Prop) : World Bool :=
  ⟨A, A, A, A, A, A, A, A, A, A, false, R, R, R, R, R, R⟩

def presentIn (w : World Bool) := ∃ x, w.existsHere x
def actualProducers (w : World Bool) := ∀ c x, w.produces c x → w.existsHere c
def uniqueRoot (w : World Bool) := ∃! r, w.existsHere r ∧ Unproduced w r

theorem uniqueness_deletions :
    (∃ w : World Bool, actualProducers w ∧ WellFounded w.produces ∧ CommonAncestry w ∧ ¬ uniqueRoot w) ∧
    (∃ w : World Bool, presentIn w ∧ WellFounded w.produces ∧ CommonAncestry w ∧ ¬ uniqueRoot w) ∧
    (∃ w : World Bool, presentIn w ∧ actualProducers w ∧ CommonAncestry w ∧ ¬ uniqueRoot w) ∧
    (∃ w : World Bool, presentIn w ∧ actualProducers w ∧ WellFounded w.produces ∧ ¬ uniqueRoot w) := by
  have empty : WellFounded (fun _ _ : Bool => False) :=
    ⟨fun x => .intro x (fun _ h => False.elim h)⟩
  have edge : WellFounded (fun x y : Bool => x = false ∧ y = true) := by
    have src : Acc (fun x y : Bool => x = false ∧ y = true) false :=
      .intro false (fun _ h => by cases h.2)
    exact ⟨fun x => .intro x (fun y h => h.1.symm ▸ src)⟩
  have singleton (R : Bool → Bool → Prop) : CommonAncestry (frame (· = true) R) := by
    intro x y hx hy
    change x = true at hx
    change y = true at hy
    subst x
    subst y
    exact ⟨true, .same _, .same _⟩
  refine ⟨⟨frame (fun _ => False) (fun _ _ => False), fun _ _ h => h, empty,
    fun _ _ h => False.elim h, fun ⟨_, h, _⟩ => h.1⟩, ?_, ?_, ?_⟩
  · refine ⟨frame (· = true) (fun x y => x = false ∧ y = true), ⟨true, rfl⟩,
      edge, singleton _, fun ⟨_, h, _⟩ => h.2 ⟨false, rfl, h.1⟩⟩
  · exact ⟨frame (· = true) (fun x y => x = true ∧ y = true), ⟨true, rfl⟩,
      fun _ _ h => h.1, singleton _, fun ⟨_, h, _⟩ => h.2 ⟨true, rfl, h.1⟩⟩
  · refine ⟨frame (fun _ => True) (fun _ _ => False), ⟨true, trivial⟩,
      fun _ _ _ => trivial, empty, ?_⟩
    rintro ⟨r, _, uniq⟩
    have both (x : Bool) : x = r := uniq x ⟨trivial, fun ⟨_, h⟩ => h⟩
    cases (both false).trans (both true).symm

end FoundationsAudit
#print axioms FoundationsAudit.second_way_reduced
#print axioms FoundationsAudit.second_way_deletions
#print axioms FoundationsAudit.unity_iff_unique_first
#print axioms FoundationsAudit.two_rites

#print axioms FoundationsAudit.uniqueness_deletions
