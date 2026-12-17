import Scholasticism.Suarez.CausesXVIII
import Scholasticism.Suarez.CausesXXI
import Scholasticism.Suarez.IntegratedConstitution
import Scholasticism.Suarez.IntegratedChange
import Scholasticism.Suarez.CausesXX

namespace Suarez.Integrated.Creation

open BodyTopic

/-- The generation of the fruit is observed at zero. Its matter is already
    actual. The fruit, its substantial form and its accidental qualifications
    enter the observation together. Time ranges over the reals. -/
def available (t : ℝ) (x : BodyTopic) : Prop :=
  (x = old .fruit ∨ x = fruitForm ∨ x = warmth ∨ x = warmFruit) → 0 ≤ t

def presentRole (t : ℝ) (r : BodyTopic → BodyTopic → Prop) (a x : BodyTopic) : Prop :=
  r a x ∧ available t a ∧ available t x

/-- The portion of matter received in the fruit previously belonged to the
    parent tree. The tree survives the transfer of this portion. -/
def materialAt (t : ℝ) (a x : BodyTopic) : Prop :=
  presentRole t naturalWorld.materiallySupports a x ∨ (t < 0 ∧ a = matter ∧ x = old .tree)

def produces (t : ℝ) (a x : BodyTopic) : Prop :=
  presentRole t naturalWorld.produces a x ∧ (a = old .tree → x = old .fruit → t = 0)

def view (t : ℝ) : World BodyTopic := { naturalWorld with
  actual := fun x => naturalWorld.existsHere x ∧ available t x
  material := materialAt t
  formal := presentRole t naturalWorld.givesFormTo
  efficient := produces t
  finalCause := presentRole t naturalWorld.isEndFor
  inheres := presentRole t naturalWorld.isBorneBy
  dependsOn := fun x a => (materialAt t a x ∨
    presentRole t naturalWorld.givesFormTo a x) ∨ produces t a x ∨ presentRole t naturalWorld.isEndFor a x }

theorem generation_is_constitution : view 0 = naturalWorld := by
  have role (r : BodyTopic → BodyTopic → Prop) : presentRole 0 r = r := by
    funext a x
    simp [presentRole, available]
  have material : materialAt 0 = naturalWorld.materiallySupports := by
    funext a x
    simp [materialAt, role]
  have product : produces 0 = naturalWorld.produces := by
    funext a x
    simp [produces, role]
  simp [view, role, material, product, available, naturalWorld]

/-- On the old topics this is the very same history of existence and
    production as the observation of action and passion in XLVIII–XLIX. -/
theorem restricts_to_change (t : ℝ) (a x : Topic) :
    ((view t).existsHere (old x) ↔ (Change.atTime t).existsHere x) ∧
    ((view t).produces (old a) (old x) ↔ (Change.atTime t).produces a x) := by
  have unproductive : ¬ sample.produces .fruit x := by simp [sample]
  simp [view, produces, presentRole, available, naturalWorld, efficientRole, liftRel, liftPred, Change.atTime]
  constructor
  · rintro ⟨⟨edge, _, ready⟩, stopped⟩
    exact ⟨edge, fun fruit => ⟨ready fruit, fun tree => stopped tree fruit⟩⟩
  · rintro ⟨edge, ready⟩
    refine ⟨⟨edge, ?_, fun fruit => (ready fruit).1⟩, fun tree fruit => (ready fruit).2 tree⟩
    exact fun src => (unproductive (src ▸ edge)).elim

/-- XXI.1, §§5–6, 13–15. Every actually existing creature in a snapshot
    receives positive efficient influence from the first cause then. -/
theorem present_influx (t : ℝ) (x : BodyTopic) :
    (view t).produces (old .god) x ↔ (view t).existsHere x ∧ x ≠ old .god := by
  cases x with
  | old o =>
    cases o <;> simp [view, produces, presentRole, available, naturalWorld,
      efficientRole, liftRel, liftPred, sample]
  | _ => simp [view, produces, presentRole, available, naturalWorld, efficientRole, liftRel, liftPred]

/-- A material subject of the modeled production is already present before
    the terminus arises. The source which supplies the entire material order
    must also supply each such subject. The no-subject test concerns the
    particular production, even if its first source also supplies its matter. -/
def presupposes (t : ℝ) (x m : BodyTopic) : Prop :=
  (view t).materiallySupports m x ∧ ∀ u, u < t → (view u).existsHere m

def supplies (t : ℝ) (a x : BodyTopic) : Prop :=
  (view t).produces a x ∧ ∀ m, presupposes t x m → (view t).produces a m

def withoutSubject (t : ℝ) (a x : BodyTopic) : Prop :=
  supplies t a x ∧ ¬ ∃ m, presupposes t x m

private theorem no_prior_matter (t : ℝ) : ¬ ∃ m, presupposes t matter m := by
  rintro ⟨m, supported, _⟩
  cases m <;> simp [view, materialAt, presentRole, naturalWorld, materialRole, liftRel] at supported

private theorem matter_present (t : ℝ) : (view t).existsHere matter := by
  simp [view, available, naturalWorld, liftPred]

/-- The prime matter in this history is always in an actual substantial
    whole: the relevant portion belongs to the tree before zero and to the
    fruit from generation onwards. -/
theorem matter_in_successive_bodies (t : ℝ) :
    ∃ b, (view t).existsHere b ∧ (view t).substance b ∧ (view t).materiallySupports matter b ∧
      (t < 0 → b = old .tree) ∧ (0 ≤ t → b = old .fruit) := by
  rcases lt_or_ge t 0 with earlier | later
  · refine ⟨old .tree, ?_, ?_, Or.inr ⟨earlier, rfl, rfl⟩, fun _ => rfl, ?_⟩
    · simp [view, naturalWorld, liftPred, available, sample]
    · simp [view, naturalWorld, liftPred, sample]
    · exact fun nonneg => (earlier.not_le nonneg).elim
  · refine ⟨old .fruit, ?_, ?_, Or.inl ⟨fruit_constitution_and_warmth.1, ?_, ?_⟩, ?_, fun _ => rfl⟩
    · simp [view, naturalWorld, liftPred, available, sample, later]
    · simp [view, naturalWorld, liftPred, sample]
    · simp [available]
    · simp [available, later]
    · exact fun negative => (negative.not_le later).elim

/-- XX.1, §§8–16 and XX.5, §§6–11. Prime matter exemplifies production
    without a material subject. In this hypothesis of beginningless duration
    there is an earlier instant of actual matter for every proposed first
    instant. It still receives being at every instant. -/
theorem matter_without_subject_or_first_instant :
    (∀ t, withoutSubject t (old .god) matter ∧ (view t).dependsOn matter (old .god)) ∧
    ¬ ∃ t, (view t).existsHere matter ∧ ∀ u, u < t → ¬ (view u).existsHere matter := by
  constructor
  · intro t
    have eff := (present_influx t matter).mpr ⟨matter_present t, by decide⟩
    have noSubject := no_prior_matter t
    have entire : supplies t (old .god) matter :=
      ⟨eff, fun m hm => (noSubject ⟨m, hm⟩).elim⟩
    have origin := Causes.dm_20_01_origin_of_participated_being
      (fun x a => supplies t a x) (presupposes t) (fun x a => withoutSubject t a x)
      (fun x _ => (view t).producible x) matter (old .god) entire noSubject
      (fun h => Or.inl ⟨h, noSubject⟩) (fun _ => by simp [view, naturalWorld, liftPred])
    exact ⟨origin.1, Or.inr (Or.inl eff)⟩
  · rintro ⟨t, _, first⟩
    exact first (t - 1) (sub_lt_self t zero_lt_one) (matter_present _)

/-- XIII.5, XV.5 and XX.1, §§12–16. The material contributor to this
    generation is the matter identified by the existing hylomorphic account. -/
theorem prior_subject_of_fruit (m : BodyTopic) :
    presupposes 0 (old .fruit) m ↔ m = matter := by
  constructor
  · rintro ⟨h, _⟩
    rw [generation_is_constitution] at h
    cases m with
    | old o => cases o <;> simp [naturalWorld, materialRole, liftRel, sample] at h
    | _ => simp_all [naturalWorld, materialRole, liftRel]
  · rintro rfl
    exact ⟨generation_is_constitution ▸ fruit_constitution_and_warmth.1, fun t _ => matter_present t⟩

/-- XX.1 and XX.4, §§10–17. Even though the first efficient source
    supplies both the generated fruit and its material contributor, this
    generation uses a subject. The tree really produces the fruit and
    fails the stronger test of supplying the presupposed matter as well. -/
theorem creation_and_generation :
    withoutSubject 0 (old .god) matter ∧ supplies 0 (old .god) (old .fruit) ∧
    (view 0).produces (old .tree) (old .fruit) ∧ ¬ supplies 0 (old .tree) (old .fruit) ∧
    (∀ a, ¬ withoutSubject 0 a (old .fruit)) := by
  have generated : (view 0).produces (old .tree) (old .fruit) :=
    generation_is_constitution ▸ fruit_constitution_and_warmth.2.2.1
  have fromFirst : (view 0).produces (old .god) (old .fruit) := by
    rw [generation_is_constitution]
    simp [naturalWorld, efficientRole, liftRel, sample]
  have original := (matter_without_subject_or_first_instant.1 0).1
  have prior := (prior_subject_of_fruit matter).mpr rfl
  refine ⟨original, ⟨fromFirst, fun m hm => (prior_subject_of_fruit m).mp hm ▸ original.1.1⟩, generated, ?_, ?_⟩
  · intro whole
    have impossible := whole.2 matter prior
    rw [generation_is_constitution] at impossible
    simp [naturalWorld, efficientRole, liftRel, liftPred] at impossible
  · exact fun _ claim => claim.2 ⟨matter, prior⟩

/-- XXI.1–3. Throughout each interval from generation onward the first
    source sustains the same fruit. After generation the fruit retains
    its material dependence while its efficient dependence on the tree
    ceases. This distinguishes three kinds of dependence in one history. -/
theorem conservation_after_generation (t : ℝ) (later : 0 < t) :
    (∀ u, 0 ≤ u → u ≤ t → (view u).produces (old .god) (old .fruit)) ∧
    (view t).existsHere (old .fruit) ∧ (view t).dependsOn (old .fruit) matter ∧
    (view t).dependsOn (old .fruit) (old .god) ∧
    ¬ (view t).dependsOn (old .fruit) (old .tree) ∧ Change.perseveres .fruit t := by
  have continuous (u : ℝ) (nonneg : 0 ≤ u) : (view u).produces (old .god) (old .fruit) := by
    apply (restricts_to_change u .god .fruit).2.mpr
    simp [Change.atTime, sample, nonneg]
  have actual := ((present_influx t _).mp (continuous t later.le)).1
  refine ⟨fun u nonneg _ => continuous u nonneg, actual, ?_, Or.inr (Or.inl (continuous t later.le)),
    ?_, (Change.fruit_perseveres_iff t).mpr later⟩
  · exact Or.inl (Or.inl (Or.inl ⟨fruit_constitution_and_warmth.1, by simp [available],
      by simp [available, later.le]⟩))
  · simp [view, materialAt, produces, presentRole, available, naturalWorld, materialRole, formalRole,
      efficientRole, finalRole, liftRel, sample, later.ne']

/-- XVIII.1, §§5–9, 14–17. The activity of the tree is a substantial
    generation in matter. Divine concurrence in precisely that generation
    leaves a real secondary effect and excludes creation by the tree. -/
theorem concurrent_generation_in_matter :
    let w := view 0
    w.produces (old .tree) (old .fruit) ∧
    (∃ b, w.produces (old .tree) b ∧ w.produces (old .god) b) ∧
    ¬ withoutSubject 0 (old .tree) (old .fruit) := by
  let w := view 0
  let generatedIn := fun a b m => (∃ f, naturalConstitution.body m f b) ∧
    w.produces a b ∧ presupposes 0 b m
  let subject := fun a m => ∃ b, w.produces a b ∧ presupposes 0 b m
  have original := creation_and_generation
  have prior := (prior_subject_of_fruit matter).mpr rfl
  have uses : generatedIn (old .tree) (old .fruit) matter :=
    ⟨⟨fruitForm, rfl, rfl, rfl⟩, original.2.2.1, prior⟩
  apply Causes.dm_18_01_secondary_efficiency generatedIn w.produces subject (withoutSubject 0)
    (fun a => ∃ b, w.produces a b ∧ w.produces (old .god) b) (old .tree) matter (old .fruit)
    uses (fun h => h.2.1) (fun h => ⟨_, h.2⟩) _ ⟨_, original.2.2.1, original.2.1.1⟩
  exact fun bare _ => bare.2 ⟨matter, prior⟩

/-- XXI.3, §§4–10. Test the universal claim of a per se efficient
    conserver at every positive time after generation. At the later time
    one even the generator has ceased; the first source is still active. -/
theorem sole_continuing_producer :
    let keeps := fun a b => ∀ t : ℝ, 0 < t → (view t).produces a b
    keeps (old .god) (old .fruit) ∧ ∀ a, keeps a (old .fruit) → a = old .god := by
  let keeps := fun a b => ∀ t : ℝ, 0 < t → (view t).produces a b
  have only (a : BodyTopic) (h : keeps a (old .fruit)) : a = old .god := by
    have atOne := h 1 zero_lt_one
    cases a with
    | old actor =>
      cases actor <;> simp_all [view, produces, presentRole, naturalWorld, efficientRole, liftRel, liftPred, sample]
    | _ => simp [view, produces, presentRole, naturalWorld, efficientRole, liftRel, liftPred] at atOne
  apply Causes.dm_21_03_substantial_conservation (fun b => naturalWorld.substance b ∧ b ≠ old .god) keeps
    (fun a _ => a = old .tree) (fun a _ => a ≠ old .god ∧ a ≠ old .tree) (old .fruit) (old .god)
  · simp [naturalWorld, liftPred, sample]
  · exact fun _ t later => (conservation_after_generation t later).1 t later.le le_rfl
  · intro a _
    by_cases first : a = old .god
    · exact Or.inl first
    · by_cases tree : a = old .tree
      · exact Or.inr (Or.inl tree)
      · exact Or.inr (Or.inr ⟨first, tree⟩)
  · rintro _ rfl kept
    cases only _ kept
  · exact fun a h kept => h.1 (only a kept)

end Suarez.Integrated.Creation
