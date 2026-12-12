import Mathlib.Tactic.Linarith
import Scholasticism.Suarez.IntegratedChange
import Scholasticism.Suarez.IntegratedAccidents
import Scholasticism.Suarez.AccidentsXLVI
import Scholasticism.Suarez.AccidentsXLVII
import Scholasticism.Suarez.AccidentsLIII

import Scholasticism.Suarez.AccidentsXL
import Scholasticism.Suarez.AccidentsXLI
import Scholasticism.Suarez.AccidentsXLII
import Scholasticism.Suarez.AccidentsXLIV
import Scholasticism.Suarez.AccidentsXLV
import Scholasticism.Suarez.AccidentsLI
import Scholasticism.Suarez.AccidentsLII
import Scholasticism.Suarez.AccidentsXLIII
import Scholasticism.Suarez.AccidentsXLVIII
import Scholasticism.Suarez.AccidentsL
import Scholasticism.Suarez.Substances39

namespace Suarez.Integrated.Categories

inductive Body where | tree | fruit deriving DecidableEq
inductive Stage where | before | paired | warmer | moved | turned deriving DecidableEq

def instant : Stage → ℝ
  | .before => -1 | .paired => 0 | .warmer => 1 | .moved => 2 | .turned => 3

def topic : Body → Topic
  | .tree => .tree | .fruit => .fruit

def present (t : Stage) (b : Body) : Prop := (Change.atTime (instant t)).existsHere (topic b)

/-- Additional qualitative individuals. Each heat belongs to its own subject.
    Tree generation draws on an operative quality. Its exercise is read from
    the causal world at the appropriate instant (XLII.3 and XLIII.3–5). -/
inductive Quality where | heat (b : Body) | generativeFaculty deriving DecidableEq

def owner : Quality → Body
  | .heat b => b | .generativeFaculty => .tree

def inheresAt (t : Stage) (q : Quality) (b : Body) : Prop := present t b ∧ owner q = b

def generativeExercise (t : Stage) (b : Body) : Prop :=
  (Change.atTime (instant t)).produces (topic b) .fruit

theorem persisting_faculty_and_exercised_cause :
    inheresAt .paired .generativeFaculty .tree ∧ generativeExercise .paired .tree ∧
    (Change.atTime (instant .paired)).properCause .tree .fruit ∧
    inheresAt .warmer .generativeFaculty .tree ∧ ¬ generativeExercise .warmer .tree ∧
    sample.materiallySupports .tree .quantity ∧ sample.dependsOn .quantity .tree := by
  have support := inhering_accident_and_subject sample_accident_laws
    (f := .quantity) (s := .tree) ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, support.2.2.2.2.1, support.2.2.2.2.2.2.1⟩ <;>
    simp [inheresAt, present, owner, topic, instant, generativeExercise, World.properCause, Change.atTime, sample]

/-- The readings 1 and 2 denote sampled degrees on a positive rational scale.
    They impose no indivisible least increment (XLVI.1 §§30–40, XLVI.4). -/
def intensity : Stage → Body → ℚ
  | _, .tree => 1
  | .before, .fruit | .paired, .fruit => 1
  | _, .fruit => 2

def realizes (d : ℚ) (t : Stage) (b : Body) : Prop :=
  inheresAt t (.heat b) b ∧ 0 < d ∧ d ≤ intensity t b

def presupposes (high low : ℚ) : Prop :=
  (∀ t b, realizes high t b → realizes low t b) ∧ ∃ t b, realizes low t b ∧ ¬ realizes high t b

def interchangeable (h l : ℚ) : Prop := ∀ t b, realizes h t b ↔ realizes l t b

theorem intensification_retains_the_lower_degree :
    realizes 2 .warmer .fruit ∧ presupposes 2 1 ∧ ¬ interchangeable 2 1 := by
  have ordered : presupposes 2 1 := by
    constructor
    · intro t b high
      exact ⟨high.1, by decide, le_trans (by decide : (1:ℚ) ≤ 2) high.2.2⟩
    · refine ⟨.paired, .fruit, ?_⟩
      simp [realizes, inheresAt, present, instant, owner, topic, intensity, Change.atTime, sample]
  have asymmetric (same : interchangeable 2 1) : ¬ presupposes 2 1 := by
    rintro ⟨_, t, b, low, high⟩
    exact high ((same t b).mpr low)
  refine ⟨?_, Accidents.dm_46_1_ordered_degrees (fun h l : ℚ => l < h)
    presupposes interchangeable 2 1 (fun _ => ordered) asymmetric (by decide)⟩
  simp [realizes, inheresAt, present, instant, owner, topic, intensity, Change.atTime, sample]

/-- Exact likeness in heat uses the current degree on each side. The same
    species of quality can persist when equality of degree ceases (XLII.7,
    XLVI.2 and XLVII.8,11). The absent fruit's numerical profile has force
    only under the presence condition. -/
def equallyWarm (t : Stage) (a b : Body) : Prop :=
  inheresAt t (.heat a) a ∧ inheresAt t (.heat b) b ∧ a ≠ b ∧ intensity t a = intensity t b

theorem relational_predication_varies_while_tree_heat_remains :
    ¬ equallyWarm .before .tree .fruit ∧ equallyWarm .paired .tree .fruit ∧
    ¬ equallyWarm .warmer .tree .fruit ∧ intensity .paired .tree = intensity .warmer .tree ∧
    inheresAt .warmer (.heat .tree) .tree ∧ inheresAt .warmer (.heat .fruit) .fruit := by
  have absent := Accidents.dm_47_8_dependence_on_existing_term
    (present .before) (fun b => inheresAt .before (.heat b) b) (equallyWarm .before)
    (fun a b => present .before a ∧ present .before b) .tree .fruit
    (fun h => ⟨h.1.1, h.2.1.1⟩) And.right
    (by simp [inheresAt, present, instant, topic, Change.atTime, owner, sample])
  exact ⟨absent.2, by simp [equallyWarm, inheresAt, present, instant, topic, owner, intensity, Change.atTime, sample],
    by simp [equallyWarm, intensity], rfl,
    by simp [inheresAt, present, instant, topic, owner, Change.atTime, sample],
    by simp [inheresAt, present, instant, topic, owner, Change.atTime, sample]⟩

/-- XLVII.11 §§10–21. The same species of quality can still ground a
    likeness at unequal intensities. Common genus alone leaves the degree open. -/
inductive Kind where | heat | generative deriving DecidableEq

def kind : Quality → Kind
  | .heat _ => .heat | .generativeFaculty => .generative

def commonSpecies (t : Stage) (a b : Body) : Prop :=
  ∃ q r, inheresAt t q a ∧ inheresAt t r b ∧ kind q = kind r

def commonGenus (t : Stage) (a b : Body) : Prop := ∃ q r, inheresAt t q a ∧ inheresAt t r b

theorem specifically_alike_at_unequal_degrees :
    commonSpecies .warmer .tree .fruit ∧ commonGenus .warmer .tree .fruit ∧
    Body.tree ≠ Body.fruit ∧ ¬ equallyWarm .warmer .tree .fruit := by
  obtain ⟨_, _, unequal, _, treeHeat, fruitHeat⟩ := relational_predication_varies_while_tree_heat_remains
  have same : commonSpecies .warmer .tree .fruit := ⟨_, _, treeHeat, fruitHeat, rfl⟩
  have other : Body.tree ≠ Body.fruit := by decide
  have likeness := Accidents.dm_47_11_generic_and_specific_likeness
    (commonSpecies .warmer) (commonGenus .warmer) (· ≠ ·)
    (fun a b => commonGenus .warmer a b ∧ a ≠ b) .tree .fruit
    (fun ⟨q, r, a, b, _⟩ => ⟨q, r, a, b⟩) id ⟨same, other⟩
  exact ⟨same, likeness.1, likeness.2.2, unequal⟩

/-- In this one-dimensional example the two named endpoints of the fruit can
    exchange places. Its extent and the place occupied by the whole then stay
    fixed, while the parts' order relative to the common axis changes.
    XL.1, LI.1 §§14–21, and LII.1 §§7–11. -/
def center : Stage → Body → Int
  | _, .tree => 0
  | .moved, .fruit | .turned, .fruit => 8
  | _, .fruit => 4

def halfSpan : Body → Int
  | .tree => 2 | .fruit => 1

def tips (t : Stage) (b : Body) : Int × Int :=
  let h := halfSpan b
  let c := center t b
  if t = .turned ∧ b = .fruit then (c+h, c-h) else (c-h, c+h)

def occupied (t : Stage) (b : Body) (point : ℝ) : Prop :=
  ((center t b - halfSpan b : Int) : ℝ) ≤ point ∧ point ≤ ((center t b + halfSpan b : Int) : ℝ)

theorem translation_and_reorientation :
    intensity .warmer .fruit = intensity .moved .fruit ∧ center .warmer .fruit ≠ center .moved .fruit ∧
    (∀ x, occupied .warmer .fruit x ↔ occupied .moved .fruit (x+4)) ∧
    (∀ x, occupied .moved .fruit x ↔ occupied .turned .fruit x) ∧ tips .moved .fruit ≠ tips .turned .fruit := by
  refine ⟨rfl, by decide, ?_, fun _ => Iff.rfl, by decide⟩
  intro x
  change (3 ≤ x ∧ x ≤ 5) ↔ (7 ≤ x+4 ∧ x+4 ≤ 9)
  constructor <;> rintro ⟨left, right⟩ <;> constructor <;> linarith

/-- LIII.1 §§3–7 and LIII.2 §§2–5. A ribbon placed on the tree is an
    artificial ornament. The modeled intrinsic profile (heat, extent, local
    presence, and arrangement) of the wearer stays fixed. -/
inductive LocalObject where | body (b : Body) | ribbon deriving DecidableEq

def ribbonCoordinate : Stage → Int
  | .turned => 0 | _ => 16

def wornAt (t : Stage) (wearer ornament : LocalObject) : Prop :=
  ∃ b, wearer = .body b ∧ ornament = .ribbon ∧ present t b ∧ ribbonCoordinate t = center t b

def intrinsicProfile (t : Stage) : LocalObject → ℚ × Int × Int × (Int × Int)
  | .body b => (intensity t b, halfSpan b, center t b, tips t b)
  | .ribbon => (0, 1, ribbonCoordinate t, (ribbonCoordinate t-1, ribbonCoordinate t+1))

theorem extrinsic_adornment_of_tree :
    ¬ wornAt .moved (.body .tree) .ribbon ∧ wornAt .turned (.body .tree) .ribbon ∧
    intrinsicProfile .moved (.body .tree) = intrinsicProfile .turned (.body .tree) ∧
    ¬ (∀ s t, intrinsicProfile s (.body .tree) = intrinsicProfile t (.body .tree) →
      (wornAt s (.body .tree) .ribbon ↔ wornAt t (.body .tree) .ribbon)) := by
  let wearer := LocalObject.body .tree
  have bare : ¬ wornAt .moved wearer .ribbon := by simp [wornAt, wearer, center, ribbonCoordinate]
  have dressed : wornAt .turned wearer .ribbon := by
    refine ⟨.tree, rfl, rfl, ?_, rfl⟩
    simp [present, Change.atTime, sample, topic, instant]
  have fixed : intrinsicProfile .moved wearer = intrinsicProfile .turned wearer := by decide
  have result := Accidents.dm_53_1_clothing_as_extrinsic_form
    (fun w => intrinsicProfile .moved w ≠ intrinsicProfile .turned w)
    (fun a w => wornAt .turned w a) (wornAt .turned)
    (fun w a => ∀ s t, intrinsicProfile s w = intrinsicProfile t w → (wornAt s w a ↔ wornAt t w a))
    .ribbon wearer ⟨dressed, fun changed => changed fixed⟩ id
    (fun determined wears stable => bare ((determined .moved .turned stable).mpr wears))
  exact ⟨bare, result.1, fixed, result.2⟩

/-- XL.6 §§1–2, 5–11 and XLI.4 §§4–6, 9–14. Changing line length leaves one
    dimensional species. Counting the present bodies gives one before the fruit
    exists and two at its generation. The point at an interval's end has dimension zero. -/
def unitsAt : Stage → List Body
  | .before => [.tree] | _ => [.tree, .fruit]

theorem counted_iff_present (s : Stage) (b : Body) : b ∈ unitsAt s ↔ present s b := by
  cases s <;> cases b <;> simp [unitsAt, present, instant, Change.atTime, sample, topic]

inductive SpatialMeasure where
  | endpoint | line (lengthCode : Nat) | surface | solid | count (s : Stage)
  deriving DecidableEq

/-- The line length is the successor of its code. The species of a line is
    fixed by dimension. The species of a number is fixed by the unit count. -/
def measureSpecies : SpatialMeasure → Sum Nat Nat
  | .endpoint => .inl 0 | .line _ => .inl 1 | .surface => .inl 2 | .solid => .inl 3
  | .count s => .inr (unitsAt s).length

def dimension : SpatialMeasure → Nat
  | .line _ => 1 | .surface => 2 | .solid => 3 | _ => 0

theorem dimension_and_count_diverge :
    dimension (.line 1) = 1 ∧ dimension .endpoint = 0 ∧
    measureSpecies (.line 1) = measureSpecies (.line 3) ∧
    measureSpecies (.line 1) ≠ measureSpecies .surface ∧ measureSpecies .surface ≠ measureSpecies .solid ∧
    measureSpecies (.count .before) ≠ measureSpecies (.count .paired) := by
  let same := fun a b => measureSpecies a = measureSpecies b
  have invariance (a b : SpatialMeasure) (h : same a b) :
      (2 ≤ dimension a ↔ 2 ≤ dimension b) ∧ (3 ≤ dimension a ↔ 3 ≤ dimension b) := by
    cases a <;> cases b <;> simp_all [same, measureSpecies, dimension]
  have dims := Accidents.dm_40_6_dimensional_species
    (fun x => 2 ≤ dimension x) (fun x => 3 ≤ dimension x)
    (fun x => 0 < dimension x) (fun x => 0 < dimension x) same
    (.line 1) .surface .solid .endpoint invariance (by decide) (by decide) (by decide)
    (fun _ => Iff.rfl) (by decide)
  let numbered := fun n => ∃ s, n = SpatialMeasure.count s
  let linear := fun n => ∃ r, n = SpatialMeasure.line r
  let quantities := fun n => 0 < dimension n ∨ numbered n
  have types := Accidents.dm_41_4_coordination_of_quantities quantities (fun x => 0 < dimension x)
    numbered linear (· = .surface) (· = .solid) (fun n => ∃ s, measureSpecies n = .inr (unitsAt s).length)
    (fun a b => linear a ∧ linear b ∧ a ≠ b) (fun a b => dimension a = 1 ∧ dimension b = 1)
    same (fun a b => ∃ s t, a = .count s ∧ b = .count t ∧ (unitsAt s).length ≠ (unitsAt t).length)
    same (.line 1) (.line 1) (.line 3) (.count .before) (.count .paired) id
    (fun _ => Or.inl ⟨1, rfl⟩) (fun ⟨s, h⟩ => ⟨s, by cases h⟩)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
    (by rintro ⟨s, t, hs, ht, differing⟩ eq; cases hs; cases ht; exact differing (Sum.inr.inj eq))
  exact ⟨rfl, rfl, types.2.1 ⟨⟨1, rfl⟩, ⟨3, rfl⟩, by decide⟩, dims.2.1, dims.2.2.2,
    types.2.2 ⟨.before, .paired, rfl, rfl, by decide⟩⟩

/-- XLIV.10 §§9–17. A rational observer practises counting the same two objects.
    The source strength k stays fixed. The illustrative learning law makes
    readiness increase until it reaches k. Suárez presents this kind of growth
    through equal acts as probable. No habit is attributed to the tree or fruit. -/
def countingReadiness (k n : Nat) := min n k

theorem equal_counting_practice (k n : Nat) (unsaturated : n < k) :
    (unitsAt .paired).length = (unitsAt .warmer).length ∧
    countingReadiness k n < countingReadiness k (n+1) ∧ ¬ k < countingReadiness k (n+1) := by
  let actStrength := fun _ : Nat => k
  have improved := Accidents.dm_44_10_two_senses_of_growth
    (fun i => actStrength i = actStrength (i+1)) (fun i => i < k)
    (fun i => countingReadiness k i < countingReadiness k (i+1))
    (fun i => actStrength i < actStrength (i+1)) (fun i => k < countingReadiness k (i+1)) n
    (fun h => by simp [countingReadiness, Nat.min_eq_left (Nat.succ_le_of_lt h.2), Nat.min_eq_left h.2.le])
    (fun h => Nat.not_lt_of_ge h.ge)
    (fun exceeds => False.elim ((Nat.not_lt_of_ge (Nat.min_le_right (n+1) k)) exceeds))
    ⟨rfl, unsaturated⟩
  exact ⟨rfl, improved⟩

/-- XLV.2 §§4–10, 14–20 and XLV.4 §§3–8, 13–16. This illustrative natural
    mixture allows heat and cold at imperfect degrees. An absence of heat
    supplies a privative extreme, whereas cold is a positive quality.
    The bound in this example is a law of the natural mixture. -/
inductive Extreme where | heat | cold | absenceOfHeat deriving DecidableEq

def positivePair (a b : Extreme) := a ≠ .absenceOfHeat ∧ b ≠ .absenceOfHeat
def extremesApart (a b : Extreme) := (a = .heat ∧ b = .cold) ∨ (a = .cold ∧ b = .heat)
def degreeAt (e : Extreme) (h c : ℚ) := match e with
  | .heat => h | .cold => c | .absenceOfHeat => 0

def excludesFull (a b : Extreme) :=
  ∀ h c : ℚ, 0 ≤ h → 0 ≤ c → h+c ≤ 2 → ¬ (degreeAt a h c = 2 ∧ degreeAt b h c = 2)

def strictlyContrary (a b : Extreme) := positivePair a b ∧ extremesApart a b ∧ excludesFull a b

theorem contrariety_and_privative_absence :
    strictlyContrary .heat .cold ∧ ¬ strictlyContrary .heat .absenceOfHeat ∧
    (∃ h c : ℚ, 0 < h ∧ 0 < c ∧ h+c ≤ 2 ∧ h = intensity .paired .fruit) := by
  have expulsion : excludesFull .heat .cold := by
    intro h c _ _ bound both
    change h = 2 ∧ c = 2 at both
    linarith [both.1, both.2]
  have privative := Accidents.dm_45_2_strict_contrariety strictlyContrary positivePair extremesApart excludesFull
    (fun a b => ¬ excludesFull a b ∧ ¬ extremesApart a b) (fun _ b => b = .absenceOfHeat)
    .heat .absenceOfHeat id And.left (fun _ hp => hp.2 rfl) (Or.inr rfl)
  exact ⟨⟨by simp [positivePair], Or.inl ⟨rfl, rfl⟩, expulsion⟩, privative,
    1, 1, by decide, by decide, by norm_num, rfl⟩

/-- XXXIX.1 §§8–9, 17–19 and XLII.1 §§4–8. Extension and warmth can both
    be settled intrinsic absolute determinations of the same actual body.
    That division of accidents does not identify their highest genus. -/
inductive Classification where | warmth | size | categoryQuality | categoryQuantity deriving DecidableEq

def intrinsicReading (a : Classification) : Prop :=
  (a = .warmth ∧ inheresAt .paired (.heat .tree) .tree) ∨
  (a = .size ∧ sample.isBorneBy .quantity .tree)

def inHighest (a k : Classification) : Prop :=
  intrinsicReading a ∧ ((a = .warmth ∧ k = .categoryQuality) ∨ (a = .size ∧ k = .categoryQuantity))

theorem intrinsic_predication_does_not_determine_genus :
    ¬ (∀ a b k l, (intrinsicReading a ∧ intrinsicReading b) → inHighest a k → inHighest b l → k = l) := by
  have heat : intrinsicReading .warmth := Or.inl ⟨rfl, by simp [inheresAt, owner, present, instant, Change.atTime, topic, sample]⟩
  have size : intrinsicReading .size := Or.inr ⟨rfl, rfl, rfl⟩
  let absolute := fun a : Classification => a = .warmth ∨ a = .size
  have quality := Accidents.dm_42_1_absolute_perfection (fun a => inHighest a .categoryQuality)
    intrinsicReading absolute (· = .size) (fun a => intrinsicReading a ∧ absolute a)
    (fun a => ¬ absolute a) (fun a => ¬ intrinsicReading a) .warmth
    (by simp [inHighest, absolute, heat]) id id id
  exact DMXXXIX.categorical_immediacy_with_crosscutting_divisions inHighest
    (fun a b => intrinsicReading a ∧ intrinsicReading b) .warmth .size .categoryQuality .categoryQuantity
    (quality.1 ⟨⟨heat, Or.inl rfl⟩, by decide⟩) ⟨size, Or.inr ⟨rfl, rfl⟩⟩ (by decide) ⟨heat, size⟩

/-- LI.1 §§14–21, LII.1 §§7–11 and LIII.1 §§3–7. The same local data support
    three comparisons. Fruit translation alters its local presence while its
    extent persists. Turning changes the order of tips inside the very same
    interval. The tree acquires adornment with its entire recorded profile fixed. -/
def samePlace (b : Body) (s t : Stage) := ∀ x, occupied s b x ↔ occupied t b x
def sameOrder (b : Body) (s t : Stage) := tips s b = tips t b
def sameExtent (b : Body) (s t : Stage) :=
  ∀ x, occupied s b x ↔ occupied t b (x + ((center t b - center s b : Int) : ℝ))

theorem location_posture_and_adornment :
    (sameExtent .fruit .warmer .moved ∧ ¬ samePlace .fruit .warmer .moved) ∧
    (samePlace .fruit .moved .turned ∧ ¬ sameOrder .fruit .moved .turned) ∧
    (intrinsicProfile .moved (.body .tree) = intrinsicProfile .turned (.body .tree) ∧
      ¬ wornAt .moved (.body .tree) .ribbon ∧ wornAt .turned (.body .tree) .ribbon) ∧
    ¬ (∀ s t, sameExtent .fruit s t → samePlace .fruit s t) ∧
    ¬ (∀ s t, samePlace .fruit s t → sameOrder .fruit s t) := by
  obtain ⟨_, _, shift, rotate, order⟩ := translation_and_reorientation
  have extent : sameExtent .fruit .warmer .moved := shift
  have moved : ¬ samePlace .fruit .warmer .moved := by
    intro fixed
    have atFour := fixed 4
    norm_num [occupied, center, halfSpan] at atFour
  let placeFromExtent := fun b => ∀ s t, sameExtent b s t → samePlace b s t
  let covers := fun (b c : Body) => ∀ x, occupied .moved b x → occupied .moved c x
  let enclosed := fun b => ∃ c, c ≠ b ∧ covers b c
  have presence := Accidents.dm_51_1_intrinsic_local_presence
    (fun b => sameExtent b .warmer .moved) (fun b => ¬ samePlace b .warmer .moved)
    placeFromExtent (fun b => present .moved b ∧ ¬ enclosed b) (present .moved) enclosed .fruit .fruit
    ⟨extent, moved⟩ (fun det equal h => h (det .warmer .moved equal)) id
  let site := fun s => present s .fruit
  let orderFix := fun _ : Stage => ∀ a b, samePlace .fruit a b → sameOrder .fruit a b
  have posture := Accidents.dm_52_1_position_and_presence orderFix
    (fun s => site s ∧ (tips s .fruit).1 ≠ (tips s .fruit).2) site
    (fun s => site s ∧ (tips s .fruit).1 ≠ (tips s .fruit).2)
    (fun s => (tips s .fruit).1 ≠ (tips s .fruit).2) site site
    (fun _ a b => samePlace .fruit a b) (fun _ a b => ¬ sameOrder .fruit a b)
    (fun _ a b => ¬ sameOrder .fruit a b) .moved .moved .turned .turned
    ⟨rotate, order⟩ id (fun determines eq rearranged => rearranged (determines .moved .turned eq))
    And.left And.right id
  obtain ⟨bare, clothed, fixed, _⟩ := extrinsic_adornment_of_tree
  exact ⟨⟨extent, moved⟩, ⟨rotate, posture.1.1⟩, ⟨fixed, bare, clothed⟩, presence.1, posture.1.2⟩

/-- XLIII.3 §§2–6. The substance's form is a remote principle, the faculty
    a proximate principle of this act. A heat that happens to assist growth
    need not have generation as its primary office. -/
inductive Principle where | substantialForm | faculty | auxiliaryHeat deriving DecidableEq

def operativeQuality (x : Principle) : Prop :=
  (x = .faculty ∧ inheresAt .paired .generativeFaculty .tree) ∨
  (x = .auxiliaryHeat ∧ inheresAt .paired (.heat .tree) .tree)

def generatingPower (x : Principle) : Prop :=
  operativeQuality x ∧ x ≠ .substantialForm ∧ x = .faculty

theorem proximate_power_and_incidental_heat :
    generatingPower .faculty ∧ ¬ generatingPower .substantialForm ∧ ¬ generatingPower .auxiliaryHeat ∧
    generativeExercise .paired .tree ∧ ¬ generativeExercise .warmer .tree := by
  have criterion (p : Principle) := Accidents.dm_43_3_proximate_operative_principle
    generatingPower operativeQuality (· ≠ .substantialForm) (· = .faculty)
    (· = .substantialForm) (· = .auxiliaryHeat) p Iff.rfl
    (fun eq notForm => notForm eq) (by rintro rfl; decide)
  obtain ⟨faculty, produces, _, _, ceased, _⟩ := persisting_faculty_and_exercised_cause
  exact ⟨⟨Or.inl ⟨rfl, faculty⟩, by decide, rfl⟩, criterion _ (Or.inl rfl),
    criterion _ (Or.inr rfl), produces, ceased⟩

/-- XLVIII.1 §§14–20. The production requires its source whenever it is
    exercised. Its term can endure when that source has ceased to operate.
    L.2 §§10–16 distinguishes first existence from subsequent perseverance. -/
inductive CausalReading where | entity (x : Topic) | exercise (e : Change.Exercise)

def obtainsAt (t : ℝ) : CausalReading → Prop
  | .entity x => (Change.atTime t).existsHere x | .exercise e => Change.occurs e t

def fromAt (t : ℝ) (a : CausalReading) (s : Topic) : Prop :=
  match a with
  | .entity x => (Change.atTime t).dependsOn x s
  | .exercise e => Change.proceedsFrom e s

theorem action_requires_generator_while_term_endures :
    CausalReading.exercise .generateFruit ≠ .entity .fruit ∧
    (∀ t, obtainsAt t (.exercise .generateFruit) → fromAt t (.exercise .generateFruit) .tree) ∧
    (obtainsAt 0 (.entity .fruit) ∧ ¬ Change.perseveres .fruit 0) ∧
    (obtainsAt 1 (.entity .fruit) ∧ Change.perseveres .fruit 1 ∧ ¬ fromAt 1 (.entity .fruit) .tree) := by
  let needs := fun a : CausalReading => ∀ t, obtainsAt t a → fromAt t a .tree
  let intermittentlyIndependent := fun a : CausalReading => ∃ t, obtainsAt t a ∧ ¬ fromAt t a .tree
  have depends : needs (.exercise .generateFruit) := fun _ _ => Or.inr ⟨rfl,rfl⟩
  have later : obtainsAt 1 (.entity .fruit) ∧ ¬ fromAt 1 (.entity .fruit) .tree := by
    simp [obtainsAt, fromAt, Change.atTime, sample]
  have distinction := Accidents.dm_48_1_action_as_dependence
    (fun a _ => a = .exercise .generateFruit) (fun a _ => a = .exercise .generateFruit ∧ needs a)
    (fun a _ => needs a) (fun a _ => intermittentlyIndependent a)
    (.exercise .generateFruit) (.entity .tree) (.entity .fruit) (fun h => ⟨h,depends⟩) And.right
    (fun ⟨t, lives, independent⟩ applied => independent (applied t lives)) ⟨rfl, 1, later⟩
  let prior := fun t : ℝ => ∃ u, u < t ∧ obtainsAt u (.entity .fruit)
  have atFirst : obtainsAt 0 (.entity .fruit) := by simp [obtainsAt, Change.atTime, sample]
  have first := Accidents.dm_50_2_perseverance_in_existence (· = 0) (fun t => obtainsAt t (.entity .fruit))
    prior (Change.perseveres .fruit) (0 < ·) 0
    (fun _ => ⟨atFirst, fun ⟨u, h, actual⟩ => (not_le_of_gt h) (actual.2 rfl)⟩)
    (fun ⟨u, before, through⟩ => ⟨u, before, through u le_rfl before.le⟩)
    (fun impossible => False.elim ((lt_irrefl _) impossible))
  exact ⟨distinction, depends, first.1 rfl, later.1,
    (Change.fruit_perseveres_iff 1).mpr (by norm_num), later.2⟩

end Suarez.Integrated.Categories
