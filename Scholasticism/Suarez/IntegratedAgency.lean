import Scholasticism.Suarez.CausesXIX
import Scholasticism.Suarez.CausesXXIV
import Scholasticism.Suarez.CausesXXV
import Scholasticism.Suarez.CausesXXVI
import Scholasticism.Suarez.CausesXXVII
import Scholasticism.Suarez.IntegratedCauses
import Scholasticism.Suarez.CausesXXII
import Scholasticism.Suarez.CausesXXIII

namespace Suarez.Integrated.Agency

inductive Order where | intention | execution

/-- XXIII.4, §§8–12 and XXVII.2, §§4–7. The good moves the agent in
    intention by moving an act of that agent. Execution runs from producer
    to product. A single directed edge cannot express both explanations. -/
def Prior {α : Type u} (w : World α) : Order → α → α → Prop
  | .intention, g, a => ∃ v, w.produces a v ∧ w.isEndFor g v
  | .execution, a, g => w.produces a g

inductive Item where
  | first | sculptor | timber | design | carve | defer | shaping | figure | contour
  deriving DecidableEq

inductive Choice where | makeNow | wait
  deriving DecidableEq

inductive Stage where | election | completion
  deriving DecidableEq

open Item Choice Stage

def chosen : Choice → Item
  | makeNow => carve
  | wait => defer

def other : Choice → Item
  | makeNow => defer
  | wait => carve

/-- Requisites are already present while the two positive elections remain
    open. The artisan envisages the figure as a beautiful work. -/
def ready (x : Item) : Prop := x = first ∨ x = sculptor ∨ x = timber ∨ x = design

def offered (a x : Item) : Prop := a = sculptor ∧ (x = carve ∨ x = defer)

def elected (h : Choice) (a x : Item) : Prop := a = sculptor ∧ x = chosen h

def joint (h : Choice) (a x : Item) : Prop := offered a x ∧ elected h a x

def executed (h : Choice) (s : Stage) : Prop := h = makeNow ∧ s = completion

def shapedItem (x : Item) : Prop := x = shaping ∨ x = contour ∨ x = figure

def present (h : Choice) (s : Stage) (x : Item) : Prop :=
  ready x ∨ joint h sculptor x ∨ (executed h s ∧ shapedItem x)

def conceives (p a g : Item) : Prop := p = design ∧ a = sculptor ∧ g = figure

def efficient (h : Choice) (s : Stage) (a x : Item) : Prop :=
  (a = first ∧ x ≠ first ∧ present h s x) ∨ joint h a x ∨
  (a = sculptor ∧ executed h s ∧ shapedItem x)

def finalCause (h : Choice) (s : Stage) (g x : Item) : Prop :=
  (g = first ∧ x ≠ first ∧ present h s x) ∨
  (conceives design sculptor g ∧
    ((joint h sculptor carve ∧ x = carve) ∨ (executed h s ∧ x = shaping)))

def matter (h : Choice) (s : Stage) (x y : Item) : Prop :=
  x = timber ∧ executed h s ∧ (y = contour ∨ y = figure)

def form (h : Choice) (s : Stage) (x y : Item) : Prop :=
  x = contour ∧ y = figure ∧ executed h s

/-- An artificial work is the wood considered as shaped. Its mental design
    belongs to the artisan, its realized contour to the shaped timber.
    The first source and its goodness have one referent. -/
def workshop (h : Choice) (s : Stage) : World Item where
  actual := present h s
  real _ := True
  substance x := x = first ∨ x = sculptor ∨ x = timber
  immaterial x := x = first
  categorized x := x ≠ first
  ofReason _ := False
  aggregate _ := False
  direct _ := True
  producible x := x ≠ first
  intelligible x := x ≠ first
  god := first
  material := matter h s
  formal := form h s
  efficient := efficient h s
  finalCause := finalCause h s
  inheres x y := (x = design ∧ y = sculptor) ∨
    (x = contour ∧ y = timber ∧ executed h s) ∨ (joint h sculptor x ∧ y = sculptor)
  dependsOn y x := matter h s x y ∨ form h s x y ∨ efficient h s x y ∨ finalCause h s x y

def communication (h : Choice) (s : Stage) : Communication (workshop h s) where
  principle := (workshop h s).properCause
  givesBeing x y := (workshop h s).dependsOn y x
  characterizes x y := by simp [World.properCause, workshop]; aesop
  reception _ _ := Iff.rfl
  origin x y := by simp [World.properCause, workshop]; aesop

/-- XIX.9, §§3–7 and XXII.4, §§14–21. In each history the alternate
    positive election has sufficient offered concurrence. Only the election
    selected in that history is jointly elicited. -/
theorem elective_concurrence (h : Choice) :
    joint h sculptor (chosen h) ∧ offered sculptor (other h) ∧ ¬ joint h sculptor (other h) := by
  apply Causes.dm_22_04_offer_of_concurrence offered (joint h) (elected h)
  · cases h <;> simp [offered, chosen, other]
  · intro x; rfl
  · cases h <;> simp [elected, chosen, other]

/-- XIX.2 and XIX.9. A single set of antecedent requisites and a single
    representation are compatible with two elections and different products. -/
theorem alternatives_under_same_requisites :
    (∀ x, ready x → (workshop makeNow election).existsHere x ∧ (workshop wait election).existsHere x) ∧
    conceives design sculptor figure ∧
    joint makeNow sculptor carve ∧ joint wait sculptor defer ∧
    (workshop makeNow completion).existsHere figure ∧ ¬ (workshop wait completion).existsHere figure := by
  refine ⟨fun x hx => ⟨Or.inl hx, Or.inl hx⟩, by simp [conceives],
    (elective_concurrence makeNow).1, (elective_concurrence wait).1, ?_⟩
  simp [workshop, present, ready, executed, shapedItem, joint, offered]

/-- XXIII.1, §§7–14 and XXIII.4, §§8–12. At election the intended
    figure can explain the artisan's actual choice before any carving
    has produced the figure. -/
theorem finality_before_completion :
    (workshop makeNow election).produces sculptor carve ∧
    (workshop makeNow election).isEndFor figure carve ∧
    (workshop makeNow election).dependsOn carve figure ∧
    (workshop makeNow election).merelyPossible figure := by
  let w := workshop makeNow election
  have choice := (elective_concurrence makeNow).1
  have caused := Causes.dm_23_04_exercise_of_attraction (joint makeNow)
    (fun x g => joint makeNow sculptor x ∧ x = carve ∧ conceives design sculptor g)
    w.produces w.isEndFor (elected makeNow) sculptor carve figure
    ⟨choice, choice, rfl, by simp [conceives]⟩
    (fun j => Or.inr (Or.inl j)) (fun j => Or.inr ⟨j.2.2, Or.inl ⟨j.1, rfl⟩⟩)
    (fun _ => choice.2)
  have proper : w.properCause figure carve := Or.inr (Or.inr caused.2.1)
  refine ⟨caused.1, caused.2.1, (proper_cause_iff_received_dependence
    (communication makeNow election) figure carve).mp proper, ?_⟩
  simp [World.potentialOnly, workshop, present, ready, joint, offered, executed]

/-- An exemplar regulates production through the artisan whose conception
    represents the product. Actual direction also requires an exercised
    productive power. In XXV.2, §§9–15, this belongs to efficient causality. -/
def directs (w : World Item) (p a g : Item) : Prop :=
  conceives p a g ∧ w.isBorneBy p a ∧ w.produces a g

/-- For this plan and these materials, the artisan produces the intended work
    exactly when its execution has been chosen and completed. Merely having
    the exemplar establishes the same cognitive prerequisite in both histories. -/
theorem execution_criterion (h : Choice) (s : Stage) :
    (directs (workshop h s) design sculptor figure ↔
      joint h sculptor carve ∧ s = completion) ∧
    (directs (workshop h s) design sculptor figure ↔
      (workshop h s).existsHere figure) := by
  cases h <;> cases s <;>
    simp [directs, workshop, conceives, efficient, executed, shapedItem, present, ready,
      joint, offered, elected, chosen]

theorem exemplar_and_reciprocal_priority :
    let w := workshop makeNow completion
    directs w design sculptor figure ∧ w.materiallySupports timber figure ∧ w.givesFormTo contour figure ∧
    ¬ w.givesFormTo design figure ∧ w.isEndFor figure shaping ∧
    Prior w .intention figure sculptor ∧ Prior w .execution sculptor figure ∧
    ¬ Prior w .intention sculptor figure ∧ ¬ Prior w .execution figure sculptor := by
  let w := workshop makeNow completion
  have acts : w.produces sculptor shaping := by simp [w, workshop, efficient, executed, shapedItem]
  have aim : w.isEndFor figure shaping := by simp [w, workshop, finalCause, conceives, executed]
  have work : w.produces sculptor figure := by simp [w, workshop, efficient, executed, shapedItem]
  refine ⟨⟨by simp [conceives], by simp [w, workshop], work⟩, ?_, ?_, ?_, aim,
    ⟨shaping, acts, aim⟩, work, ?_, ?_⟩
  · simp [workshop, matter, executed]
  · simp [workshop, form, executed]
  · simp [workshop, form]
  · rintro ⟨v, _, moved⟩
    simp [w, workshop, finalCause, conceives] at moved
  · simp [Prior, workshop, efficient, joint, offered]

/-- XVIII.1, XXIII.9, §§3–4, 8–10, XXIV.2, §§8, 11–14, and XXVI.3.
    One positive action depends on both efficient agents and on two ends in
    different orders. The artisan's explicit representation is of the figure.
    Ordering the created action to divine goodness adds no dependence to God. -/
theorem source_and_secondary_ends :
    let w := workshop makeNow election
    w.produces first carve ∧ w.produces sculptor carve ∧ w.isEndFor first carve ∧
    w.isEndFor figure carve ∧ ¬ conceives design sculptor first ∧
    (∀ x, ¬ w.dependsOn first x) ∧ Intermediate w sculptor := by
  let w := workshop makeNow election
  have choice := (elective_concurrence makeNow).1
  have actual : present makeNow election carve := Or.inr (Or.inl choice)
  have source : w.produces first carve := Or.inl ⟨rfl, by decide, actual⟩
  have supreme : w.isEndFor first carve := Or.inl ⟨rfl, by decide, actual⟩
  have received : w.produces first sculptor := by simp [w, workshop, efficient, present, ready]
  exact ⟨source, finality_before_completion.1, supreme, finality_before_completion.2.1,
    by simp [conceives], by
      intro x
      simp [workshop, matter, form, efficient, joint, offered, shapedItem, finalCause, executed],
    ⟨⟨first, received⟩, ⟨carve, finality_before_completion.1⟩⟩⟩

/-- XIX.4, §§4–7, 13–15. Actual joint carving excludes a simultaneous
    election to defer. The other history has the very offer needed to omit it. -/
theorem alternate_exercise_with_concurrence :
    (∃ h, offered sculptor carve ∧ ¬ elected h sculptor carve) ∧
    ¬ (joint makeNow sculptor carve ∧ elected makeNow sculptor defer) := by
  apply Causes.dm_19_04_concurrence_and_the_alternative offered
    (fun a v => ∃ h, offered a v ∧ ¬ elected h a v) (joint makeNow) (elected makeNow)
    (fun a _ => elected makeNow a defer) sculptor carve
  · exact (elective_concurrence wait).2.1
  · exact fun offer => ⟨wait, offer, by simp [elected, chosen]⟩
  · exact And.right
  · simp [elected, chosen]

/-- XXIV.2, §§8–10, 13–15. The sculptor's actual election is ordered to
    the first good, although only the figure is explicitly represented in it. -/
theorem order_beyond_explicit_intention :
    let w := workshop makeNow election
    (∃ v, elected makeNow sculptor v ∧ w.isEndFor first v) ∧
    ¬ (∃ v, elected makeNow sculptor v ∧ w.isEndFor first v ∧ conceives design sculptor first) := by
  let w := workshop makeNow election
  let sought := fun a g => ∃ v, elected makeNow a v ∧ w.isEndFor g v
  apply Causes.dm_24_02_ultimate_end_and_created_intention sought sought
    (conceives design) (fun a g => ∃ v, elected makeNow a v ∧ w.isEndFor g v ∧ conceives design a g)
    sculptor figure first
  · exact ⟨carve, (elective_concurrence makeNow).1.2, finality_before_completion.2.1⟩
  · exact fun _ => ⟨carve, (elective_concurrence makeNow).1.2, source_and_secondary_ends.2.2.1⟩
  · simp [conceives]
  · exact fun ⟨_, _, _, considered⟩ => considered

/-- XXV.2, §§9–15. The plan contributes through the efficient activity of
    its bearer. Its efficient contribution and its place outside the artifact
    are established using the same finished work. -/
theorem bearer_of_the_exemplar :
    let w := workshop makeNow completion
    (∃ a, w.isBorneBy design a ∧ w.produces a figure) ∧ ¬ w.givesFormTo design figure := by
  let w := workshop makeNow completion
  apply Causes.dm_25_02_exemplar_and_efficiency (directs w)
    (fun p a => w.isBorneBy p a ∧ w.produces a figure)
    (fun p x => ∃ a, w.isBorneBy p a ∧ w.produces a x)
    (fun p x => w.materiallySupports p x ∨ w.givesFormTo p x) w.givesFormTo design sculptor figure
  · exact exemplar_and_reciprocal_priority.1
  · exact fun directed => directed.2
  · exact fun hz => ⟨sculptor, hz⟩
  · simp [w, workshop, matter, form]
  · exact Or.inr

/-- XXVI.3, §§3–7, 9–13. For each producer of this numerical election
    there is a final cause appropriate to the producer's order. -/
theorem end_for_each_producer (a : Item)
    (edge : (workshop makeNow election).produces a carve) :
    ∃ g, (workshop makeNow election).isEndFor g carve ∧
      ((a = first ∧ g = first) ∨ (a = sculptor ∧ g = figure)) := by
  let w := workshop makeNow election
  let aim := fun b (_ : Item) g => (b = first ∧ g = first) ∨ (b = sculptor ∧ g = figure)
  have agents : a = first ∨ a = sculptor := by
    rcases edge with h | j | h
    · exact Or.inl h.1
    · exact Or.inr j.1.1
    · exact Or.inr h.1
  have found := Causes.dm_26_03_several_causes w.existsHere (fun b x => b = a ∧ w.produces b x)
    (fun g x => w.isEndFor g x ∧ aim a x g) (fun b x g => b = a ∧ aim b x g) carve
    (Or.inr (Or.inl (elective_concurrence makeNow).1)) (fun _ => ⟨a, rfl, edge⟩)
    (fun _ h => agents.elim (fun eq => ⟨first, h.1, Or.inl ⟨h.1.trans eq, rfl⟩⟩)
      (fun eq => ⟨figure, h.1, Or.inr ⟨h.1.trans eq, rfl⟩⟩))
    (by
      intro b g h
      obtain ⟨rfl, directed⟩ := h
      refine ⟨?_, directed⟩
      rcases directed with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact source_and_secondary_ends.2.2.1
      · exact finality_before_completion.2.1)
  obtain ⟨_, g, _, ha⟩ := found
  exact ⟨g, ha⟩

/-- XXVII.2, §§4–7. The design identifies consideration in intention;
    shaping identifies consideration in execution. The two priorities
    recorded with these indices cannot both hold in a single respect. -/
def priorityAt (w : World Item) (x y r : Item) : Prop :=
  (r = design ∧ Prior w .intention x y) ∨ (r = shaping ∧ Prior w .execution x y)

theorem respects_of_artistic_priority :
    let w := workshop makeNow completion
    priorityAt w figure sculptor design ∧ priorityAt w sculptor figure shaping ∧ design ≠ shaping := by
  let w := workshop makeNow completion
  have priors := exemplar_and_reciprocal_priority.2.2.2.2.2
  apply Causes.dm_27_02_reciprocal_causes (Prior w .intention) w.produces
    (priorityAt w) figure sculptor design shaping priors.1 priors.2.1
    (fun h => Or.inl ⟨rfl, h⟩) (fun h => Or.inr ⟨rfl, h⟩)
  intro r h bad
  rcases h with ⟨rfl, _⟩ | ⟨rfl, forward⟩
  · exact (priors.2.2.1 (bad.resolve_right (fun j => by cases j.1)).2)
  · exact priors.2.2.2 forward

end Suarez.Integrated.Agency
