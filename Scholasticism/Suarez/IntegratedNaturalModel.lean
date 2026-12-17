import Scholasticism.Suarez.IntegratedConstitution
import Scholasticism.Suarez.IntegratedCircumstances

namespace Suarez.Integrated.BodyTopic

/-- In the finite example the first source acts immediately on each actual
    creature. This is a convenient way to check the two XXIX order premises
    in a model. The general system uses the weaker collection and ancestry laws. -/
private theorem first_produces {x : BodyTopic} (h : naturalWorld.existsHere x) (other : x ≠ naturalWorld.god) :
    naturalWorld.produces naturalWorld.god x := by
  cases x with
  | old t => cases t <;> simp_all [naturalWorld, efficientRole, liftRel, liftPred, sample]
  | _ => simp [naturalWorld, efficientRole, liftPred]

private theorem first_unproduced : Unproduced naturalWorld naturalWorld.god := by
  rintro ⟨c, h⟩
  cases c <;> simp_all [naturalWorld, efficientRole, liftPred, liftRel, sample]

private theorem naturalSupply : ImmediateSupply naturalWorld where
  first := first_unproduced
  actualProducer c x := by
    cases c <;> cases x <;> simp [naturalWorld, efficientRole, liftRel, liftPred, sample] <;> aesop
  supplies _ h other := first_produces h other

def naturalAttributes : Attributes BodyTopic where
  divided := naturalWorld.aggregate
  divisible x := x = old .quantity
  representableTo x i := naturalWorld.canExist x ∧ i = naturalWorld.god
  fittingPerfection x p := naturalWorld.existsHere x ∧ (p = x ∨ naturalWorld.isBorneBy p x)
  suitedTo x y := naturalWorld.existsHere x ∧ (x = y ∨ naturalWorld.dependsOn y x)

private theorem real_of_actual (x : BodyTopic) : naturalWorld.existsHere x → naturalWorld.canExist x := by
  cases x with
  | old t => exact sampleSystem.actualReal t
  | _ => exact id

private theorem natural_attributes : AttributeLaws naturalWorld naturalAttributes where
  undivided x := by
    cases x with
    | old t => cases t <;> simp [naturalWorld, naturalAttributes, liftPred, sample]
    | _ => simp [naturalWorld, naturalAttributes, liftPred]
  continuum := ⟨old .quantity, by simp [naturalWorld, liftPred, sample], rfl⟩
  knowable x h := ⟨_, real_of_actual x h, rfl⟩
  perfection x h := ⟨x, h, Or.inl rfl⟩
  bearer _ _ h := h.1
  suitability x h := ⟨x, h, Or.inl rfl⟩

/-- Each actual produced term labels one exercise in this finite example.
    The tree and the first source can cooperate in the exercise terminating
    in the same fruit. -/
def fruitExercises : Exercises naturalWorld BodyTopic where
  proceedsFrom k c := naturalWorld.produces c k
  effect := id
  occurs k := ∃ c, naturalWorld.produces c k
  realizes c x := ⟨fun h => ⟨x, ⟨c, h⟩, h, rfl⟩, fun ⟨_, _, h, rfl⟩ => h⟩

private theorem inheres_cases (f s : BodyTopic) (h : naturalWorld.isBorneBy f s) :
    (f = old .quantity ∧ s = old .tree) ∨ (f = warmth ∧ s = old .fruit) := by
  rcases h with oldPair | newPair
  · left
    cases f <;> cases s <;> simp_all [liftRel, sample]
  · exact Or.inr newPair

def naturalSystem : System naturalWorld naturalAttributes BodyTopic where
  communication := naturalCommunication
  actions := fruitExercises
  actualProducer := naturalSupply.actualProducer
  common := naturalSupply.common
  attributes := natural_attributes
  scope := {
    god_direct := by simp [World.subject, naturalWorld, liftPred, sample]
    god_substance := by simp [World.subject, naturalWorld, liftPred, sample]
    god_outside_categories := by simp [World.subject, naturalWorld, liftPred, sample]
    real_accident := ⟨old .quantity, by simp [naturalWorld, World.subject, liftPred, sample],
      by simp [naturalWorld, World.subject, liftPred, sample]⟩
    mere_aggregate := ⟨old .heap, rfl, by simp [naturalWorld, World.subject, liftPred, sample]⟩ }
  catalogue := ⟨.realBeing, fun _ => Iff.rfl⟩
  actualReal := real_of_actual
  aptitudeReal x := by
    cases x with
    | old t => exact sampleSystem.aptitudeReal t
    | _ => exact id
  intelligibility _ := id
  firstActual := sampleSystem.firstActual
  firstUnproducible := sampleSystem.firstUnproducible
  production c x := by
    cases c <;> cases x <;> simp [naturalWorld, efficientRole, liftRel, liftPred, sample]
    aesop
  presented x := x ≠ old .heap
  aptitude f s := naturalWorld.isBorneBy f s ∨ (f = warmth ∧ s = old .possibleTree)
  intentional x := by
    cases x with
    | old t => cases t <;> simp [naturalWorld, liftPred, sample]
    | _ => simp [naturalWorld, liftPred]
  reception f s h := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := inheres_cases f s h
    all_goals simp [naturalWorld, liftPred, liftRel, sample]
  support _ _ h := naturalConstitution.naturalSupport h

/-- The very body qualified by warmth is reached by the first source of the
    general system. The four sources all ground dependence of that same fruit. -/
theorem four_causes_in_one_order :
    let fruit := old .fruit
    naturalWorld.inScope fruit ∧ ProductionPath naturalWorld naturalWorld.god fruit ∧
    naturalWorld.dependsOn fruit matter ∧ naturalWorld.dependsOn fruit fruitForm ∧
    naturalWorld.dependsOn fruit (old .tree) ∧ naturalWorld.dependsOn fruit propagation ∧
    naturalWorld.dependsOn warmth fruit ∧ ¬ naturalConstitution.essentialPart warmth fruit := by
  obtain ⟨m, f, e, goal, _, _, incidental, _⟩ := fruit_constitution_and_warmth
  have dep := fun c (h : naturalWorld.properCause c (old .fruit)) =>
    (proper_cause_iff_received_dependence naturalSystem.communication _ _).mp h
  have actual := (naturalSystem.production _ _ e).1
  have direct := (real_being_adequate_of_tests naturalSystem.scope naturalSystem.catalogue _).mp
    (naturalSystem.actualReal _ actual)
  exact ⟨direct, (source_identification naturalSystem).1 _ actual,
    dep _ (Or.inl (Or.inl m)), dep _ (Or.inl (Or.inr f)), dep _ (Or.inr (Or.inl e)),
    dep _ (Or.inr (Or.inr goal)), (origin_of_inhering_accident naturalSystem (f := warmth) (b := old .fruit) (Or.inr ⟨rfl, rfl⟩)).2.2.1, incidental⟩

/-- The tree and the first source both produce this fruit, and the fruit bears
    this warmth. Only the first source directly produces the warmth in this
    interpretation. The tree's contribution can still be traced through the fruit. -/
theorem two_producers_of_the_same_bearer :
    let fruit := old .fruit
    let tree := old .tree
    let first := old .god
    naturalWorld.produces tree fruit ∧ naturalWorld.produces first fruit ∧
      naturalWorld.isBorneBy warmth fruit ∧ naturalWorld.materiallySupports fruit warmth ∧
      ¬ naturalWorld.dependsOn warmth tree ∧ naturalWorld.produces first warmth := by
  simp [naturalWorld, materialRole, formalRole, efficientRole, finalRole, liftRel, liftPred, sample]

/-- Treating dependence as the union of the four roles (XII.2–3) leaves
    a distinction between bearing one of those roles and being connected
    by a sequence of them. -/
theorem dependence_fails_transitivity :
    ¬ (∀ x y z, naturalWorld.dependsOn x y → naturalWorld.dependsOn y z →
      naturalWorld.dependsOn x z) := by
  obtain ⟨_, _, _, _, fruitDependsOnTree, _, warmthDependsOnFruit, _⟩ := four_causes_in_one_order
  obtain ⟨_, _, _, _, noEdge, _⟩ := two_producers_of_the_same_bearer
  exact fun transitive => noEdge (transitive warmth (old .fruit) (old .tree) warmthDependsOnFruit fruitDependsOnTree)

end Suarez.Integrated.BodyTopic
