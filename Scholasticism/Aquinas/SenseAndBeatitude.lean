import Scholasticism.Aquinas.ExerciseAndContinuity
import Scholasticism.Aquinas.HumanKnowledge

namespace Aquinas.SenseAndBeatitude

/-- I-II.3.3 arg. 1 and ad 1. The embodied act has a sensory
    prerequisite through the phantasm. Necessity here is antecedent. -/
theorem an_embodied_act_of_contemplation_has_a_sensory_prerequisite_through_its_image {E F : Type}
    (mind : E) (nature : F) (understands particular turnsToImage sensed : E → F → Prop)
    (act : understands mind nature) (embodied : ∀ x f, understands x f → particular x f)
    (access : ∀ x f, particular x f → turnsToImage x f)
    (origin : ∀ x f, turnsToImage x f → sensed x f) : turnsToImage mind nature ∧ sensed mind nature := by
  have imageUsed := Aquinas.Prima.embodied_understanding_requires_a_return_to_phantasms
    E F mind nature understands particular turnsToImage act embodied access
  exact ⟨imageUsed, origin _ _ imageUsed⟩

/-- I-II.3.3 arg. 2, ad 2. Aquinas distinguishes connection to the
    universal source of goods from separately requiring every particular
    possession, and requires sufficient supports of present exercise. -/
theorem sufficiency_through_a_common_source_does_not_require_possessing_each_good {G : Type}
    (particular supported possessed needed : G → Prop) (missing : G)
    (source : ∀ g, particular g → supported g) (finite : particular missing) (absent : ¬ possessed missing)
    (enoughHere : ∀ g, needed g → possessed g) :
    (∀ g, particular g → supported g) ∧ ¬ (∀ g, particular g → possessed g) ∧ ¬ needed missing :=
  ⟨source, fun all => absent (all missing finite), fun h => absent (enoughHere _ h)⟩

/-- I-II.3.3 arg. 3 and ad 3. In this life sense serves intellectual
    operation. In the risen person sensory perfection flows from the
    soul's beatitude. These orders have different directions. -/
theorem sensory_and_intellectual_perfection_can_follow_opposite_orders_in_the_two_states {A : Type}
    (sensation contemplation : A) (prepares overflowsTo : A → A → Prop)
    (present : prepares sensation contemplation) (risen : overflowsTo contemplation sensation)
    (asymmetry : ∀ a b, overflowsTo a b → ¬ overflowsTo b a) :
    prepares sensation contemplation ∧ overflowsTo contemplation sensation ∧ ¬ overflowsTo sensation contemplation :=
  ⟨present, risen, asymmetry _ _ risen⟩

/-- I-II.3.3 s.c. A brute animal supplies a counterexample to the
    thesis that possessing sensory operation suffices for beatitude. -/
theorem a_sensing_animal_is_a_counterexample_to_sufficiency_of_sensation {P : Type}
    (animal : P) (senses happy : P → Prop) (sense : senses animal) (limit : ¬ happy animal) :
    ¬ (∀ p, senses p → happy p) := fun all => limit (all _ sense)

/-- I-II.3.3 co. An act that reaches only corporeal objects cannot
    attain the uncreated good. Bodily goods have also been excluded as
    candidates for the ultimate human object. The lines are independent. -/
theorem the_range_of_sensation_and_the_exclusion_of_bodily_ends_both_limit_its_role {A G : Type}
    (a : A) (god : G) (sense essential : A → Prop) (corporeal ultimate : G → Prop)
    (reaches : A → G → Prop) (sensory : sense a)
    (range : ∀ b g, sense b → reaches b g → corporeal g)
    (unionWithGod : ∀ b, essential b → reaches b god) (divine : ¬ corporeal god)
    (bodilyLimit : ∀ g, corporeal g → ¬ ultimate g) :
    ¬ essential a ∧ ∀ g, reaches a g → ¬ ultimate g :=
  ⟨Aquinas.MoralAttainment.sensation_cannot_unite_to_uncreated_good sense essential corporeal reaches
    god a range unionWithGod divine sensory, fun g reached => bodilyLimit g (range a g sensory reached)⟩

/-- I-II.3.3 co. and ad 3. Augustine's promise of a bodily overflow
    gives a consequence of the vision at the resurrection. The consequent
    can genuinely perfect sense without being the mind's means of union. -/
theorem bodily_perfection_at_the_resurrection_can_be_a_consequence_of_union {P : Type}
    (risen united sensoryPerfection dependsOnSense : P → Prop) (person : P)
    (raised : risen person) (attained : united person)
    (overflow : ∀ p, risen p → united p → sensoryPerfection p)
    (direct : ∀ p, risen p → united p → ¬ dependsOnSense p) :
    sensoryPerfection person ∧ ¬ dependsOnSense person ∧
      ¬ (∀ p, sensoryPerfection p → dependsOnSense p) := by
  have body := overflow _ raised attained
  have independent := direct _ raised attained
  exact ⟨body, independent, fun all => independent (all _ body)⟩

end Aquinas.SenseAndBeatitude
