import Scholasticism.Aquinas.MoralAnger
import Scholasticism.Aquinas.TheDogThatSeesAHare

namespace Aquinas.WhatAngerHearsFromReason

/-- Comparing a proposed response with an injury is an act of reason. The agent can make that comparison and exceed the measure due. -/
theorem a_comparison_of_redress_can_be_present_when_its_measure_is_excessive
    {A : Type} (p : A) (angry seeks compares reasons : A → Prop) (chosen due : A → Nat)
    (passion : angry p) (redress : ∀ x, angry x → seeks x)
    (comparison : ∀ x, seeks x → compares x) (intellect : ∀ x, compares x → reasons x)
    (excess : due p < chosen p) :
    (compares p ∧ reasons p) ∧ ¬ chosen p ≤ due p ∧ ¬ (∀ x, angry x → chosen x ≤ due x) := by
  have act := MoralAnger.anger_presupposes_a_comparison angry seeks compares reasons p passion redress comparison intellect
  have beyond := Nat.not_le_of_gt excess
  exact ⟨⟨comparison p (redress p passion), act⟩, beyond, fun all => beyond (all p passion)⟩

/-- The two cases have the same announcement and the same sensitive movement. Only one has a command carried through the will. -/
theorem hearing_of_an_injury_does_not_imply_a_command_to_give_way_to_anger :
    ∃ reports commands wills sensitive obeys : Bool → Prop,
      (∀ p, reports p ∧ sensitive p) ∧ (∀ p, obeys p ↔ commands p ∧ wills p ∧ sensitive p) ∧
      (commands true ∧ wills true ∧ obeys true) ∧
      (reports false ∧ sensitive false ∧ ¬ commands false ∧ ¬ wills false ∧ ¬ obeys false) := by
  refine ⟨fun _ => True, fun p => p = true, fun p => p = true, fun _ => True, fun p => p = true, ?_⟩
  decide

/-- I–II.40.3 supplies the distinction between the source of the instinct and the creature which exercises it. Aquinas here extends the likeness to both inward and outward movements. -/
theorem a_divinely_directed_animal_can_resemble_rational_motion_inwardly_and_outwardly
    {A : Type} (animal director : A) (beast instinct guided principal orders rational seeks foresees : A → Prop)
    (instills : A → A → Prop) (inward outward reasons : A → Prop) (creature : beast animal)
    (gift : ∀ x, beast x → instills director x) (knows : foresees director)
    (rule : ∀ x, instills director x → instinct x) (move : ∀ x, instinct x → guided x)
    (plan : ∀ x, principal x → orders x) (intellect : ∀ x, orders x → rational x)
    (brute : ∀ x, beast x → ¬ rational x) (anticipation : ∀ x, foresees x → rational x)
    (seeking : seeks animal) (likeness : ∀ x, guided x → inward x ∧ outward x)
    (judgment : ∀ x, reasons x → rational x) :
    (instills director animal ∧ animal ≠ director) ∧ (inward animal ∧ outward animal) ∧
    ¬ reasons animal ∧ ¬ (∀ x, inward x ∧ outward x → reasons x) := by
  have source := TheDogThatSeesAHare.the_foreseeing_director_and_the_animal_which_seeks_food_can_be_distinguished
    animal director beast instinct guided principal orders rational seeks foresees instills creature gift knows rule move
    plan intellect brute anticipation seeking
  have both := likeness animal source.2.1.1
  have lacks := fun h : reasons animal => brute animal creature (judgment animal h)
  exact ⟨⟨source.1.2, source.2.2.2⟩, both, lacks, fun all => lacks (all animal both)⟩

inductive JudgmentState | intact | impeded | suspended
  deriving DecidableEq

def canAppraise : JudgmentState → Bool
  | .intact | .impeded => true
  | .suspended => false

def canApplyMeasure : JudgmentState → Bool
  | .intact => true
  | .impeded | .suspended => false

/-- A model of the distinction attributed to the Problems. The remains of judgment can be impaired. Its total suspension would remove a condition of human anger in the example. -/
theorem an_impediment_that_preserves_appraisal_and_its_total_loss_have_different_effects
    (anger : JudgmentState → Prop) (needs : ∀ s, anger s → canAppraise s = true)
    (exampleCase : anger .impeded) :
    (canAppraise .intact = true ∧ canApplyMeasure .intact = true) ∧
    (anger .impeded ∧ canAppraise .impeded = true ∧ canApplyMeasure .impeded = false) ∧
    ¬ anger .suspended ∧ ¬ (∀ s, canApplyMeasure s = false → anger s) := by
  have gone : ¬ anger .suspended := fun h => Bool.noConfusion (needs _ h)
  exact ⟨⟨rfl, rfl⟩, ⟨exampleCase, rfl, rfl⟩, gone, fun all => gone (all _ rfl)⟩

/-- A knock is compatible with someone familiar and with a stranger. A response fixed by that first signal alone cannot make the later discrimination in both cases. -/
theorem responding_to_the_first_sound_can_precede_the_information_needed_to_distinguish_a_friend :
    ∃ knocks friend : Bool → Bool, (knocks true = knocks false ∧ friend true ≠ friend false) ∧
    ¬ (∃ identify : Bool → Bool, ∀ visitor, identify (knocks visitor) = friend visitor) := by
  refine ⟨fun _ => true, fun visitor => visitor, ⟨rfl, by decide⟩, ?_⟩
  intro h
  obtain ⟨identify, both⟩ := h
  have incompatible : true = false := (both true).symm.trans (both false)
  contradiction

/-- Naming an opponent does not determine how much punishment the agent proposes. This distinguishes the two features at issue in the printed reading and the apparatus. -/
theorem two_responses_against_the_same_person_can_propose_different_measures
    {Act Person : Type} (against : Act → Person) (amount : Act → Nat) (first second : Act)
    (same : against first = against second) (different : amount first ≠ amount second) :
    first ≠ second ∧ ¬ (∃ measure : Person → Nat, ∀ a, amount a = measure (against a)) := by
  refine ⟨fun eq => different (congrArg amount eq), ?_⟩
  rintro ⟨measure, determines⟩
  exact different ((determines first).trans ((congrArg measure same).trans (determines second).symm))


end Aquinas.WhatAngerHearsFromReason

