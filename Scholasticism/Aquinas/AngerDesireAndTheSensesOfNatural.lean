import Scholasticism.Aquinas.WhatAngerHearsFromReason
import Scholasticism.Aquinas.TheFoodDesiredAndTheReasonForDesiringIt

import Scholasticism.Aquinas.EnduringPurposeAndTheDistributionOfDutiesDisputed

namespace Aquinas.AngerDesireAndTheSensesOfNatural

inductive Ground | object | animalLife | rationalSpecies | susceptibleIndividual
  deriving DecidableEq

inductive Movement | anger | desire
  deriving DecidableEq

/-- Records the article's comparisons: objects such as food, shared animal life, rational appraisal, and the ease of arousal in a person of the indicated temperament. -/
def preferred : Ground → Movement
  | .object | .animalLife => .desire
  | .rationalSpecies | .susceptibleIndividual => .anger

def prior (g : Ground) (a b : Movement) : Prop := preferred g = a ∧ a ≠ b

theorem the_object_and_the_three_aspects_of_the_subject_give_two_different_orderings :
    (prior .object .desire .anger ∧ prior .animalLife .desire .anger) ∧
    (prior .rationalSpecies .anger .desire ∧ prior .susceptibleIndividual .anger .desire) ∧
    Ground.animalLife ≠ Ground.rationalSpecies ∧ ¬ (∃ p, ∀ g, preferred g = p) := by
  have first : prior .animalLife .desire .anger := ⟨rfl, by decide⟩
  have second : prior .rationalSpecies .anger .desire := ⟨rfl, by decide⟩
  have unequal := MoralAnger.naturality_depends_on_the_comparison prior .animalLife .rationalSpecies
    .desire .anger first second (fun _ _ _ h k => h.2 (h.1.symm.trans k.1))
  refine ⟨⟨⟨rfl, by decide⟩, first⟩, ⟨second, ⟨rfl, by decide⟩⟩, unequal, ?_⟩
  rintro ⟨p, all⟩
  have incompatible : Movement.desire = Movement.anger := (all .object).trans (all .rationalSpecies).symm
  contradiction

/-- In Ethics VII.6 the desire for food is common, while a special preparation can appeal to just one diner. -/
theorem the_need_to_eat_does_not_make_every_preferred_preparation_a_common_requirement
    {P G : Type} (one other : P) (food prepared : G) (required envisages desires : P → G → Prop)
    (common : ∀ p, required p food) (appeal : envisages one prepared) (extra : ¬ required one prepared)
    (move : ∀ p g, envisages p g → desires p g) (indifferent : ¬ desires other prepared) :
    (required one food ∧ required other food) ∧ food ≠ prepared ∧ one ≠ other ∧
      ¬ (∀ p g, desires p g → required p g) := by
  have reading := TheFoodDesiredAndTheReasonForDesiringIt.a_common_need_can_be_shared_while_a_deliberated_preference_is_personal
    one other food prepared required envisages desires common appeal extra move indifferent
  obtain ⟨g, wants, lacks⟩ := reading.1
  exact ⟨⟨common one, reading.2.2.2⟩, reading.2.1, reading.2.2.1, fun all => lacks (all one g wants)⟩

/-- The rational faculty belongs to human nature. An exercise of it can be natural in that sense while involving a judgment. -/
theorem a_response_can_proceed_through_judgment_and_from_a_power_natural_to_human_beings
    {E : Type} (p : E) (angry seeks compares reasons fromHumanPower automatic : E → Prop)
    (passion : angry p) (redress : ∀ x, angry x → seeks x) (compare : ∀ x, seeks x → compares x)
    (intellect : ∀ x, compares x → reasons x) (human : ∀ x, reasons x → fromHumanPower x)
    (deliberative : ∀ x, compares x → ¬ automatic x) :
    (reasons p ∧ fromHumanPower p ∧ ¬ automatic p) ∧ ¬ (∀ x, fromHumanPower x → automatic x) := by
  have judges := MoralAnger.anger_presupposes_a_comparison angry seeks compares reasons p passion redress compare intellect
  have natural := human p judges
  have mediated := deliberative p (compare p (redress p passion))
  exact ⟨⟨judges, natural, mediated⟩, fun all => mediated (all p natural)⟩

/-- Cajetan on ad 1: a report can awaken anger. Moderation depends on hearing and accepting a further direction. Failing to accept it does not produce calm. -/
theorem hearing_a_wrong_can_be_common_to_an_anger_that_abates_and_one_that_continues
    {E : Type} (first second : E) (reports aroused enjoined heeds calmed : E → Prop)
    (a : reports first ∧ enjoined first ∧ heeds first)
    (b : reports second ∧ enjoined second ∧ ¬ heeds second)
    (stirs : ∀ e, reports e → aroused e)
    (moderates : ∀ e, enjoined e → (calmed e ↔ heeds e)) :
    (aroused first ∧ calmed first) ∧ (aroused second ∧ ¬ calmed second) ∧
    first ≠ second ∧ ¬ (∀ e, enjoined e → ¬ heeds e → calmed e) := by
  have quiet := (moderates first a.2.1).2 a.2.2
  have persists := fun h : calmed second => b.2.2 ((moderates second b.2.1).1 h)
  exact ⟨⟨stirs first a.1, quiet⟩, ⟨stirs second b.1, persists⟩,
    fun eq => b.2.2 (eq ▸ a.2.2), fun all => persists (all second b.2.1 b.2.2)⟩

/-- In Ethics IV.13 Aquinas states different circumstances for a natural inclination to gentleness and a natural inclination to respond to injury. The directed tendencies do not require two species of human nature. -/
theorem an_inclination_to_gentleness_and_an_inclination_to_respond_can_belong_to_the_same_person :
    ∃ suffered inclinedToRespond inclinedToCalm : Bool → Prop,
    (∀ t, suffered t ↔ inclinedToRespond t) ∧ (∀ t, ¬ suffered t ↔ inclinedToCalm t) ∧
    (inclinedToCalm false ∧ inclinedToRespond true) ∧
    ¬ (∀ t, inclinedToCalm t) ∧ ¬ (∀ t, inclinedToRespond t) := by
  refine ⟨fun t => t = true, fun t => t = true, fun t => t = false, ?_⟩
  decide

/-- Sharing a constitutional susceptibility can explain a resemblance among relatives, yet the corresponding act remains contingent in an individual case. -/
theorem a_constitutional_resemblance_need_not_reproduce_a_particular_outburst :
    ∃ disposed erupts : Bool → Prop, (∀ relative, disposed relative) ∧
    (disposed true ∧ erupts true) ∧ (disposed false ∧ ¬ erupts false) ∧
    ¬ (∀ relative, disposed relative → erupts relative) := by
  refine ⟨fun _ => True, fun p => p = true, ?_⟩
  decide

/-- A limited comparison with II–II.152.2 ad 1. All members in the example need nourishment; the goods of generation and of contemplation can be served by different members. -/
theorem nourishment_of_each_person_and_preservation_of_the_species_have_different_scopes :
    ∃ needsFood servesGeneration servesContemplation : Bool → Prop,
    (∀ p, needsFood p) ∧ (∃ p, servesGeneration p) ∧
    (∃ p, needsFood p ∧ servesContemplation p ∧ ¬ servesGeneration p) ∧
    ¬ (∀ p, needsFood p → servesGeneration p) := by
  have distributed := EnduringPurposeAndTheDistributionOfDutiesDisputed.a_community_can_cover_each_of_two_duties_even_when_no_individual_performs_both
  obtain ⟨other, contemplation⟩ := distributed.1 false
  have distinct : ¬ other = true := fun eq => Bool.noConfusion (contemplation.symm.trans eq)
  exact ⟨fun _ => True, fun p => p = true, fun p => p = false, fun _ => trivial,
    distributed.1 true, ⟨other, trivial, contemplation, distinct⟩, fun all => distinct (all other trivial)⟩


end Aquinas.AngerDesireAndTheSensesOfNatural

