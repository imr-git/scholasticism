import Scholasticism.Aquinas.MoralDaring
import Scholasticism.Aquinas.TheAnchorAndTheEstimateOfStrength
import Scholasticism.Aquinas.TheLimitsOfVulnerability

namespace Aquinas.WhatMakesDangerSeemSurmountable

/-- The navigator of Rhetoric II.5 who has met storms and the novice who misses
the danger can share confidence despite differing in their actual resources. -/
theorem equal_readiness_at_sea_can_arise_from_expertise_or_from_overlooking_weakness
    {P : Type} (sailor novice : P) (trained aided expects interested hopes ready capable : P → Prop)
    (practice : trained sailor) (skill : capable sailor) (untried : ¬ trained novice)
    (weak : ¬ capable novice) (aim : interested novice)
    (skillEstimate : ∀ p, trained p → expects p) (helpEstimate : ∀ p, aided p → expects p)
    (misjudgment : ∀ p, ¬ trained p → expects p) (desire : ∀ p, expects p → hopes p)
    (attempt : ∀ p, hopes p → ready p) :
    (ready sailor ∧ capable sailor) ∧ (ready novice ∧ ¬ capable novice) ∧
    sailor ≠ novice ∧ ¬ (∀ p, ready p → capable p) := by
  have expert := MoralDaring.resources_support_daring_by_expectation trained aided expects hopes ready
    sailor (.inl practice) skillEstimate helpEstimate desire attempt
  have ignorant := TheAnchorAndTheEstimateOfStrength.the_inexperienced_persons_firm_estimate_can_coexist_with_actual_weakness
    novice (fun p => ¬ trained p) expects interested hopes capable untried aim weak misjudgment
    (fun p _ h => desire p h)
  have willing := attempt novice ignorant.1.2.1
  exact ⟨⟨expert,skill⟩,⟨willing,weak⟩,fun eq => weak (eq ▸ skill),fun all => weak (all novice willing)⟩

/-- A threat can be objectively absent, or simply go unrecognized. These
are two distinct ways of removing it from the agent's present apprehension. -/
theorem removal_of_the_danger_and_failure_to_notice_it_can_coincide_in_their_effect_on_fear :
    ∃ threat seen fears : Bool → Prop,
      (¬ threat false ∧ ¬ fears false) ∧ (threat true ∧ ¬ seen true ∧ ¬ fears true) ∧
      (∀ p, fears p → seen p) ∧ ¬ (∀ p, ¬ fears p → ¬ threat p) := by
  refine ⟨fun p => p = true, fun _ => False, fun _ => False, by decide, by decide,
    fun _ h => h, ?_⟩
  intro all
  exact all true (by decide) rfl

/-- The historical explanation of wine invokes bodily expansion and an
inflated self-estimate. An associated defect shared by a comparison case
can be present without either explanatory feature and without the effect. -/
theorem the_associated_defect_alone_does_not_explain_the_two_routes_from_wine_to_daring
    {C : Type} (wine bare : C) (defect dilates magnifies disposed : C → Prop)
    (loss : defect wine ∧ defect bare) (body : dilates wine) (estimate : magnifies wine)
    (bodilyRoute : ∀ c, dilates c → disposed c) (appraisalRoute : ∀ c, magnifies c → disposed c)
    (quiet : ¬ disposed bare) :
    (dilates wine ∧ magnifies wine ∧ disposed wine) ∧
      (defect bare ∧ ¬ dilates bare ∧ ¬ magnifies bare) ∧ ¬ (∀ c, defect c → disposed c) := by
  exact ⟨⟨body,estimate,bodilyRoute wine body⟩,
    ⟨loss.2,fun h => quiet (bodilyRoute bare h),fun h => quiet (appraisalRoute bare h)⟩,
    fun all => quiet (all bare loss.2)⟩

/-- The fire and room analogy holds the available heat fixed. Distribution
over a greater extent can cross a threshold even with the same total. -/
theorem the_room_analogy_compares_extent_while_holding_the_supply_fixed :
    ∃ supply small large minimum : Nat,
      0 < small ∧ small < large ∧ 0 < minimum ∧
      minimum * small ≤ supply ∧ ¬ minimum * large ≤ supply := by
  exact ⟨6,2,4,2,by decide,by decide,by decide,by decide,by decide⟩

/-- Confidence in divine protection can coexist with an objective threat.
What the third reply expressly attributes to the injured person is an estimate
of aid. A confidence so grounded does not itself entail success in the affair. -/
theorem confidence_about_help_for_the_wronged_leaves_open_the_outcome_of_the_affair
    {E : Type} (case_ : E) (opposed sheltered confident afraid wins : E → Prop)
    (danger : opposed case_) (aid : sheltered case_) (trust : ∀ e, sheltered e → confident e)
    (steadfast : ∀ e, confident e → ¬ afraid e) (setback : ¬ wins case_) :
    (opposed case_ ∧ confident case_ ∧ ¬ afraid case_) ∧ ¬ (∀ e, confident e → wins e) := by
  have psalm := TheLimitsOfVulnerability.the_psalmists_confidence_in_protection_can_coexist_with_a_continuing_external_danger
    case_ opposed sheltered confident afraid danger aid trust steadfast
  exact ⟨psalm.1,fun all => setback (all case_ psalm.1.2.1)⟩

/-- Aristotle's wounded animal is a separate example. Pain can move it
toward a danger without the expectation of divine aid offered for the
person who thinks an injustice has been done. -/
theorem the_wounded_animals_response_does_not_require_the_wronged_persons_belief_about_divine_aid :
    ∃ injured expectsHelp stirred advances : Bool → Prop,
      (∀ p, injured p) ∧ (expectsHelp true ∧ advances true) ∧
      (stirred false ∧ advances false ∧ ¬ expectsHelp false) ∧ ¬ (∀ p, advances p → expectsHelp p) := by
  refine ⟨fun _ => True,fun p => p = true,fun p => p = false,fun _ => True,
    fun _ => trivial,by decide,by decide,?_⟩
  intro all
  exact Bool.noConfusion (all false trivial)

end Aquinas.WhatMakesDangerSeemSurmountable
