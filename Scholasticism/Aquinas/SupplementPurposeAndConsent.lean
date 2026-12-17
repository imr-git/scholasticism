import Scholasticism.Aquinas.SupplementGradesAndNumbersOfFruit

import Scholasticism.Aquinas.VirginityAndPurpose

namespace Aquinas.Supplement

/-- ST Suppl. 96.5, arg. 1 Does difficulty supply a single scale?. -/
theorem ordering_every_reward_by_remembered_difficulty_would_put_widowhood_first_on_the_objections_premises
    (widow virgin : Nat)
    (reward : Nat → Nat)
    (memory : virgin < widow)
    (scales : ∀ x y, x < y → reward x < reward y)
    : reward virgin < reward widow := scales _ _ memory

/-- ST Suppl. 96.5, arg. 2 Mary as the proposed counterexample. -/
theorem a_marian_counterexample_would_defeat_an_exhaustive_rule_requiring_internal_conflict
    (Person : Type)
    (mary : Person)
    (perfect internallyContested crowned : Person → Prop)
    (marysCase : perfect mary ∧ ¬ internallyContested mary)
    (required : ∀ p, crowned p → internallyContested p)
    : ¬ (∀ p, perfect p → crowned p) := fun h => marysCase.2 (required _ (h _ marysCase.1))

/-- ST Suppl. 96.5, arg. 3 The command to multiply. -/
theorem one_historical_exception_breaks_a_condition_requiring_praiseworthiness_in_every_period
    (Kind : Type)
    (early : Kind)
    (praised : Kind → Prop)
    (crown : Prop)
    (exception : ¬ praised early)
    (universal : crown → (∀ t, praised t))
    : ¬ crown := fun h => exception (universal h early)

/-- ST Suppl. 96.5, arg. 4 Coercion and the agent’s own act. -/
theorem assigning_loss_of_virtue_on_the_basis_of_what_a_persecutor_does_produces_the_objections_conflict
    (injury involuntary moralLoss reward : Prop)
    (caseAssumed : injury ∧ involuntary ∧ reward)
    (equation : injury → involuntary → moralLoss)
    (opposition : moralLoss → ¬ reward)
    : False := opposition (equation caseAssumed.1 caseAssumed.2.1) caseAssumed.2.2

/-- ST Suppl. 96.5, arg. 5 The initial condition. -/
theorem a_natural_starting_condition_shared_by_all_cannot_alone_distinguish_recipients_of_a_special_reward
    (Person : Type)
    (other : Person)
    (bodily awarded : Person → Prop)
    (initial : ∀ p, bodily p)
    (boundary : ¬ awarded other)
    : ¬ (∀ p, bodily p → awarded p) := fun h => boundary (h other (initial other))

/-- ST Suppl. 96.5, arg. 6 What a vow adds. -/
theorem a_vow_requirement_for_one_grade_transfers_to_another_only_if_the_analogy_preserves_that_requirement
    (Kind : Type)
    (widowsFruit virginsCrown : Kind)
    (requiresVow : Kind → Prop)
    (reported : requiresVow widowsFruit)
    (transfer : requiresVow widowsFruit → requiresVow virginsCrown)
    : requiresVow virginsCrown := transfer reported

/-- ST Suppl. 96.5, arg. 7 Necessity and liberty. -/
theorem an_unchosen_condition_without_a_voluntary_purpose_cannot_alone_meet_the_objections_merit_criterion
    (Person : Type)
    (person : Person)
    (condition chosen : Person → Prop)
    (necessity : condition person)
    (absence : ¬ chosen person)
    : ¬ (∀ p, condition p → chosen p) := Aquinas.VirginityAndPurpose.physical_condition_alone_does_not_determine_a_moral_purpose condition chosen person necessity absence

/-- ST Suppl. 96.5, s. c. 1 The gloss on the crown. -/
theorem the_glosss_allocation_of_the_new_song_connects_the_special_crown_to_the_singers
    (Person : Type)
    (follows sings givenSign : Person → Prop)
    (song : ∀ p, follows p → sings p)
    (gloss : ∀ p, sings p → givenSign p)
    : ∀ p, follows p → givenSign p := fun p h => gloss _ (song _ h)

/-- ST Suppl. 96.5, s. c. 2 Isaiah’s promise of a name. -/
theorem the_prophetic_name_promises_a_distinctive_glory_on_the_glosss_reading_of_the_recipients
    (Person : Type)
    (chosen addressed promisedGlory : Person → Prop)
    (recipients : ∀ p, chosen p → addressed p)
    (gloss : ∀ p, addressed p → promisedGlory p)
    : ∀ p, chosen p → promisedGlory p := fun p h => gloss _ (recipients _ h)

/-- ST Suppl. 96.5, co. Three accounts of the special title. -/
theorem unintended_unmarried_life_and_an_unvowed_deliberate_purpose_separate_the_competing_criteria
    (Person : Type)
    (intendedMarriage resolved : Person)
    (condition purpose vowed : Person → Prop)
    (firstCase : condition intendedMarriage ∧ ¬ purpose intendedMarriage)
    (secondCase : purpose resolved ∧ ¬ vowed resolved)
    : ¬ (∀ p, condition p → purpose p) ∧ ¬ (∀ p, purpose p → vowed p) := ⟨Aquinas.VirginityAndPurpose.physical_condition_alone_does_not_determine_a_moral_purpose condition purpose intendedMarriage firstCase.1 firstCase.2,fun h => secondCase.2 (h _ secondCase.1)⟩

/-- ST Suppl. 96.5, ad 1 Curiosity, memory and the title of victory. -/
theorem opposed_sources_of_difficulty_do_not_force_a_single_ranking_of_total_difficulty

    : (3:Nat)+0 > 0+2 ∧ (2:Nat)+0 < 0+3 := by decide

/-- ST Suppl. 96.5, ad 2 Two sources of temptation. -/
theorem freedom_from_internal_inclination_is_compatible_with_resisting_an_external_temptation
    (Person : Type)
    (mary : Person)
    (inward outward contested : Person → Prop)
    (freedom : ¬ inward mary)
    (externalTest : outward mary)
    (sufficientRule : ∀ p, outward p → contested p)
    : ¬ inward mary ∧ contested mary := ⟨freedom,sufficientRule _ externalTest⟩

/-- ST Suppl. 96.5, ad 3 Historical conditions on the comparison. -/
theorem a_change_in_the_ground_of_excellence_permits_different_judgments_under_different_ordinances
    (Kind : Type)
    (innocence later : Kind)
    (added crown : Kind → Prop)
    (standing : ¬ added innocence ∧ added later)
    (rule : ∀ t, crown t ↔ added t)
    : ¬ crown innocence ∧ crown later := ⟨fun h => standing.1 ((rule _).mp h),(rule _).mpr standing.2⟩

/-- ST Suppl. 96.5, ad 4 What the survivor chooses. -/
theorem assault_without_consent_does_not_forfeit_the_victims_purpose_or_its_title
    (Person : Type)
    (survivor : Person)
    (assaulted consented keepsPurpose retained : Person → Prop)
    (caseGiven : assaulted survivor ∧ ¬ consented survivor ∧ keepsPurpose survivor)
    (criterion : ∀ p, keepsPurpose p → ¬ consented p → retained p)
    : assaulted survivor ∧ retained survivor := ⟨caseGiven.1,criterion _ caseGiven.2.2 caseGiven.2.1⟩

/-- ST Suppl. 96.5, ad 5 Matter and chosen form. -/
theorem an_inborn_material_condition_and_a_purpose_ascribed_to_grace_have_different_scopes
    (Person : Type)
    (person : Person)
    (naturalCondition deliberate : Person → Prop)
    (material : naturalCondition person)
    (noChoice : ¬ deliberate person)
    : ¬ (∀ p, naturalCondition p → deliberate p) := Aquinas.VirginityAndPurpose.physical_condition_alone_does_not_determine_a_moral_purpose naturalCondition deliberate person material noChoice

/-- ST Suppl. 96.5, ad 6 The corresponding widow’s case. -/
theorem the_widows_enduring_purpose_can_meet_the_criterion_without_a_vow
    (Person : Type)
    (widow : Person)
    (purpose vowed fruit : Person → Prop)
    (caseGiven : purpose widow ∧ ¬ vowed widow)
    (criterion : ∀ p, purpose p → fruit p)
    : ∃ p, fruit p ∧ ¬ vowed p := ⟨widow,criterion _ caseGiven.1,caseGiven.2⟩

/-- ST Suppl. 96.5, ad 7 The counterfactual choice. -/
theorem two_agents_with_the_same_incapacity_can_differ_in_what_they_would_freely_choose
    (Person : Type)
    (first second : Person)
    (incapable wouldChoose title : Person → Prop)
    (sameBody : incapable first ∧ incapable second)
    (wills : wouldChoose first ∧ ¬ wouldChoose second)
    (criterion : ∀ p, title p ↔ wouldChoose p)
    : incapable first ∧ incapable second ∧ title first ∧ ¬ title second := ⟨sameBody.1,sameBody.2,(criterion _).mpr wills.1,fun h => wills.2 ((criterion _).mp h)⟩

end Aquinas.Supplement
