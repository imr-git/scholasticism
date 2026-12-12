import Scholasticism.Lombard.AngelicGraceAndPowerArguments
import Scholasticism.Aquinas.KnowledgeOfSingularsAndProvidenceForIndividuals

namespace Aquinas.Prima

/-- ST I. 57.3, arg. 1 The scope of knowing many futures. -/
theorem human_foreknowledge_of_some_future_event_cannot_by_comparison_establish_angelic_foreknowledge_of_every_future
    (Kind : Type)
    (sunrise freeOutcome : Kind)
    (human angelic : Kind → Prop)
    (prediction : human sunrise)
    (orderOfPower : ∀ x, human x → angelic x)
    (outside : ¬ angelic freeOutcome)
    : (angelic sunrise ∧ sunrise ≠ freeOutcome) ∧ ¬ (∀ x, angelic x) := by
  have k := orderOfPower _ prediction
  exact ⟨⟨k,fun e => outside (e ▸ k)⟩,fun all => outside (all _)⟩

/-- ST I. 57.3, arg. 2 The word eternity in the Book of Causes. -/
theorem an_unalterable_substance_need_not_make_every_successive_conception_eternally_present
    (Kind : Type)
    (time aevum eternity : Kind)
    (internal attendant : Kind → Prop)
    (temporal : internal time)
    (stable : ¬ internal aevum)
    (successive : attendant aevum)
    (eternal : ¬ attendant eternity)
    : (aevum ≠ eternity ∧ attendant aevum) ∧ ¬ (∀ x, x = aevum → ¬ attendant x) := by
  have k := aevum_between_time_and_eternity Kind time aevum eternity internal attendant temporal stable successive eternal
  exact ⟨⟨k.2,successive⟩,fun all => all aevum rfl successive⟩

/-- ST I. 57.3, arg. 3 An unchanged form and a changing object. -/
theorem equal_applicability_of_a_universal_form_at_two_times_yields_equal_knowledge_only_if_applicability_is_sufficient_for_both_instances
    (Kind : Type)
    (past present future : Kind)
    (applies knowsInstance : Kind → Prop)
    (neutrality : applies past ∧ applies present ∧ applies future)
    (sufficient : ∀ t, applies t → knowsInstance t)
    : knowsInstance past ∧ knowsInstance present ∧ knowsInstance future := by
  exact ⟨sufficient _ neutrality.1,sufficient _ neutrality.2.1,sufficient _ neutrality.2.2⟩

/-- ST I. 57.3, arg. 4 The inference from a distant place. -/
theorem insensitivity_to_spatial_separation_implies_insensitivity_to_future_time_only_if_the_two_separations_have_the_same_relevance
    (Kind : Type)
    (remote future : Kind)
    (separated known : Kind → Prop)
    (sameConditions : Kind → Kind → Prop)
    (distances : separated remote ∧ separated future)
    (spatial : known remote)
    (transfer : ∀ x y, separated x → separated y → sameConditions x y → known x → known y)
    : (sameConditions remote future → known future) ∧ (¬ known future → ¬ sameConditions remote future) := by
  have k := fun s => transfer _ _ distances.1 distances.2 s spatial
  exact ⟨k,fun n s => n (k s)⟩

/-- ST I. 57.3, s. c. The challenge addressed to the idols. -/
theorem isaiahs_challenge_excludes_a_created_claim_to_the_divine_sign_without_excluding_all_successful_predictions
    (Person : Type)
    (angel : Person)
    (divine hasSign predicts : Person → Prop)
    (proper : ∀ x, hasSign x → divine x)
    (created : ¬ divine angel)
    (prediction : predicts angel)
    : (predicts angel ∧ ¬ hasSign angel) ∧ ¬ (∀ x, predicts x → hasSign x) := by
  have n := fun h => created (proper _ h)
  exact ⟨⟨prediction,n⟩,fun all => n (all _ prediction)⟩

/-- ST I. 57.3, co. The physician and the sunrise. -/
theorem a_usual_recovery_can_ground_a_prognosis_while_a_single_compatible_failure_defeats_causal_certainty
    (Kind : Type)
    (exceptional : Kind)
    (fits recovers : Kind → Prop)
    (recoveries failures : Nat)
    (frequency : failures < recoveries)
    (countercase : fits exceptional ∧ ¬ recovers exceptional)
    : (failures < recoveries ∧ ¬ (∀ c, fits c → recovers c)) ∧ (∃ c, fits c ∧ ¬ recovers c) := by
  exact ⟨⟨frequency,fun law => countercase.2 (law _ countercase.1)⟩,exceptional,countercase⟩

/-- ST I. 57.3, co. A cause that leaves alternatives open. -/
theorem two_results_compatible_with_the_same_observed_cause_defeat_unique_prediction_of_the_contingent_outcome
    (Person Kind : Type)
    (happens fails : Person)
    (observed : Person → Kind)
    (outcome : Person → Prop)
    (same : observed happens = observed fails)
    (openCase : outcome happens ∧ ¬ outcome fails)
    : ¬ (∃ predicts : Kind → Prop, (∀ c, predicts (observed c) ↔ outcome c)) := by
  rintro ⟨p,law⟩
  have a := (law happens).mpr openCase.1
  exact openCase.2 ((law fails).mp (same ▸ a))

/-- ST I. 57.3, co. The second mode and the eternal present. -/
theorem an_event_open_in_its_cause_can_be_known_as_present_to_god_without_being_naturally_certain_to_a_created_knower
    (Person Kind : Type)
    (e : Person)
    (t : Kind)
    (actual eternal divineKnown : Person → Kind → Prop)
    (openCause certain knownCause determined seesPresent : Person → Prop)
    (actuality : actual e t ∧ openCause e)
    (includesTime : ∀ x s, actual x s → eternal x s)
    (divineAct : ∀ x s, eternal x s → divineKnown x s)
    (routes : ∀ x, certain x → (knownCause x ∧ determined x) ∨ seesPresent x)
    (creature : ∀ x, ¬ seesPresent x)
    (openness : ∀ x, openCause x → ¬ determined x)
    : (divineKnown e t ∧ openCause e) ∧ ¬ certain e := by
  have d := future_contingent_known_in_its_presence Person Kind actual eternal divineKnown openCause includesTime divineAct e t actuality.2 actuality.1
  have n := future_contingents_and_knowledge_by_causes Person certain knownCause determined seesPresent routes creature e (openness e actuality.2)
  exact ⟨⟨d.2,d.1⟩,n⟩

/-- ST I. 57.3, ad 1 An intentional cause and a claim to divination. -/
theorem an_announcement_of_ones_own_intended_deed_does_not_establish_access_to_another_individuals_undisclosed_future
    (Person Kind : Type)
    (speaker : Person)
    (own other : Kind)
    (intends announces knowsPlan : Person → Kind → Prop)
    (occurs : Kind → Prop)
    (revealed : Person → Kind → Prop)
    (purpose : intends speaker own)
    (reflexive : ∀ s x, intends s x → knowsPlan s x)
    (report : announces speaker own)
    (fulfilled : occurs own)
    (direct : ¬ revealed speaker own)
    (outside : ¬ knowsPlan speaker other)
    : (knowsPlan speaker own ∧ own ≠ other) ∧ ¬ (∀ s x, announces s x → occurs x → revealed s x) := by
  have k := Lombard.announcing_an_intended_deed_can_give_the_appearance_of_divination_without_a_disclosure_about_someone_elses_future speaker own other intends announces knowsPlan occurs revealed purpose reflexive report fulfilled direct outside
  exact ⟨⟨k.1.1,k.1.2.2.2⟩,k.2.1⟩

/-- ST I. 57.3, ad 2 A created spirit moved through time. -/
theorem successive_acts_of_a_created_spirit_can_coexist_with_a_continuing_contemplation
    (Kind : Type)
    (earlier later : Kind)
    (contemplates performs : Kind → Prop)
    (stable : contemplates earlier ∧ contemplates later)
    (ordered : ¬ performs earlier ∧ performs later)
    : earlier ≠ later ∧ ¬ (∀ s t, contemplates s → contemplates t → (performs s ↔ performs t)) := by
  exact ⟨fun e => ordered.1 (e.symm ▸ ordered.2),fun all => ordered.1 ((all _ _ stable.1 stable.2).mpr ordered.2)⟩

/-- ST I. 57.3, ad 3 The asymmetry lies in the instance. -/
theorem the_same_species_can_be_available_for_a_present_and_a_future_instance_while_only_the_present_instance_now_has_the_represented_nature
    (Kind : Type)
    (present future : Kind)
    (applies instantiated recognizedNow : Kind → Prop)
    (invariant : applies present ∧ applies future)
    (existence : instantiated present ∧ ¬ instantiated future)
    (presentCase : ∀ x, applies x → instantiated x → recognizedNow x)
    (object : ∀ x, recognizedNow x → instantiated x)
    : (recognizedNow present ∧ ¬ recognizedNow future) ∧ ¬ (∀ x, applies x → recognizedNow x) := by
  have n := fun k => existence.2 (object _ k)
  exact ⟨⟨presentCase _ invariant.1 existence.1,n⟩,fun all => n (all _ invariant.2)⟩

/-- ST I. 57.3, ad 4 Why the two distances are unequal. -/
theorem spatial_and_temporal_remoteness_can_differ_in_whether_the_object_presently_exists_to_be_known
    (Kind : Type)
    (remote future : Kind)
    (distant existsNow : Kind → Prop)
    (distance : distant remote ∧ distant future)
    (existence : existsNow remote ∧ ¬ existsNow future)
    : (distant remote ∧ distant future) ∧ ¬ (existsNow remote ↔ existsNow future) ∧ remote ≠ future := by
  exact ⟨distance,fun e => existence.2 (e.mp existence.1),fun e => existence.2 (e ▸ existence.1)⟩

end Aquinas.Prima
