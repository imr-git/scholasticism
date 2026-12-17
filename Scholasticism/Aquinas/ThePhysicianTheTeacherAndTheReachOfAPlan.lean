import Scholasticism.Aquinas.TheOxTheContingentOutcomeAndUniversalCare

namespace Aquinas.Prima

/-- ST I. 103.6, arg. 1 Three offices in the account of Plato. -/
theorem two_dependent_offices_for_mortal_things_and_human_actions_can_be_distinguished_from_the_extent_of_the_first_plan
    (Subject Office : Type)
    (universal individual action : Subject)
    (first heavenly daemon : Office)
    (entrusted : Office → Subject → Prop)
    (appointed : Office → Office → Prop)
    (known : Subject → Prop)
    (duties : entrusted first universal ∧ entrusted heavenly individual ∧ entrusted daemon action)
    (lower : appointed heavenly first ∧ appointed daemon first)
    (plan : ∀ s, known s)
    : (∃ p, appointed p first ∧ entrusted p individual) ∧ (∃ p, appointed p first ∧ entrusted p action) ∧ (known individual ∧ known action) := by
  have h := dependence_of_the_two_lower_providences_on_the_first_does_not_identify_their_distinct_assignments Subject Office universal individual action first heavenly daemon entrusted appointed duties lower
  exact ⟨h.1,h.2.1,plan _,plan _⟩

/-- ST I. 103.6, arg. 2 One agent and many. -/
theorem the_preference_for_one_sufficient_agent_applies_only_if_it_can_produce_every_effect_being_compared
    (Benefit : Type)
    (teachingPower : Benefit)
    (alone throughOthers : Benefit → Prop)
    (given : throughOthers teachingPower)
    (missing : ¬ alone teachingPower)
    : ¬ (∀ g, throughOthers g → alone g) ∧ (∃ g, throughOthers g ∧ ¬ alone g) := by
  exact ⟨fun all => missing (all _ given),⟨_,given,missing⟩⟩

/-- ST I. 103.6, arg. 3 The king’s absence. -/
theorem a_king_who_cannot_be_at_every_place_needs_local_administrators_only_given_the_need_for_someone_present_to_act
    (Place : Type)
    (distant : Place)
    (kingActs ministerActs present : Place → Prop)
    (absent : ¬ present distant)
    (requiresPresence : ∀ p, kingActs p → present p)
    (administration : kingActs distant ∨ ministerActs distant)
    : ministerActs distant ∧ ¬ kingActs distant := by
  have n := fun h => absent (requiresPresence _ h)
  exact ⟨administration.resolve_left n,n⟩

/-- ST I. 103.6, s. c. Augustine’s ordered causes. -/
theorem augustines_sequence_from_lower_bodies_through_higher_agents_to_god_requires_transitivity_for_its_ultimate_reach
    (Being : Type)
    (low subtle rational sinful justRuler god : Being)
    (under : Being → Being → Prop)
    (links : under low subtle ∧ under subtle rational ∧ under sinful justRuler ∧ under justRuler god)
    (branches : rational = justRuler ∨ under rational justRuler)
    (follows : ∀ x y z, under x y → under y z → under x z)
    : under low god ∧ under sinful god := by
  have r := follows _ _ _ links.2.2.1 links.2.2.2
  have g : under rational god := branches.elim (fun eq => eq ▸ links.2.2.2) (fun sub => follows _ _ _ sub links.2.2.2)
  exact ⟨follows _ _ _ links.1 (follows _ _ _ links.2.1 g),r⟩

/-- ST I. 103.6, co. The physician’s knowledge. -/
theorem a_practical_plan_confined_to_universals_misses_a_particular_required_for_the_best_physicians_treatment
    (Detail Agent : Type)
    (detail : Detail)
    (doctor divine : Agent)
    (relevant general : Detail → Prop)
    (knows : Agent → Detail → Prop)
    (best : Agent → Prop)
    (caseFact : relevant detail ∧ ¬ knows doctor detail)
    (universals : ∀ d, general d → knows doctor d)
    (standard : ∀ a d, best a → relevant d → knows a d)
    (perfect : best divine)
    : (¬ best doctor ∧ (∀ d, general d → knows doctor d)) ∧ (∀ d, relevant d → knows divine d) := by
  exact ⟨⟨fun h => caseFact.2 (standard _ _ h caseFact.1),universals⟩,fun d r => standard _ _ perfect r⟩

/-- ST I. 103.6, co. A learner becomes a teacher. -/
theorem teaching_a_pupil_to_teach_communicates_a_second_perfection_inside_the_original_teachers_plan
    (Person : Type)
    (pupil neighbor : Person)
    (planned instructed canTeach : Person → Prop)
    (guides : Person → Person → Prop)
    (plan : ∀ p, planned p)
    (lesson : instructed pupil)
    (formation : ∀ p, instructed p → canTeach p)
    (practice : ∀ p, canTeach p → guides p neighbor)
    (two : pupil ≠ neighbor)
    : (planned neighbor ∧ guides pupil neighbor) ∧ (∃ x, x ≠ pupil ∧ guides pupil x) ∧ instructed pupil := by
  have h := immediate_providence_and_delegated_execution_are_compatible Person pupil neighbor planned instructed canTeach guides plan lesson formation practice
  exact ⟨h,⟨neighbor,two.symm,h.2⟩,lesson⟩

/-- ST I. 103.6, ad 1 What Aquinas rejects in the threefold division. -/
theorem the_exclusion_of_particulars_from_the_first_plan_is_incompatible_with_immediate_design_even_if_their_execution_is_delegated
    (Work : Type)
    (task : Work)
    (assigned foreseen executed : Work → Prop)
    (plan : foreseen task)
    (office : assigned task)
    (action : ∀ w, assigned w → executed w)
    : (foreseen task ∧ executed task) ∧ ¬ (∀ w, executed w → ¬ foreseen w) := by
  have h := a_ruler_who_plans_the_work_executed_by_a_minister_has_no_defect_of_ignorance_on_that_account Work task assigned foreseen executed plan office action
  exact ⟨⟨plan,action _ office⟩,h⟩

/-- ST I. 103.6, ad 2 Counting the cause among the goods conferred. -/
theorem doing_everything_without_a_secondary_cause_would_remove_the_created_perfection_of_causing_even_if_the_same_beneficiary_were_helped
    (Work Agent : Type)
    (effect planned : Work → Prop)
    (empowered achieves : Agent → Work → Prop)
    (scope : ∀ x, effect x → planned x)
    (grant : ∃ c x, effect x ∧ empowered c x)
    (effective : ∀ c x, empowered c x → achieves c x)
    : (∃ x c, planned x ∧ empowered c x ∧ achieves c x) ∧ ¬ (∀ x c, planned x → ¬ achieves c x) := by
  exact the_created_agents_capacity_for_a_particular_work_can_be_planned_in_the_very_order_it_executes Work Agent effect planned empowered achieves scope grant effective

/-- ST I. 103.6, ad 3 Two reasons for appointing ministers. -/
theorem a_ruler_can_display_royal_power_in_an_ordered_ministry_without_needing_the_minister_to_make_good_an_absence
    (Task : Type)
    (service : Task)
    (present sufficient orderedMinistry manifests : Task → Prop)
    (power : present service ∧ sufficient service)
    (office : orderedMinistry service)
    (dignity : ∀ t, orderedMinistry t → manifests t)
    : (orderedMinistry service ∧ manifests service) ∧ ¬ (∀ t, orderedMinistry t → ¬ present t ∨ ¬ sufficient t) := by
  exact ⟨⟨office,dignity _ office⟩,fun h => (h _ office).elim (fun n => n power.1) (fun n => n power.2)⟩

end Aquinas.Prima
