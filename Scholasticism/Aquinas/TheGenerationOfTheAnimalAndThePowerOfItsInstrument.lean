import Scholasticism.Aquinas.TheMotorPowerOfTheSoulAndTheIdentityOfAReportedApparition

namespace Aquinas.Prima

/-- ST I. 118.1, arg. 1 The sensitive soul and separate subsistence. -/
theorem moving_a_living_body_does_not_by_itself_establish_the_subsistence_required_for_a_separate_act_of_creation
    (Principle : Type)
    (sensitive : Principle)
    (moves subsists : Principle → Prop)
    (animal : moves sensitive)
    (organic : ¬ subsists sensitive)
    : (moves sensitive ∧ ¬ subsists sensitive) ∧ ¬ (∀ x, moves x → subsists x) := by
  exact ⟨⟨animal,organic⟩,fun all => organic (all _ animal)⟩

/-- ST I. 118.1, arg. 2 The rank of a generative faculty. -/
theorem a_generative_power_can_serve_the_production_of_an_animal_when_working_with_a_power_received_from_the_whole_living_agent
    (Power Effect : Type)
    (faculty : Power)
    (animal : Effect)
    (unaided instrumental : Power → Effect → Prop)
    (limit : ¬ unaided faculty animal)
    (derived : instrumental faculty animal)
    : (instrumental faculty animal ∧ ¬ unaided faculty animal) ∧ ¬ (∀ p e, instrumental p e → unaided p e) := by
  exact ⟨⟨derived,limit⟩,fun all => limit (all _ _ derived)⟩

/-- ST I. 118.1, arg. 3 Where the form must be present. -/
theorem the_generators_likeness_to_its_offspring_does_not_require_the_instrument_to_contain_the_completed_organ
    (Bearer : Type)
    (parent tool : Bearer)
    (actual directs : Bearer → Prop)
    (living : actual parent)
    (instrument : directs tool ∧ ¬ actual tool)
    : (actual parent ∧ directs tool ∧ parent ≠ tool) ∧ ¬ (∀ x, directs x → actual x) := by
  exact ⟨⟨living,instrument.1,fun eq => instrument.2 (eq ▸ living)⟩,fun all => instrument.2 (all _ instrument.1)⟩

/-- ST I. 118.1, arg. 4 Must the formative power remain?. -/
theorem the_instrument_ceasing_after_generation_need_neither_turn_into_the_new_soul_nor_become_a_second_surviving_form
    (Stage : Type)
    (early late : Stage)
    (forming organismActs : Stage → Prop)
    (instrument : forming early ∧ ¬ forming late)
    (offspring : organismActs late)
    : (early ≠ late ∧ organismActs late ∧ ¬ forming late) ∧ ¬ (∀ s, organismActs s → forming s) := by
  exact ⟨⟨fun eq => instrument.2 (eq ▸ instrument.1),offspring,instrument.2⟩,fun all => instrument.2 (all _ offspring)⟩

/-- ST I. 118.1, s. c. Living creatures in Genesis. -/
theorem the_analogy_from_the_waters_of_genesis_to_seminal_power_needs_a_premise_about_the_common_causal_relation
    (Medium : Type)
    (water seed : Medium)
    (producesLife : Medium → Prop)
    (analogous : Medium → Medium → Prop)
    (reading : producesLife water)
    (comparison : analogous water seed)
    (transfer : ∀ x y, analogous x y → producesLife x → producesLife y)
    : producesLife seed ∧ (∃ x, analogous x seed ∧ producesLife x) := by
  exact ⟨transfer _ _ comparison reading,⟨water,comparison,reading⟩⟩

/-- ST I. 118.1, co. The dependence of sensitive operations. -/
theorem organ_dependent_operation_removes_the_subsistence_premise_of_the_proposal_to_create_a_brute_soul_separately
    (Subject Function : Type)
    (soul : Subject)
    (subsists : Subject → Prop)
    (performs requiresOrgan : Subject → Function → Prop)
    (independentCreation : Subject → Prop)
    (independence : ∀ p, subsists p → (∃ f, performs p f ∧ ¬ requiresOrgan p f))
    (embodied : ∀ f, performs soul f → requiresOrgan soul f)
    (condition : ∀ p, independentCreation p → subsists p)
    : ¬ subsists soul ∧ ¬ independentCreation soul := by
  have h := if_every_operation_of_a_sensitive_soul_depends_on_an_organ_then_it_cannot_supply_the_independent_operation_required_for_subsistence Subject Function soul subsists performs requiresOrgan independence embodied
  exact ⟨h.1,fun hc => h.1 (condition _ hc)⟩

/-- ST I. 118.1, co. The parent and its generative instrument. -/
theorem the_effect_of_a_generated_animal_can_be_attributed_to_its_parents_living_power_and_to_the_instrument_that_receives_it
    (Agent Effect : Type)
    (parent seed : Agent)
    (offspring : Effect)
    (imparts : Agent → Agent → Prop)
    (produces principally : Agent → Effect → Prop)
    (source : imparts parent seed)
    (action : produces seed offspring)
    (delegation : ∀ x y e, imparts x y → produces y e → principally x e)
    (distinction : ¬ principally seed offspring)
    : (produces seed offspring ∧ principally parent offspring ∧ parent ≠ seed) ∧ ¬ (∀ x e, produces x e → principally x e) := by
  have h := sensitive_generation_can_be_attributed_to_an_instrument_and_its_principal Agent Effect parent seed offspring imparts produces principally source action delegation
  exact ⟨⟨h.1,h.2,fun eq => distinction (eq ▸ h.2)⟩,fun all => distinction (all _ _ h.1)⟩

/-- ST I. 118.1, ad 1 The rejected premise of the first objection. -/
theorem the_operating_power_of_a_nonrational_animal_needs_no_independent_substance_that_remains_when_its_organs_cease
    (Operation : Type)
    (sensation : Operation)
    (active organReady : Operation → Prop)
    (organic : ∀ op, active op → organReady op)
    (failure : ¬ organReady sensation)
    : ¬ active sensation ∧ ¬ (∀ op, active op) := by
  have n : ¬ active sensation := fun h => failure (organic _ h)
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 118.1, ad 2 A plant and an animal. -/
theorem different_living_principals_can_direct_a_generative_faculty_toward_different_kinds_of_offspring
    (Faculty Species : Type)
    (plant animal : Faculty)
    (vegetative sensitive : Species)
    (result : Faculty → Species)
    (generates : Faculty → Prop)
    (powers : generates plant ∧ generates animal)
    (outputs : result plant = vegetative ∧ result animal = sensitive)
    (difference : vegetative ≠ sensitive)
    : (generates plant ∧ generates animal ∧ result plant ≠ result animal) ∧ ¬ (∀ x y, generates x → generates y → result x = result y) := by
  have n : result plant ≠ result animal := fun h => difference (outputs.1.symm.trans (h.trans outputs.2))
  exact ⟨⟨powers.1,powers.2,n⟩,fun all => n (all _ _ powers.1 powers.2)⟩

/-- ST I. 118.1, ad 3 The directed capacity of a tool. -/
theorem the_saw_directed_to_forming_a_bed_is_not_itself_an_actual_part_of_the_bed
    (Thing : Type)
    (saw bed : Thing)
    (directed partOf : Thing → Thing → Prop)
    (motion : directed saw bed)
    (material : ¬ partOf saw bed)
    : (∃ x, directed x bed ∧ ¬ partOf x bed) ∧ ¬ (∀ x y, directed x y → partOf x y) := by
  exact ⟨⟨saw,motion,material⟩,fun all => material (all _ _ motion)⟩

/-- ST I. 118.1, ad 4 First actuality and subsequent operation. -/
theorem the_end_of_the_instruments_activity_and_the_beginning_of_the_offsprings_own_growth_are_distinct_from_the_loss_of_its_living_form
    (Stage : Type)
    (initial finalStage : Stage)
    (alive nourishes instrument : Stage → Prop)
    (capacity : alive initial ∧ ¬ nourishes initial)
    (complete : alive finalStage ∧ nourishes finalStage ∧ ¬ instrument finalStage)
    : (alive initial ∧ alive finalStage ∧ initial ≠ finalStage) ∧ ¬ (∀ s, alive s → nourishes s) ∧ ¬ (∀ s, nourishes s → instrument s) := by
  exact ⟨⟨capacity.1,complete.1,fun eq => capacity.2 (eq ▸ complete.2.1)⟩,fun all => capacity.2 (all _ capacity.1),fun all => complete.2.2 (all _ complete.2.1)⟩

end Aquinas.Prima
