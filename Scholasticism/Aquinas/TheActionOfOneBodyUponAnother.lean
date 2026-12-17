import Scholasticism.Aquinas.TheDurationOfARespiteAfterResistance

namespace Aquinas.Prima

/-- ST I. 115.1, arg. 1 Augustine’s classification of causes. -/
theorem excluding_bodies_from_an_enumeration_of_voluntary_efficient_causes_does_not_by_itself_exclude_bodily_agency_in_a_further_sense
    (Agent : Type)
    (body : Agent)
    (voluntary subordinate enumerated : Agent → Prop)
    (scope : ∀ a, enumerated a → voluntary a)
    (exampleBody : subordinate body ∧ ¬ voluntary body)
    : (subordinate body ∧ ¬ enumerated body) ∧ ¬ (∀ a, subordinate a → enumerated a) := by
  have n := fun h => exampleBody.2 (scope _ h)
  exact ⟨⟨exampleBody.1,n⟩,fun rule => n (rule _ exampleBody.1)⟩

/-- ST I. 115.1, arg. 2 A recipient and a lower kind of substance. -/
theorem the_nonexistence_of_a_lower_kind_excludes_action_only_if_every_action_requires_a_patient_of_a_lower_kind
    (Being Kind : Type)
    (body : Being)
    (kind : Being → Kind)
    (below : Kind → Kind → Prop)
    (changes : Being → Being → Prop)
    (lowest : ∀ k, ¬ below k (kind body))
    (necessary : ∀ x y, changes x y → below (kind y) (kind x))
    : ¬ (∃ y, changes body y) := by
  rintro ⟨y,h⟩
  exact lowest _ (necessary _ _ h)

/-- ST I. 115.1, arg. 3 Quantity, weight and the comparison with a cloud. -/
theorem an_observation_that_the_larger_body_is_harder_to_move_does_not_show_the_absence_of_a_power_to_heat_another_body
    (Body : Type)
    (small large : Body)
    (size resistance : Body → Nat)
    (heats : Body → Prop)
    (quantity : size small < size large)
    (harder : resistance small < resistance large)
    (active : heats large)
    : (size small < size large ∧ resistance small < resistance large ∧ heats large) ∧ ¬ (∀ x, resistance small < resistance x → ¬ heats x) := by
  exact ⟨⟨quantity,harder,active⟩,fun all => all _ harder active⟩

/-- ST I. 115.1, arg. 4 Distance from the first active principle. -/
theorem a_decreasing_series_of_positive_powers_can_still_have_a_positive_last_member
    (nearer farther : Nat)
    (descending : farther < nearer)
    (participation : 0 < farther)
    : (0 < nearer ∧ farther ≠ nearer) ∧ ¬ (∀ n, n < nearer → n = 0) := by
  exact ⟨⟨Nat.lt_trans participation descending,Nat.ne_of_lt descending⟩,fun rule => (Nat.ne_of_gt participation) (rule _ descending)⟩

/-- ST I. 115.1, arg. 5 What can exceed the subject of an accident?. -/
theorem an_accidents_inherence_in_one_subject_and_its_instrumental_effect_on_another_are_logically_different_relations
    (Subject Quality : Type)
    (source target : Subject)
    (heat : Quality)
    (inheres affects : Quality → Subject → Prop)
    (different : source ≠ target)
    (here : inheres heat source)
    (one : ∀ x y, inheres heat x → inheres heat y → x = y)
    (effect : affects heat target)
    : (affects heat target ∧ ¬ inheres heat target) ∧ ¬ (∀ x, affects heat x → inheres heat x) := by
  have n := fun h => different (one _ _ here h)
  exact ⟨⟨effect,n⟩,fun rule => n (rule _ effect)⟩

/-- ST I. 115.1, s. c. The fire in the Celestial Hierarchy. -/
theorem fire_can_manifest_its_power_in_receptive_material_without_affecting_every_material_present
    (Material : Type)
    (kindling resistant : Material)
    (receptive manifests : Material → Prop)
    (fuel : receptive kindling)
    (contact : ∀ m, receptive m → manifests m)
    (contrast : ¬ manifests resistant)
    : (∃ m, manifests m) ∧ ¬ (∀ m, manifests m) ∧ kindling ≠ resistant := by
  have h := contact _ fuel
  exact ⟨⟨kindling,h⟩,fun all => contrast (all _),fun e => contrast (e ▸ h)⟩

/-- ST I. 115.1, co. The range of an individual cause. -/
theorem particular_fire_can_heat_a_particular_recipient_without_being_the_cause_of_every_ignition
    (Body Form : Type)
    (fire fuel distant : Body)
    (heat : Form)
    (actual potential : Body → Form → Prop)
    (acts : Body → Body → Form → Prop)
    (joined : Body → Body → Prop)
    (flame : actual fire heat)
    (available : potential fuel heat)
    (contact : joined fire fuel)
    (principle : ∀ x y f, actual x f → potential y f → joined x y → acts x y f)
    (boundary : ¬ acts fire distant heat)
    : (acts fire fuel heat ∧ fuel ≠ distant) ∧ ¬ (∀ x, acts fire x heat) := by
  have h := the_reduction_of_bodily_potency_uses_an_actual_bodily_agent Body Form fire fuel heat actual potential acts joined flame available contact principle
  exact ⟨⟨h,fun e => boundary (e ▸ h)⟩,fun all => boundary (all _)⟩

/-- ST I. 115.1, co. The argument in the Fountain of Life. -/
theorem avicebrons_comparison_with_a_shadow_requires_some_transmission_of_likeness_even_where_quantity_limits_penetration
    (Item : Type)
    (shadedBody luminous : Item)
    (corporeal : Item → Prop)
    (communicates : Item → Item → Prop)
    (reachesAll : Item → Prop)
    (body : corporeal shadedBody)
    (shadow : communicates shadedBody luminous)
    (limit : ¬ reachesAll shadedBody)
    : (∃ x y, corporeal x ∧ communicates x y ∧ ¬ reachesAll x) ∧ ¬ (∀ x y, corporeal x → communicates x y → reachesAll x) := by
  exact ⟨⟨shadedBody,luminous,body,shadow,limit⟩,fun all => limit (all _ _ body shadow)⟩

/-- ST I. 115.1, co. Three accounts of the fire. -/
theorem allowing_the_bodily_preparation_of_matter_gives_a_distinct_position_between_complete_inactivity_and_substantial_agency
    (Account : Type)
    (strict middle substantial : Account)
    (prepares givesForm : Account → Prop)
    (first : ¬ prepares strict ∧ ¬ givesForm strict)
    (second : prepares middle ∧ ¬ givesForm middle)
    (third : givesForm substantial)
    : (strict ≠ middle ∧ middle ≠ substantial ∧ strict ≠ substantial) ∧ ¬ (∀ x, ¬ givesForm x → ¬ prepares x) := by
  exact ⟨⟨fun e => first.1 (e ▸ second.1),fun e => second.2 (e ▸ third),fun e => first.2 (e ▸ third)⟩,fun all => all _ second.2 second.1⟩

/-- ST I. 115.1, co. The two tests of the account of pores. -/
theorem the_atom_efflux_explanation_conflicts_with_an_action_leaving_the_agent_undiminished_if_every_emission_subtracts_some_amount
    (Event : Type)
    (action : Event)
    (before after : Event → Nat)
    (affects emits : Event → Prop)
    (observed : affects action ∧ before action = after action)
    (subtraction : ∀ e, emits e → after e < before e)
    : (affects action ∧ ¬ emits action) ∧ ¬ (∀ e, affects e → emits e) := by
  have n : ¬ emits action := fun h => (Nat.ne_of_lt (subtraction _ h)) observed.2.symm
  exact ⟨⟨observed.1,n⟩,fun all => n (all _ observed.1)⟩

/-- ST I. 115.1, ad 1 From the whole class to the individual recipient. -/
theorem the_absence_of_a_nature_below_the_bodily_order_leaves_room_for_a_patient_of_the_same_order
    (Body Level Form : Type)
    (fire fuel : Body)
    (bodily : Level)
    (heat : Form)
    (level : Body → Level)
    (actual potential : Body → Form → Prop)
    (changes : Body → Body → Prop)
    (classOfBodies : level fire = bodily ∧ level fuel = bodily)
    (conditions : actual fire heat ∧ potential fuel heat)
    (contact : ∀ x y, actual x heat → potential y heat → changes x y)
    : (changes fire fuel ∧ level fire = level fuel) ∧ ¬ (∀ x y, changes x y → level x ≠ level y) := by
  have change := contact _ _ conditions.1 conditions.2
  have same := classOfBodies.1.trans classOfBodies.2.symm
  exact ⟨⟨change,same⟩,fun all => all _ _ change same⟩

/-- ST I. 115.1, ad 2 The two limiting cases. -/
theorem the_passive_extreme_supplied_by_pure_matter_is_distinct_from_a_body_in_which_form_is_actual
    (Being : Type)
    (matter body : Being)
    (passive actualForm acts suffers : Being → Prop)
    (privation : ¬ actualForm matter)
    (composite : actualForm body ∧ passive body)
    (act : ∀ x, actualForm x → acts x)
    (receptivity : ∀ x, passive x → suffers x)
    : (acts body ∧ suffers body ∧ body ≠ matter) ∧ ¬ (∀ x, suffers x → ¬ acts x) := by
  have p := act _ composite.1
  have q := receptivity _ composite.2
  exact ⟨⟨p,q,fun e => privation (e ▸ composite.1)⟩,fun rule => rule _ q p⟩

/-- ST I. 115.1, ad 3 Heaviness and local motion. -/
theorem a_particular_actualization_and_a_local_displacement_supply_two_tests_of_the_proposed_argument_from_weight
    (Change : Type)
    (warming : Change)
    (becomesActual movedInPlace bodilyAction : Change → Prop)
    (alteration : becomesActual warming ∧ ¬ movedInPlace warming)
    (definitionOfAction : ∀ e, becomesActual e → bodilyAction e)
    : (bodilyAction warming ∧ ¬ movedInPlace warming) ∧ ¬ (∀ e, bodilyAction e → movedInPlace e) := by
  have h := definitionOfAction _ alteration.1
  exact ⟨⟨h,alteration.2⟩,fun all => alteration.2 (all _ h)⟩

/-- ST I. 115.1, ad 4 The extreme of remoteness. -/
theorem what_has_an_actual_form_shares_a_basis_for_action_that_is_absent_from_pure_potency
    (Being : Type)
    (body matter : Being)
    (hasForm active : Being → Prop)
    (participates : hasForm body ∧ active body)
    (pure : ¬ hasForm matter)
    (sourceOfAction : ∀ x, active x → hasForm x)
    : (active body ∧ ¬ active matter ∧ body ≠ matter) ∧ ¬ (∀ x, ¬ active x) := by
  exact ⟨⟨participates.2,fun h => pure (sourceOfAction _ h),fun e => pure (e ▸ participates.1)⟩,fun all => all _ participates.2⟩

/-- ST I. 115.1, ad 5 Instrumental power and the numerically distinct quality. -/
theorem a_quality_can_produce_a_distinct_instance_in_a_second_body_without_migrating_as_the_same_accident
    (Quality Body : Type)
    (sourceHeat acquiredHeat : Quality)
    (fire fuel : Body)
    (bearer : Quality → Body)
    (produces sameKind : Quality → Quality → Prop)
    (subjects : bearer sourceHeat = fire ∧ bearer acquiredHeat = fuel)
    (distinct : fire ≠ fuel)
    (alteration : produces sourceHeat acquiredHeat ∧ sameKind sourceHeat acquiredHeat)
    : (produces sourceHeat acquiredHeat ∧ sameKind sourceHeat acquiredHeat ∧ sourceHeat ≠ acquiredHeat) ∧ ¬ (∀ x y, produces x y → sameKind x y → x = y) := by
  have n : sourceHeat ≠ acquiredHeat := fun e => distinct (subjects.1.symm.trans ((congrArg bearer e).trans subjects.2))
  exact ⟨⟨alteration.1,alteration.2,n⟩,fun all => n (all _ _ alteration.1 alteration.2)⟩

end Aquinas.Prima
