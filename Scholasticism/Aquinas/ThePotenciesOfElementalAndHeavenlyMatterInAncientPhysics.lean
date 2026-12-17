import Scholasticism.Aquinas.TwoSensesOfFormlessnessAndThreeKindsOfInitialDistinction

namespace Aquinas.Prima

/-- ST I. 66.2, arg. 1 The two creatures in the Confessions. -/
theorem augustines_twofold_description_implies_a_single_material_substrate_only_if_every_corporeal_origin_is_identical_to_the_unformed_member
    (Kind : Type)
    (celestial element unformed : Kind)
    (materialOf : Kind → Kind)
    (bodily : Kind → Prop)
    (cases : bodily celestial ∧ bodily element)
    (identityReading : ∀ x, bodily x → materialOf x = unformed)
    : materialOf celestial = materialOf element := by
  exact (identityReading _ cases.1).trans (identityReading _ cases.2).symm

/-- ST I. 66.2, arg. 2 What kind of genus?. -/
theorem the_common_genus_body_entails_common_matter_under_a_rule_read_physically_of_that_same_genus
    (Kind : Type)
    (heaven earth : Kind)
    (genus materialOf : Kind → Kind)
    (body : genus heaven = genus earth)
    (common : ∀ x y, genus x = genus y → materialOf x = materialOf y)
    : materialOf heaven = materialOf earth ∧ (materialOf heaven ≠ materialOf earth → ¬ (∀ x y, genus x = genus y → materialOf x = materialOf y)) := by
  exact ⟨common _ _ body,fun n all => n (all _ _ body)⟩

/-- ST I. 66.2, arg. 3 An act and its corresponding potency. -/
theorem a_single_actualizing_form_pointing_to_a_single_passive_principle_yields_one_matter_if_corporeity_is_that_very_form_in_every_body
    (Kind : Type)
    (sky fire : Kind)
    (formOf potencyOf : Kind → Kind)
    (corporeity : formOf sky = formOf fire)
    (correspondence : ∀ x y, formOf x = formOf y → potencyOf x = potencyOf y)
    : potencyOf sky = potencyOf fire := by
  exact correspondence _ _ corporeity

/-- ST I. 66.2, arg. 4 Considering matter in itself. -/
theorem indistinguishability_by_actual_forms_would_identify_potencies_only_if_actual_forms_exhaust_every_way_to_distinguish_them
    (Kind : Type)
    (upper lower : Kind)
    (actualDifference distinguishable : Kind → Kind → Prop)
    (abstraction : ¬ actualDifference upper lower)
    (criterion : ∀ x y, distinguishable x y → actualDifference x y)
    (exhaustive : ∀ x y, x ≠ y → distinguishable x y)
    : upper = lower := by
  apply Classical.byContradiction
  intro n
  exact abstraction (criterion _ _ (exhaustive _ _ n))

/-- ST I. 66.2, s. c. Which changes are possible?. -/
theorem the_absence_of_reciprocal_transmutation_separates_the_two_material_principles_given_the_physical_rule_about_common_matter
    (Kind : Type)
    (heaven element : Kind)
    (materialOf : Kind → Kind)
    (converts : Kind → Kind → Prop)
    (common : ∀ x y, materialOf x = materialOf y → converts x y ∧ converts y x)
    (observation : ¬ (converts heaven element ∧ converts element heaven))
    : materialOf heaven ≠ materialOf element := by
  exact fun e => observation (common _ _ e)

/-- ST I. 66.2, co. A guarantee given to generated gods. -/
theorem platos_makers_promise_of_indissolubility_leaves_a_naturally_dissoluble_composite_under_the_preserving_will
    (Kind : Type)
    (heaven : Kind)
    (composite naturallyDissoluble preserved actuallyDissolves : Kind → Prop)
    (constitution : composite heaven)
    (natural : ∀ x, composite x → naturallyDissoluble x)
    (promise : preserved heaven)
    (keeps : ∀ x, preserved x → ¬ actuallyDissolves x)
    : (naturallyDissoluble heaven ∧ ¬ actuallyDissolves heaven) ∧ ¬ (∀ x, naturallyDissoluble x → actuallyDissolves x) := by
  have d := natural _ constitution
  have n := keeps _ promise
  exact ⟨⟨d,n⟩,fun all => n (all _ d)⟩

/-- ST I. 66.2, co. From motions to natures. -/
theorem the_aristotelian_inference_from_circular_motion_to_natural_incorruptibility_requires_the_premises_about_contraries_and_generation
    (Kind : Type)
    (heaven element : Kind)
    (circular hasContrary corruptible : Kind → Prop)
    (astronomy : circular heaven)
    (motion : ∀ x, circular x → ¬ hasContrary x)
    (generation : ∀ x, corruptible x → hasContrary x)
    (terrestrial : corruptible element)
    : (¬ corruptible heaven ∧ corruptible element) ∧ heaven ≠ element := by
  have n := fun c => motion _ astronomy (generation _ c)
  exact ⟨⟨n,terrestrial⟩,fun e => n (e.symm ▸ terrestrial)⟩

/-- ST I. 66.2, co. Avicebron’s common form of corporeity. -/
theorem retaining_one_actual_corporeal_substance_beneath_all_succeeding_forms_would_reduce_every_apparent_substantial_corruption_to_qualified_change
    (Kind : Type)
    (generation : Kind)
    (retainsCorporeity sameSubstance alters substantial : Kind → Prop)
    (birth : substantial generation)
    (enduring : ∀ c, retainsCorporeity c → sameSubstance c)
    (changes : ∀ c, sameSubstance c → alters c)
    (categories : ∀ c, alters c → ¬ substantial c)
    : ¬ retainsCorporeity generation ∧ ¬ (∀ c, retainsCorporeity c) := by
  have h := a_persisting_original_substantial_form_would_make_each_later_form_an_accidental_modification_of_an_already_actual_substance Kind generation sameSubstance alters substantial birth changes categories
  have n := fun r => h.1 (enduring _ r)
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 66.2, co. Having a form and lacking its alternative. -/
theorem a_material_potency_open_to_a_missing_elemental_form_would_place_privability_in_the_heavenly_subject_as_well
    (Kind : Type)
    (sky element : Kind)
    (matterOf : Kind → Kind)
    (canReceive hasOtherForm hasPrivation corruptible : Kind → Prop)
    (earthly : canReceive (matterOf element))
    (lacks : ¬ hasOtherForm (matterOf sky))
    (privation : ∀ m, canReceive m → ¬ hasOtherForm m → hasPrivation m)
    (corruption : ∀ m, hasPrivation m → corruptible m)
    (heaven : ¬ corruptible (matterOf sky))
    : matterOf sky ≠ matterOf element ∧ ¬ canReceive (matterOf sky) := by
  have n := fun p => heaven (corruption _ (privation _ p lacks))
  exact ⟨different_potencies_in_the_two_kinds_of_body Kind Kind sky element matterOf canReceive n earthly,n⟩

/-- ST I. 66.2, co. Averroes and the celestial mover. -/
theorem a_separate_mover_cannot_supply_the_only_sense_in_which_a_sensible_body_has_intrinsic_actuality
    (Kind : Type)
    (heaven : Kind)
    (actual sensible pureForm intelligibleAlone intrinsicForm : Kind → Prop)
    (body : actual heaven ∧ sensible heaven)
    (division : ∀ x, actual x → pureForm x ∨ intrinsicForm x)
    (separate : ∀ x, pureForm x → intelligibleAlone x)
    (corporeal : ∀ x, sensible x → ¬ intelligibleAlone x)
    : intrinsicForm heaven ∧ ¬ pureForm heaven := by
  have n := fun h => corporeal _ body.2 (separate _ h)
  exact ⟨(division _ body.1).resolve_left n,n⟩

/-- ST I. 66.2, ad 1 Two readings of Augustine’s unity. -/
theorem a_common_order_of_corporeal_creatures_does_not_identify_their_material_principles
    (Kind : Type)
    (sky water : Kind)
    (material : Kind → Kind)
    (orderOf : Kind → Kind)
    (receives : Kind → Prop)
    (orderliness : orderOf sky = orderOf water)
    (capacities : ¬ receives (material sky) ∧ receives (material water))
    : (orderOf sky = orderOf water ∧ material sky ≠ material water) ∧ ¬ (∀ x y, orderOf x = orderOf y → material x = material y) := by
  have n : material sky ≠ material water := fun e => capacities.1 (e.symm ▸ capacities.2)
  exact ⟨⟨orderliness,n⟩,fun all => n (all _ _ orderliness)⟩

/-- ST I. 66.2, ad 2 Logical and physical genera. -/
theorem one_logical_genus_of_bodies_is_consistent_with_two_natural_classes_distinguished_by_corruptibility
    (Kind : Type)
    (celestial earthly : Kind)
    (logical physical : Kind → Kind)
    (corruptible : Kind → Prop)
    (common : logical celestial = logical earthly)
    (modes : ¬ corruptible celestial ∧ corruptible earthly)
    (invariance : ∀ x y, physical x = physical y → (corruptible x ↔ corruptible y))
    : (logical celestial = logical earthly ∧ physical celestial ≠ physical earthly) ∧ ¬ (∀ x y, logical x = logical y → physical x = physical y) := by
  have n := fun e => modes.1 ((invariance _ _ e).2 modes.2)
  exact ⟨⟨common,n⟩,fun all => n (all _ _ common)⟩

/-- ST I. 66.2, ad 3 Corporeity under the specific form. -/
theorem sharing_the_predicate_corporeal_gives_no_single_additional_form_distinct_from_the_forms_which_make_these_bodies_what_they_are
    (Kind : Type)
    (sky water : Kind)
    (body : Kind → Prop)
    (specific : Kind → Kind)
    (objects : body sky ∧ body water)
    (distinct : specific sky ≠ specific water)
    : (body sky ∧ body water) ∧ ¬ (∃ f, f = specific sky ∧ f = specific water) := by
  exact ⟨objects,fun ⟨_,a,b⟩ => distinct (a.symm.trans b)⟩

/-- ST I. 66.2, ad 4 Sight, hearing and the range of a potency. -/
theorem the_diverse_objects_of_sight_and_hearing_show_how_passive_capacities_can_be_distinguished_by_their_proper_acts
    (Kind : Type)
    (sight hearing color sound : Kind)
    (properObject : Kind → Kind)
    (vision : properObject sight = color)
    (audition : properObject hearing = sound)
    (objects : color ≠ sound)
    : sight ≠ hearing ∧ ¬ (∀ p q, properObject p = properObject q) := by
  have d : properObject sight ≠ properObject hearing := fun e => objects (vision.symm.trans (e.trans audition))
  exact ⟨fun e => d (congrArg properObject e),fun all => d (all _ _)⟩

end Aquinas.Prima
