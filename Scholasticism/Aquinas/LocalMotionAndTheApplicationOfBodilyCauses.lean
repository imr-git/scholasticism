import Scholasticism.Aquinas.TheProductOfGenerationAndTheReachOfAnInstrument

namespace Aquinas.Prima

/-- ST I. 110.3, arg. 1 The inferred need to give the form. -/
theorem causing_a_change_of_place_requires_giving_the_bodys_form_only_if_every_such_change_depends_on_the_mover_as_form_giver
    (Agent Body : Type)
    (mover : Agent)
    (water : Body)
    (givesForm moves : Agent → Body → Prop)
    (movement : moves mover water)
    (alreadyFormed : ¬ givesForm mover water)
    : (moves mover water ∧ ¬ givesForm mover water) ∧ ¬ (∀ a x, moves a x → givesForm a x) := by
  exact ⟨⟨movement,alreadyFormed⟩,fun f => alreadyFormed (f _ _ movement)⟩

/-- ST I. 110.3, arg. 2 Which direction does priority give?. -/
theorem the_dependence_of_alteration_on_locomotion_does_not_make_a_capacity_to_move_depend_on_a_capacity_to_generate
    (Agent : Type)
    (mover : Agent)
    (canMove canAlterDirectly : Agent → Prop)
    (priority : ∀ a, canAlterDirectly a → canMove a)
    (caseGiven : canMove mover ∧ ¬ canAlterDirectly mover)
    : (∀ a, canAlterDirectly a → canMove a) ∧ ¬ (∀ a, ¬ canAlterDirectly a → ¬ canMove a) := by
  exact ⟨priority,fun f => f _ caseGiven.2 caseGiven.1⟩

/-- ST I. 110.3, arg. 3 The instrument of a living mover. -/
theorem the_living_limbs_being_immediately_moved_by_the_soul_does_not_require_life_in_everything_they_move
    (Body : Type)
    (hand stone : Body)
    (living : Body → Prop)
    (moves : Body → Body → Prop)
    (vital : living hand ∧ ¬ living stone)
    (contact : moves hand stone)
    : (∃ h x, living h ∧ moves h x ∧ ¬ living x) ∧ ¬ (∀ h x, living h → moves h x → living x) := by
  exact ⟨⟨hand,stone,vital.1,contact,vital.2⟩,fun f => vital.2 (f _ _ vital.1 contact)⟩

/-- ST I. 110.3, s. c. The premise from the application of seeds. -/
theorem bringing_existing_seeds_to_the_right_place_supplies_locomotion_without_making_the_minister_the_creator_of_the_seeds
    (Act Seed : Type)
    (parent farming angel : Act)
    (uses : Act → Seed → Prop)
    (helps creates moves : Act → Prop)
    (parentCase : ∃ s, uses parent s)
    (farmCase : ∃ s, uses farming s)
    (angelCase : ∃ s, uses angel s)
    (generation : ∀ x s, uses x s → helps x)
    (creation : ∀ x, creates x → (∀ s, ¬ uses x s))
    (application : ∀ s, uses angel s → moves angel)
    : (moves angel ∧ helps angel ∧ ¬ creates angel) ∧ ¬ (∀ x, helps x → creates x) := by
  have old := an_angel_can_apply_bodily_seeds_without_having_power_over_the_origin_of_the_material_principles_employed Act Seed parent farming angel uses helps creates parentCase farmCase angelCase generation creation
  obtain ⟨s,useSeed⟩ := angelCase
  exact ⟨⟨application _ useSeed,old.1⟩,old.2⟩

/-- ST I. 110.3, co. The two termini of a relocation. -/
theorem the_same_body_can_change_its_place_and_retain_its_form_so_that_its_local_motion_does_not_require_intrinsic_generation
    (Movement Stage Place Form : Type)
    (displacement : Movement)
    (early later : Stage)
    (position : Stage → Place)
    (shape : Stage → Form)
    (changesLocation intrinsic admissible : Movement → Prop)
    (change : changesLocation displacement)
    (terms : position early ≠ position later ∧ shape early = shape later)
    (extrinsic : ∀ m, changesLocation m → ¬ intrinsic m)
    (reach : ∀ m, changesLocation m → ¬ intrinsic m → admissible m)
    : (admissible displacement ∧ ¬ intrinsic displacement) ∧ (position early ≠ position later ∧ shape early = shape later) := by
  have h := local_motion_changes_an_extrinsic_term_without_a_new_substantial_form Movement displacement changesLocation intrinsic admissible change extrinsic reach
  exact ⟨⟨h,extrinsic _ change⟩,terms⟩

/-- ST I. 110.3, co. Which boundary is shared?. -/
theorem the_union_of_adjacent_limits_requires_a_further_identification_of_locomotion_as_the_highest_bodily_mode
    (Mode : Type)
    (motion limit : Mode)
    (reaches : Mode → Prop)
    (contact : reaches limit)
    (highest : motion = limit)
    : reaches motion ∧ (∀ m, m = limit → reaches m) := by
  exact ⟨highest.symm ▸ contact,fun _ h => h.symm ▸ contact⟩

/-- ST I. 110.3, ad 1 The ebb and flow of the sea. -/
theorem opposite_tidal_motions_under_one_substantial_form_exclude_the_form_alone_as_a_complete_determination_of_their_direction
    (Stage Form Direction : Type)
    (ebb flood : Stage)
    (waterForm : Stage → Form)
    (heading : Stage → Direction)
    (water : waterForm ebb = waterForm flood)
    (reversal : heading ebb ≠ heading flood)
    : ebb ≠ flood ∧ ¬ (∀ a b, waterForm a = waterForm b → heading a = heading b) := by
  exact ⟨fun e => reversal (congrArg heading e),fun f => reversal (f _ _ water)⟩

/-- ST I. 110.3, ad 2 Motion as a cause of a subsequent alteration. -/
theorem the_smiths_placing_iron_in_the_fire_explains_softening_through_a_proximate_bodily_cause
    (Agent Body : Type)
    (smith fire : Agent)
    (iron : Body)
    (applies : Agent → Agent → Body → Prop)
    (softens mediates : Agent → Body → Prop)
    (placing : applies smith fire iron)
    (heat : softens fire iron)
    (linkage : ∀ a b x, applies a b x → softens b x → mediates a x)
    (instrument : ¬ softens smith iron)
    : (mediates smith iron ∧ softens fire iron ∧ ¬ softens smith iron) ∧ smith ≠ fire := by
  have h := linkage _ _ _ placing heat
  exact ⟨⟨h,heat,instrument⟩,fun e => instrument (e ▸ heat)⟩

/-- ST I. 110.3, ad 3 Two senses of moving an unjoined body. -/
theorem an_external_body_can_be_moved_through_the_souls_own_body_even_when_only_the_latter_lies_in_its_immediate_motor_range
    (Agent Body : Type)
    (soul angel : Agent)
    (limb stone : Body)
    (joined direct indirect : Agent → Body → Prop)
    (contact : Body → Body → Prop)
    (own : direct soul limb)
    (other : ¬ joined soul stone)
    (soulLimit : ∀ x, direct soul x → joined soul x)
    (useLimb : contact limb stone)
    (mediate : ∀ a x y, direct a x → contact x y → indirect a y)
    (angelic : direct angel stone)
    : (indirect soul stone ∧ ¬ direct soul stone ∧ direct angel stone) ∧ soul ≠ angel := by
  have n := fun h => other (soulLimit _ h)
  exact ⟨⟨mediate _ _ _ own useLimb,n,angelic⟩,fun e => n (e ▸ angelic)⟩

end Aquinas.Prima
