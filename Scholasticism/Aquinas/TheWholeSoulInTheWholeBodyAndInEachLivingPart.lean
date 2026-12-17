import Scholasticism.Aquinas.AFormItsInstrumentsAndTheHypothesisOfACelestialVehicle

namespace Aquinas.Prima

/-- ST I. 76.8, arg. 1 One source of coordinated movement. -/
theorem a_local_source_of_motion_can_move_another_part_without_requiring_a_distinct_source_at_each_site
    (Kind : Type)
    (center limb : Kind)
    (startsMotion moved : Kind → Prop)
    (directs : Kind → Kind → Prop)
    (centerActs : startsMotion center)
    (dependent : directs center limb)
    (transmission : ∀ x y, startsMotion x → directs x y → moved y)
    (singleOrigin : ¬ startsMotion limb)
    : (moved limb ∧ ¬ startsMotion limb) ∧ center ≠ limb ∧ ¬ (∀ p, moved p → startsMotion p) := by
  have h := transmission _ _ centerActs dependent
  exact ⟨⟨h,singleOrigin⟩,fun e => singleOrigin (e ▸ centerActs),fun all => singleOrigin (all _ h)⟩

/-- ST I. 76.8, arg. 2 The organ and the organism. -/
theorem requiring_every_recipient_to_be_a_complete_organic_body_would_exclude_incomplete_members
    (Kind : Type)
    (whole finger : Kind)
    (organic part informed : Kind → Prop)
    (organism : organic whole)
    (member : part finger ∧ ¬ organic finger)
    (restriction : ∀ p, informed p → organic p)
    : (part finger ∧ ¬ informed finger) ∧ whole ≠ finger := by
  exact ⟨⟨member.1,fun h => member.2 (restriction _ h)⟩,fun e => member.2 (e ▸ organism)⟩

/-- ST I. 76.8, arg. 3 Sight in the pupil. -/
theorem the_whole_soul_in_the_eye_would_make_another_animal_only_if_its_presence_made_the_eye_an_adequate_body
    (Kind : Type)
    (eye : Kind)
    (present adequate animal : Kind → Prop)
    (single : ¬ animal eye)
    (proposed : ∀ x, present x → adequate x)
    (correspondence : ∀ x, adequate x → animal x)
    : ¬ adequate eye ∧ ¬ present eye := by
  have n := fun h => single (correspondence _ h)
  exact ⟨n,fun h => n (proposed _ h)⟩

/-- ST I. 76.8, arg. 4 From the foundation of a power to its location. -/
theorem locating_every_founded_power_wherever_the_essence_is_present_would_place_sight_in_the_ear
    (Person Kind : Type)
    (ear : Person)
    (sight : Kind)
    (founded : Kind → Prop)
    (present : Person → Prop)
    (organ : Person → Kind → Prop)
    (power : founded sight)
    (inability : ¬ organ ear sight)
    (distribution : ∀ p k, present p → founded k → organ p k)
    : ¬ present ear ∧ ¬ (∀ p, present p) := by
  have n := fun h => inability (distribution _ _ h power)
  exact ⟨n,fun all => n (all ear)⟩

/-- ST I. 76.8, arg. 5 The hierarchy of organs. -/
theorem a_single_relation_of_immediate_dependence_would_exclude_the_observed_subordination_of_one_member_to_another
    (Kind : Type)
    (lower upper : Kind)
    (immediate : Kind → Prop)
    (uses : Kind → Kind → Prop)
    (dependence : uses lower upper)
    (exclusion : ∀ x y, immediate x → immediate y → ¬ uses x y)
    : ¬ (immediate lower ∧ immediate upper) ∧ ¬ (∀ p, immediate p) := by
  have n := fun h k => exclusion _ _ h k dependence
  exact ⟨fun pair => n pair.1 pair.2,fun all => n (all _) (all _)⟩

/-- ST I. 76.8, s. c. Augustine’s example of a local touch. -/
theorem augustines_touch_at_one_site_gives_the_whole_soul_a_perception_without_spreading_the_touch_to_every_living_part
    (Person Kind : Type)
    (point elsewhere : Person)
    (impression : Kind)
    (whole : Person → Prop)
    (occurs : Person → Kind → Prop)
    (perceived : Kind → Prop)
    (presence : ∀ p, whole p)
    (touch : occurs point impression)
    (limited : ¬ occurs elsewhere impression)
    (perception : ∀ p e, whole p → occurs p e → perceived e)
    : (whole point ∧ whole elsewhere) ∧ (perceived impression ∧ ¬ occurs elsewhere impression) ∧ point ≠ elsewhere := by
  have h := the_whole_soul_at_two_sites_and_a_local_impression_do_not_imply_two_independent_fields_of_angelic_action Person Kind point elsewhere impression whole occurs perceived presence touch limited perception
  exact ⟨h.1,⟨h.2.1,limited⟩,h.2.2.1⟩

/-- ST I. 76.8, co. The house and the dead hand. -/
theorem a_brick_retains_its_kind_after_an_arrangement_is_lost_but_a_hand_lacking_its_characteristic_operation_cannot_retain_its_living_kind
    (Kind : Type)
    (brick hand : Kind)
    (retains capable formerName : Kind → Prop)
    (building : retains brick)
    (removed : ¬ capable hand)
    (life : ∀ x, retains x → x = hand → capable x)
    (ordinaryName : formerName hand)
    : (retains brick ∧ ¬ retains hand) ∧ (formerName hand ∧ ¬ (∀ x, formerName x → retains x)) := by
  have n := fun h => removed (life _ h rfl)
  exact ⟨⟨building,n⟩,ordinaryName,fun all => n (all _ ordinaryName)⟩

/-- ST I. 76.8, co. Giving each part its living being. -/
theorem where_each_living_member_receives_its_being_from_the_one_form_that_form_is_present_in_every_member
    (Person Kind : Type)
    (soul : Person)
    (member living : Kind → Prop)
    (actualizes presentTo : Person → Kind → Prop)
    (constitution : ∀ p, member p → living p → actualizes soul p)
    (act : ∀ f p, actualizes f p → presentTo f p)
    : ∀ p, member p → living p → presentTo soul p := by
  intro p h k
  exact act _ _ (constitution _ h k)

/-- ST I. 76.8, co. Three senses of a whole. -/
theorem equal_whiteness_in_its_species_can_coexist_with_differences_in_area_and_in_the_effect_on_vision
    (Person Kind : Type)
    (patch surface : Person)
    (species : Person → Kind)
    (area effect : Person → Nat)
    (uniformity : species patch = species surface)
    (extent : area patch < area surface)
    (strength : effect patch < effect surface)
    : (species patch = species surface ∧ area patch ≠ area surface ∧ effect patch ≠ effect surface) ∧ ¬ (∀ x y, species x = species y → area x = area y ∧ effect x = effect y) := by
  have smaller := Nat.ne_of_lt extent
  exact ⟨⟨uniformity,smaller,Nat.ne_of_lt strength⟩,fun all => smaller (all _ _ uniformity).1⟩

/-- ST I. 76.8, co. Division of the surface and division of the soul. -/
theorem a_form_requiring_differentiated_organs_lacks_the_uniform_reception_needed_for_accidental_quantitative_division
    (Kind : Type)
    (eye ear : Kind)
    (sees : Kind → Prop)
    (divisibleForm : Prop)
    (different : sees eye ∧ ¬ sees ear)
    (uniform : divisibleForm → (∀ x y, sees x ↔ sees y))
    : ¬ divisibleForm ∧ eye ≠ ear := by
  exact ⟨fun h => different.2 ((uniform h _ _).1 different.1),fun e => different.2 (e ▸ different.1)⟩

/-- ST I. 76.8, co. The whole soul and the measure of its activity. -/
theorem whole_presence_in_both_members_leaves_their_powers_unequally_effective
    (Kind : Type)
    (first second : Kind)
    (whole : Kind → Prop)
    (activity : Kind → Nat)
    (presence : ∀ p, whole p)
    (unequal : activity first < activity second)
    : (whole first ∧ whole second ∧ first ≠ second) ∧ ¬ (∀ x y, whole x → whole y → activity x = activity y) := by
  have h := Lombard.unequal_degrees_of_operation_in_two_members_are_compatible_with_the_whole_souls_presence_in_each first second whole activity presence unequal
  exact ⟨⟨h.1.1,h.1.2,h.2.1⟩,h.2.2⟩

/-- ST I. 76.8, co. The whole as first subject. -/
theorem a_part_can_be_informed_through_its_order_to_the_organism_while_only_the_organism_is_the_primary_adequate_subject
    (Kind : Type)
    (whole member : Kind)
    (primary informed : Kind → Prop)
    (toward : Kind → Kind → Prop)
    (adequate : primary whole)
    (ordered : toward member whole)
    (secondary : ∀ p w, toward p w → primary w → informed p)
    (incomplete : ¬ primary member)
    : (informed member ∧ ¬ primary member) ∧ whole ≠ member ∧ ¬ (∀ p, informed p → primary p) := by
  have h := secondary _ _ ordered adequate
  exact ⟨⟨h,incomplete⟩,fun e => incomplete (e ▸ adequate),fun all => incomplete (all _ h)⟩

/-- ST I. 76.8, ad 1 The scope of the motion argument. -/
theorem aristotles_localized_source_of_motion_does_not_exclude_an_actualizing_form_from_the_limb_it_moves
    (Kind : Type)
    (center limb : Kind)
    (source informed : Kind → Prop)
    (moves : Kind → Kind → Prop)
    (origin : source center ∧ moves center limb)
    (instrument : ¬ source limb)
    (vitality : informed limb)
    : (informed limb ∧ ¬ source limb) ∧ (moves center limb ∧ center ≠ limb) ∧ ¬ (∀ p, informed p → source p) := by
  exact ⟨⟨vitality,instrument⟩,⟨origin.2,fun e => instrument (e ▸ origin.1)⟩,fun all => instrument (all _ vitality)⟩

/-- ST I. 76.8, ad 2 Which subject must be an organism. -/
theorem the_requirement_of_an_organic_body_can_apply_to_every_primary_subject_without_extending_to_every_informed_part
    (Kind : Type)
    (member : Kind)
    (primary organic informed : Kind → Prop)
    (restriction : ∀ x, primary x → organic x)
    (part : informed member ∧ ¬ organic member)
    : (∀ x, primary x → organic x) ∧ ¬ primary member ∧ ¬ (∀ x, informed x → organic x) := by
  exact ⟨restriction,fun h => part.2 (restriction _ h),fun all => part.2 (all _ part.1)⟩

/-- ST I. 76.8, ad 3 Why a living eye is no second animal. -/
theorem a_living_eye_and_the_living_animal_differ_in_whether_they_are_the_adequate_body_of_that_soul
    (Kind : Type)
    (eye animalBody : Kind)
    (informed adequate animal : Kind → Prop)
    (lives : informed eye ∧ informed animalBody)
    (whole : animal animalBody)
    (part : ¬ adequate eye)
    (complete : ∀ p, animal p → adequate p)
    : (informed eye ∧ ¬ animal eye) ∧ eye ≠ animalBody ∧ ¬ (∀ p, informed p → animal p) := by
  have n := fun h => part (complete _ h)
  exact ⟨⟨lives.1,n⟩,fun e => n (e ▸ whole),fun all => n (all _ lives.1)⟩

/-- ST I. 76.8, ad 4 Two ways a power lacks an organ here. -/
theorem sight_requires_its_proper_organ_while_intellect_exceeds_the_capacity_of_any_bodily_member
    (Person Kind : Type)
    (eye ear : Person)
    (vision intellect : Kind)
    (living essence : Person → Prop)
    (organ : Person → Kind → Prop)
    (members : living eye ∧ living ear)
    (form : ∀ p, living p → essence p)
    (sees : organ eye vision)
    (specializes : ¬ organ ear vision)
    (immaterial : ∀ p, ¬ organ p intellect)
    : (essence eye ∧ essence ear) ∧ ¬ (∀ p, living p → organ p vision) ∧ ¬ (∃ p, organ p intellect) ∧ vision ≠ intellect := by
  have h := whole_essence_in_a_part_does_not_require_every_power Person Kind eye ear vision living essence organ members form sees specializes
  exact ⟨⟨h.1,h.2.1⟩,h.2.2.2,fun ⟨p,k⟩ => immaterial p k,fun e => immaterial eye (e ▸ sees)⟩

/-- ST I. 76.8, ad 5 Two comparisons of bodily principalities. -/
theorem the_rank_of_a_power_and_the_degree_of_service_to_one_power_give_two_distinct_ways_in_which_an_organ_can_be_principal
    (Kind : Type)
    (first second third : Kind)
    (power service : Kind → Nat)
    (superior : Kind → Kind → Prop)
    (ranks : power second < power first)
    (same : power third = power second)
    (serviceOrder : service third < service second)
    (priority : ∀ x y, power y < power x → superior x y)
    (within : ∀ x y, power x = power y → service y < service x → superior x y)
    : (superior first second ∧ superior second third) ∧ ¬ (∀ x y, superior x y → power y < power x) := by
  have h := within second third same.symm serviceOrder
  exact ⟨⟨priority _ _ ranks,h⟩,fun all => Nat.ne_of_lt (all _ _ h) same⟩

end Aquinas.Prima
