import Scholasticism.Aquinas.TheBodyTheSoulInformsAndTheMatterOutsideIt

namespace Aquinas.Prima

/-- ST I. 117.4, arg. 1 What belongs to a spiritual substance?. -/
theorem the_power_of_some_spiritual_substances_to_move_external_bodies_is_not_an_unqualified_property_of_every_spirit
    (Agent Body : Type)
    (angel soul : Agent)
    (body : Body)
    (spiritual : Agent → Prop)
    (moves : Agent → Body → Prop)
    (ang : spiritual angel ∧ moves angel body)
    (human : spiritual soul ∧ ¬ moves soul body)
    : (spiritual angel ∧ spiritual soul ∧ angel ≠ soul) ∧ ¬ (∀ x, spiritual x → moves x body) := by
  exact ⟨⟨ang.1,human.1,fun eq => human.2 (eq ▸ ang.2)⟩,fun all => human.2 (all _ human.1)⟩

/-- ST I. 117.4, arg. 2 Aquila’s report to Peter. -/
theorem the_narrator_of_a_magicians_claim_and_the_person_whose_soul_he_claims_to_command_have_different_evidentiary_roles
    (Agent Claim : Type)
    (aquila simon : Agent)
    (statement : Claim)
    (repeats asserts verifies : Agent → Claim → Prop)
    (report : repeats aquila statement)
    (assertion : asserts simon statement)
    (distinction : aquila ≠ simon)
    (independentlyOpen : ¬ verifies aquila statement)
    : (repeats aquila statement ∧ asserts simon statement ∧ aquila ≠ simon) ∧ ¬ (∀ a c, repeats a c → verifies a c) := by
  exact ⟨⟨report,assertion,distinction⟩,fun transfer => independentlyOpen (transfer _ _ report)⟩

/-- ST I. 117.4, s. c. Aristotle’s criticism of transmigration. -/
theorem aristotles_comparison_of_soul_and_body_requires_fitness_of_the_instrument_in_place_of_an_arbitrary_body
    (Tool : Type)
    (suitableBody alienBody : Tool)
    (fit serves : Tool → Prop)
    (own : fit suitableBody ∧ serves suitableBody)
    (other : ¬ fit alienBody)
    (required : ∀ b, serves b → fit b)
    : (serves suitableBody ∧ ¬ serves alienBody ∧ suitableBody ≠ alienBody) ∧ ¬ (∀ b, serves b) := by
  have n : ¬ serves alienBody := fun h => other (required _ h)
  exact ⟨⟨own.2,n,fun eq => other (eq ▸ own.1)⟩,fun all => n (all _)⟩

/-- ST I. 117.4, co. The absent instrument and the exceptional gift. -/
theorem the_case_of_a_lifeless_member_exposes_the_condition_that_no_body_fulfils_for_a_separated_soul
    (Being : Type)
    (soul member : Being)
    (separated : Being → Prop)
    (animates moves gifted : Being → Being → Prop)
    (apart : separated soul)
    (separation : ∀ x y, separated x → ¬ animates x y)
    (motor : ∀ x y, moves x y → animates x y)
    : (∀ b, ¬ moves soul b) ∧ (gifted soul member → ¬ moves soul member) := by
  have h := a_separated_soul_has_no_living_member_under_its_natural_motor_power Being soul separated animates moves apart separation motor
  exact ⟨h,fun _ => h _⟩

/-- ST I. 117.4, co. Cajetan’s test using the separated intellect. -/
theorem the_same_inference_from_embodied_to_separated_operation_needs_different_object_conditions_for_motion_and_for_understanding
    (Power : Type)
    (motion intellect : Power)
    (needsBodyWhileJoined intrinsicNeed worksApart : Power → Prop)
    (conditions : needsBodyWhileJoined motion ∧ needsBodyWhileJoined intellect)
    (intrinsic : intrinsicNeed motion ∧ ¬ intrinsicNeed intellect)
    (exclusion : ∀ p, intrinsicNeed p → ¬ worksApart p)
    (understanding : worksApart intellect)
    : (¬ worksApart motion ∧ worksApart intellect ∧ motion ≠ intellect) ∧ ¬ (∀ p, needsBodyWhileJoined p → ¬ worksApart p) := by
  exact ⟨⟨exclusion _ intrinsic.1,understanding,fun eq => intrinsic.2 (eq ▸ intrinsic.1)⟩,fun all => all _ conditions.2 understanding⟩

/-- ST I. 117.4, ad 1 Natural scope and the size of an instrument. -/
theorem a_motors_limit_to_its_proper_body_cannot_be_replaced_by_an_unrestricted_power_over_any_smaller_body
    (Body : Type)
    (own smaller : Body)
    (size : Body → Nat)
    (proper movable : Body → Prop)
    (comparison : size smaller < size own)
    (right : proper own ∧ ¬ proper smaller)
    (restriction : ∀ b, movable b → proper b)
    : (size smaller < size own ∧ ¬ movable smaller ∧ proper own) ∧ ¬ (∀ b, size b < size own → movable b) := by
  have n : ¬ movable smaller := fun h => right.2 (restriction _ h)
  exact ⟨⟨comparison,n,right.1⟩,fun all => n (all _ comparison)⟩

/-- ST I. 117.4, ad 2 The explanation Aquinas regards as credible. -/
theorem identical_reported_speech_can_fit_a_claim_of_identity_and_a_deliberate_impersonation
    (Case : Type)
    (genuine imposture : Case)
    (spoken : Case → Prop)
    (byDeparted : Case → Prop)
    (same : spoken genuine ∧ spoken imposture)
    (difference : byDeparted genuine ∧ ¬ byDeparted imposture)
    : genuine ≠ imposture ∧ ¬ (∀ c, spoken c → byDeparted c) ∧ ¬ (∀ c, spoken c → ¬ byDeparted c) := by
  exact ⟨fun eq => difference.2 (eq ▸ difference.1),fun all => difference.2 (all _ same.2),fun all => all _ same.1 difference.1⟩

end Aquinas.Prima
