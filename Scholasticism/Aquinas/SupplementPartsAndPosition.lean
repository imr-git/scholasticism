import Scholasticism.Aquinas.SupplementIndividuationAndReturn

namespace Aquinas.Supplement

/-- ST Suppl. 79.3. The analogy between sight and pupil (objection 1). -/
theorem correspondence_of_an_organ_with_a_faculty_would_fix_its_original_material_only_if_that_correspondence_determines_its_material_token
    (E : Type)
    (earlier restored : E)
    (organRole stuff : E → Nat)
    (sameRole : organRole earlier = organRole restored)
    (strongReading : ∀ x y, organRole x = organRole y → stuff x = stuff y)
    : stuff earlier = stuff restored := strongReading earlier restored sameRole

/-- ST Suppl. 79.3. From different material to different parts and whole (objection 2). -/
theorem a_change_of_position_entails_a_different_whole_only_under_both_a_position_sensitive_part_criterion_and_an_essential_part_criterion
    (E : Type)
    (first second : E)
    (wholeId partId position : E → Nat)
    (moved : position first ≠ position second)
    (essential : ∀ x y, wholeId x = wholeId y → partId x = partId y)
    (localAssumption : ∀ x y, partId x = partId y → position x = position y)
    : wholeId first ≠ wholeId second := fun h => moved (localAssumption first second (essential first second h))

/-- ST Suppl. 79.3. Is the part rewarded for its contribution? (objection 3). -/
theorem giving_a_reward_to_each_part_that_served_an_act_needs_an_additional_rule_distributing_reward_to_instruments
    (E : Type)
    (hand person deed : E)
    (serves earns : E → E → Prop)
    (work : serves hand deed ∧ earns person deed)
    (allocation : ∀ p w, serves p w → earns p w)
    : earns hand deed ∧ earns person deed := ⟨allocation hand deed work.1,work.2⟩

/-- ST Suppl. 79.3. The artisan’s rearrangement (contrary argument 1). -/
theorem an_artefact_reassembled_from_the_same_material_can_change_positions_without_changing_its_material_identity
    (E : Type)
    (old new : E)
    (material placement : E → Nat)
    (statue : material old = material new ∧ placement old ≠ placement new)
    : ¬ (∀ x y, material x = material y → placement x = placement y) := fun h => statue.2 (h old new statue.1)

/-- ST Suppl. 79.3. Identity through accidental change (contrary argument 2). -/
theorem calling_position_an_accident_excludes_an_unrestricted_identity_test_in_terms_of_position
    (E : Type)
    (old new : E)
    (substance place : E → Nat)
    (accidentalChange : substance old = substance new ∧ place old ≠ place new)
    : ¬ (∀ x y, place x ≠ place y → substance x ≠ substance y) := fun h => h old new accidentalChange.2 accidentalChange.1

/-- ST Suppl. 79.3. Permuting positions within the same material class preserves its pointwise classification. -/
theorem a_permutation_inside_a_homogeneous_class_preserves_every_part_kind_without_requiring_every_position_to_be_fixed
    (Position Kind : Type) (kind : Position → Kind) (swap : Position → Position)
    (involution : ∀ p, swap (swap p) = p)
    (withinClass : ∀ p, kind (swap p) = kind p)
    (moves : ∃ p, swap p ≠ p) :
    (∀ p, ∃ q, swap q = p ∧ kind q = kind p) ∧ ¬ (∀ p, swap p = p) := by
  constructor
  · intro p
    exact ⟨swap p, involution p, withinClass p⟩
  · obtain ⟨p, moved⟩ := moves
    exact fun fixes => moved (fixes p)

/-- ST Suppl. 79.3. The boundary of the permissive argument (co.). -/
theorem transferring_essential_material_across_part_kinds_can_break_the_wholes_identity_under_the_essential_part_criterion
    (E : Type)
    (before after : E)
    (wholeId essentialPartKind : E → Nat)
    (transfer : essentialPartKind before ≠ essentialPartKind after)
    (wholeness : ∀ x y, wholeId x = wholeId y → essentialPartKind x = essentialPartKind y)
    : wholeId before ≠ wholeId after := fun h => transfer (wholeness before after h)

/-- ST Suppl. 79.3. The restricted scope of the first objection (reply 1). -/
theorem a_rule_for_anatomically_distinct_organs_need_not_apply_to_every_homogeneous_bodily_portion
    (E : Type)
    (eye tissue : E)
    (organicPart homogeneous : E → Prop)
    (difference : organicPart eye ∧ ¬ organicPart tissue)
    (uniformTissue : homogeneous tissue)
    : (∃ x, organicPart x) ∧ ¬ (∀ x, homogeneous x → organicPart x) := ⟨⟨eye,difference.1⟩,fun h => difference.2 (h tissue uniformTissue)⟩

/-- ST Suppl. 79.3. Reward of the principal agent (reply 3). -/
theorem reward_can_be_assigned_to_the_whole_agent_without_being_assigned_separately_to_each_member_that_serves
    (E : Type)
    (person organ : E)
    (served principalAgent receives : E → Prop)
    (act : principalAgent person ∧ served organ)
    (subordinate : ¬ principalAgent organ)
    (rule : ∀ x, receives x ↔ principalAgent x)
    : receives person ∧ ¬ receives organ := ⟨(rule person).mpr act.1,fun h => subordinate ((rule organ).mp h)⟩

end Aquinas.Supplement
