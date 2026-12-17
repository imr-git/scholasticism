import Scholasticism.Aquinas.ACompleteCauseAndTheAgentsWhoContribute

namespace Aquinas.Prima

/-- ST I. 53.1, arg. 1 The intermediate state of the moving body. -/
theorem the_argument_against_motion_of_the_partless_applies_if_being_in_transit_requires_distinct_parts_at_the_two_terms
    (Person Kind : Type)
    (angel : Person)
    (moves : Person → Prop)
    (part : Kind → Person → Prop)
    (partition : ∀ x, moves x → (∃ p q, part p x ∧ part q x ∧ p ≠ q))
    (indivisible : ∀ p q, part p angel → part q angel → p = q)
    : ¬ moves angel := by
  intro motion
  obtain ⟨p,q,h,k,n⟩ := partition _ motion
  exact n (indivisible _ _ h k)

/-- ST I. 53.1, arg. 2 In what respect is the moving subject imperfect. -/
theorem the_motion_of_a_blessed_subject_is_excluded_if_every_change_of_its_field_entails_imperfection_in_its_beatitude
    (Person Kind : Type)
    (angel : Person)
    (glory motion : Kind)
    (moves : Person → Prop)
    (incomplete : Person → Kind → Prop)
    (blessed : ¬ incomplete angel glory)
    (potential : ∀ x, moves x → incomplete x motion)
    (transfer : ∀ x, incomplete x motion → incomplete x glory)
    : ¬ incomplete angel motion ∧ ¬ moves angel := by
  have no := fun h => blessed (transfer _ h)
  exact ⟨no,fun m => no (potential _ m)⟩

/-- ST I. 53.1, arg. 3 The subject whose lack is supplied. -/
theorem a_motion_to_remedy_need_would_imply_a_defect_in_the_messenger_only_if_the_need_were_always_its_own
    (Kind : Type)
    (angel : Kind)
    (moves needy : Kind → Prop)
    (serves : Kind → Kind → Prop)
    (blessed : ¬ needy angel)
    (purpose : ∀ x, moves x → (∃ y, serves x y ∧ needy y))
    (selfDirected : ∀ x y, serves x y → y = x)
    : ¬ moves angel := by
  intro m
  obtain ⟨y,s,h⟩ := purpose _ m
  exact blessed (selfDirected _ _ s ▸ h)

/-- ST I. 53.1, s. c. The revealed case and the comparison. -/
theorem the_creeds_descent_exhibits_motion_of_a_blessed_incorporeal_soul_and_needs_a_parity_principle_for_other_blessed_spirits
    (Person Kind : Type)
    (soul angel : Person)
    (lower underworld : Kind)
    (visits : Person → Kind → Prop)
    (canMove : Person → Prop)
    (descent : visits soul lower)
    (gloss : lower = underworld)
    (localChange : visits soul underworld → canMove soul)
    (analogy : canMove soul → canMove angel)
    : visits soul underworld ∧ (canMove soul ∧ canMove angel) := by
  have visit := Aquinas.WhereTheDescentIsPredicatedAndWhenItEnds.the_gloss_gives_ephesians_a_referent_matching_the_creeds_descent lower underworld (visits soul) descent gloss
  have h := localChange visit
  exact ⟨visit,h,analogy h⟩

/-- ST I. 53.1, co. From the account of place to motion. -/
theorem a_change_of_the_unique_field_of_application_defines_motion_and_requires_two_distinct_stages
    (Person Kind : Type)
    (angel : Person)
    (early late : Kind)
    (region : Kind → Nat)
    (acts : Person → Kind → Nat)
    (moves : Person → Kind → Kind → Prop)
    (start : acts angel early = region early)
    (finish : acts angel late = region late)
    (places : region early ≠ region late)
    (account : ∀ x u v, acts x u ≠ acts x v → moves x u v)
    : moves angel early late ∧ early ≠ late := by
  exact ⟨successive_applications_yield_local_motion Person Nat Kind angel early late region acts moves start finish places account,fun e => places (congrArg region e)⟩

/-- ST I. 53.1, co. A discontinuous change of field. -/
theorem a_field_can_be_left_all_at_once_between_two_stages_when_neither_stage_contains_a_mixed_application

    : (∃ t : Bool, t = false) ∧ (∃ t : Bool, t = true) ∧ ¬ (∃ t : Bool, t ≠ false ∧ t ≠ true) := by
  exact ⟨⟨false,rfl⟩,⟨true,rfl⟩,fun ⟨t,h,k⟩ => by cases t <;> simp_all⟩

/-- ST I. 53.1, ad 1 An extended field in transition. -/
theorem spatial_overlap_of_a_translated_field_need_not_divide_the_intellectual_subject_reaching_that_field

    : (∃ x y : Nat, 0 < x ∧ x < 2 ∧ 2 < y ∧ y < 4 ∧ 1 ≤ x ∧ y ≤ 3 ∧ x ≠ y) := by
  exact ⟨1,3,by decide⟩

/-- ST I. 53.1, ad 1 Two limits on the physical demonstration. -/
theorem aristotles_exclusion_needs_both_a_quantitative_subject_and_the_continuous_mode_of_motion
    (Kind : Type)
    (discrete continuousCase : Kind)
    (quantitative continuousMode fallsUnder : Kind → Prop)
    (scope : ∀ x, fallsUnder x → quantitative x ∧ continuousMode x)
    (separate : ¬ quantitative discrete ∧ ¬ quantitative continuousCase)
    (modes : ¬ continuousMode discrete ∧ continuousMode continuousCase)
    : (¬ fallsUnder discrete ∧ ¬ fallsUnder continuousCase) ∧ discrete ≠ continuousCase := by
  exact ⟨⟨fun h => modes.1 ((scope _ h).2),fun h => separate.2 ((scope _ h).1)⟩,fun e => modes.1 (e ▸ modes.2)⟩

/-- ST I. 53.1, ad 2 An active power and its changed terminus. -/
theorem an_actual_power_applied_to_another_field_can_change_its_effect_without_becoming_actual_for_the_first_time
    (Person Kind : Type)
    (angel : Person)
    (early late : Kind)
    (active : Person → Kind → Prop)
    (target : Person → Kind → Nat)
    (operation : active angel early ∧ active angel late)
    (fields : target angel early ≠ target angel late)
    : (early ≠ late ∧ active angel early ∧ active angel late) ∧ ¬ (∀ x t u, active x t → active x u → target x t = target x u) := by
  exact ⟨⟨fun e => fields (congrArg (target angel) e),operation⟩,fun rule => fields (rule _ _ _ operation.1 operation.2)⟩

/-- ST I. 53.1, ad 3 Hebrews on those for whom the spirits are sent. -/
theorem the_movement_of_a_ministering_spirit_can_answer_the_heirs_need_without_implying_need_in_the_messenger
    (Kind : Type)
    (messenger heir : Kind)
    (moves needy : Kind → Prop)
    (helps : Kind → Kind → Prop)
    (mission : moves messenger ∧ helps messenger heir)
    (recipient : needy heir)
    (beatitude : ¬ needy messenger)
    : (messenger ≠ heir ∧ helps messenger heir ∧ needy heir) ∧ ¬ (∀ x, moves x → needy x) := by
  exact ⟨⟨fun e => beatitude (e ▸ recipient),mission.2,recipient⟩,fun all => beatitude (all _ mission.1)⟩

end Aquinas.Prima
