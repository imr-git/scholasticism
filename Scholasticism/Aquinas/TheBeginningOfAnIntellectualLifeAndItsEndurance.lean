import Scholasticism.Aquinas.AFormWithoutMatterAndTheCauseOfItsBeing

namespace Aquinas.Prima

/-- ST I. 61.2, arg. 1 A cause permanent in its being. -/
theorem the_eternity_of_the_divine_agent_would_make_the_angel_beginningless_if_the_effect_were_present_whenever_its_cause_is
    (Kind : Type)
    (causePresent angelPresent : Kind → Prop)
    (eternalCause : ∀ t, causePresent t)
    (concurrent : ∀ t, causePresent t → angelPresent t)
    : (∀ t, angelPresent t) ∧ ¬ (∃ t, ¬ angelPresent t) := by
  have h : ∀ t, angelPresent t := fun t => concurrent t (eternalCause t)
  exact ⟨h,fun ⟨t,no⟩ => no (h t)⟩

/-- ST I. 61.2, arg. 2 What is above time. -/
theorem being_above_the_time_of_bodily_motion_excludes_a_beginning_only_after_every_succession_is_identified_with_that_time
    (Person : Type)
    (angel : Person)
    (begins subjectToMeasuredTime : Person → Prop)
    (above : ¬ subjectToMeasuredTime angel)
    (generalization : ∀ x, begins x → subjectToMeasuredTime x)
    : ¬ begins angel := by
  exact fun h => above (generalization _ h)

/-- ST I. 61.2, arg. 3 The geometric example in Augustine. -/
theorem inseparable_truth_supports_an_argument_against_the_death_of_its_rational_subject_without_already_supplying_a_beginningless_subject
    (Person Kind : Type)
    (mind : Person)
    (truth : Kind)
    (perishes : Person → Prop)
    (ceases necessarilyTrue : Kind → Prop)
    (bears : Person → Kind → Prop)
    (presence : bears mind truth)
    (necessary : necessarilyTrue truth)
    (enduring : ∀ q, necessarilyTrue q → ¬ ceases q)
    (inseparable : ∀ x q, bears x q → perishes x → ceases q)
    : ¬ perishes mind ∧ ¬ ceases truth := by
  have h := enduring _ necessary
  exact ⟨fun p => h (inseparable _ _ presence p),h⟩

/-- ST I. 61.2, arg. 3 What the objector adds. -/
theorem transferring_both_backward_and_forward_duration_from_truth_goes_beyond_the_intellectual_sign_of_incorruptibility
    (Person Kind : Type)
    (mind : Person)
    (truth : Kind)
    (timeless : Kind → Prop)
    (apprehends aboveTimeInAct : Person → Kind → Prop)
    (intrinsicDecay hasBeginning : Person → Prop)
    (objective : timeless truth)
    (exercise : apprehends mind truth)
    (specification : ∀ x q, timeless q → apprehends x q → aboveTimeInAct x q)
    (substantial : ∀ x q, aboveTimeInAct x q → ¬ intrinsicDecay x)
    (origin : hasBeginning mind)
    : (aboveTimeInAct mind truth ∧ ¬ intrinsicDecay mind) ∧ ¬ (∀ x, ¬ intrinsicDecay x → ¬ hasBeginning x) := by
  have h := the_timelessness_of_an_intelligible_object_supports_the_sign_from_operation_only_with_a_bridge_to_the_agents_mode_of_being Person Kind mind truth timeless apprehends aboveTimeInAct intrinsicDecay objective exercise specification substantial
  exact ⟨h,fun f => f _ h.2 origin⟩

/-- ST I. 61.2, s. c. Who speaks in Proverbs. -/
theorem the_angel_already_counted_among_the_works_falls_under_the_temporal_claim_read_in_proverbs_about_begotten_wisdom
    (Person : Type)
    (wisdom angel : Person)
    (work : Person → Prop)
    (priorTo : Person → Person → Prop)
    (made : work angel)
    (order : ∀ x, work x → priorTo wisdom x)
    (strict : ∀ x, ¬ priorTo x x)
    : priorTo wisdom angel ∧ wisdom ≠ angel := by
  have p := order _ made
  exact ⟨p,fun e => strict angel (e ▸ p)⟩

/-- ST I. 61.2, co. The standing of the conclusion in sacred doctrine. -/
theorem the_revealed_exclusion_of_any_beginningless_creature_and_the_distinctness_of_angels_apply_without_a_demonstration_of_the_first_instant
    (Person Kind : Type)
    (god angel : Person)
    (claim : Kind)
    (isAngel eternal : Person → Prop)
    (essence necessaryWill demonstrated revealed holds : Kind → Prop)
    (a : isAngel angel)
    (dogma : ∀ x, eternal x → x = god)
    (created : ∀ x, isAngel x → x ≠ god)
    (routes : ∀ p, demonstrated p → essence p ∨ necessaryWill p)
    (abstraction : ¬ essence claim)
    (free : ¬ necessaryWill claim)
    (testimony : revealed claim)
    (subject : holds claim ↔ ¬ eternal angel)
    : (holds claim ∧ ¬ eternal angel) ∧ (revealed claim ∧ ¬ demonstrated claim) := by
  have e := angels_are_not_beginningless Person god isAngel eternal dogma created angel a
  have k := the_temporal_beginning_is_received_in_faith Kind claim essence necessaryWill demonstrated revealed routes abstraction free testimony
  exact ⟨⟨subject.mpr e,e⟩,k⟩

/-- ST I. 61.2, co. The two readings of from nothing. -/
theorem the_temporal_sense_of_from_nothing_in_this_profession_adds_something_to_the_absence_of_matter
    (Person Kind : Type)
    (spirit : Person)
    (material : Person → Person → Prop)
    (existsAt : Person → Kind → Prop)
    (absence : ∀ m, ¬ material spirit m)
    (comparison : ∀ t, existsAt spirit t)
    : (¬ (∃ m, material spirit m)) ∧ ¬ ((¬ (∃ m, material spirit m)) → (∃ t, ¬ existsAt spirit t)) := by
  exact excluding_a_prior_material_yields_a_temporal_beginning_only_with_an_additional_reading_of_from_nothing Person Kind spirit material existsAt absence comparison

/-- ST I. 61.2, ad 1 What and when the agent wills. -/
theorem a_standing_decree_can_fix_a_first_stage_for_the_effect_without_a_change_in_the_decree
    (first earlier later : Nat)
    (existsAt : Nat → Prop)
    (before : earlier < first)
    (reached : first ≤ later)
    (decree : ∀ n, existsAt n ↔ first ≤ n)
    : (¬ existsAt earlier ∧ existsAt later) ∧ ¬ (∀ n, existsAt n) := by
  have n : ¬ existsAt earlier := fun h => (Nat.not_le_of_lt before) ((decree _).mp h)
  exact ⟨⟨n,(decree _).mpr reached⟩,fun all => n (all _)⟩

/-- ST I. 61.2, ad 2 Two measures of succession. -/
theorem successive_operations_of_a_spirit_need_not_be_spatial_traversals_or_periods_of_the_heavens
    (Kind : Type)
    (first later : Kind)
    (precedes : Kind → Kind → Prop)
    (spatial : Kind → Prop)
    (acts : precedes first later)
    (strict : ∀ a, ¬ precedes a a)
    (immaterial : ¬ spatial first ∧ ¬ spatial later)
    : first ≠ later ∧ (precedes first later ∧ ¬ (∀ a b, precedes a b → spatial a ∨ spatial b)) := by
  exact ⟨fun e => strict later (e ▸ acts),acts,fun f => (f _ _ acts).elim immaterial.1 immaterial.2⟩

/-- ST I. 61.2, ad 3 An acquired capacity for truth. -/
theorem a_life_that_begins_at_a_given_stage_and_thence_endures_has_no_later_cessation_without_extending_backward_to_every_stage
    (first earlier : Nat)
    (lives : Nat → Prop)
    (before : earlier < first)
    (gift : ∀ n, lives n ↔ first ≤ n)
    : (∀ m n, lives m → m ≤ n → lives n) ∧ (lives first ∧ ¬ lives earlier) := by
  exact ⟨fun m n h le => (gift _).mpr (Nat.le_trans ((gift _).mp h) le),(gift _).mpr (Nat.le_refl _),fun h => (Nat.not_le_of_lt before) ((gift _).mp h)⟩

end Aquinas.Prima
