import Scholasticism.Aquinas.TheBodySuitedToTouchAndTheHandSuitedToManyUses

namespace Aquinas.Prima

/-- ST I. 76.6, arg. 1 Disposition and priority. -/
theorem a_form_needing_suitable_matter_would_have_a_prior_accident_if_every_condition_of_suitability_preceded_all_its_effects
    (Kind : Type)
    (disposes earlier accident : Kind → Prop)
    (appropriate : ∃ d, disposes d)
    (classification : ∀ d, disposes d → accident d)
    (priority : ∀ d, disposes d → earlier d)
    : ∃ d, accident d ∧ earlier d := by
  obtain ⟨d,h⟩ := appropriate
  exact ⟨d,classification _ h,priority _ h⟩

/-- ST I. 76.6, arg. 2 The division into material parts. -/
theorem distinct_recipients_of_two_forms_require_prior_dimension_only_if_their_quantitative_distinction_precedes_every_formal_perfection
    (Person Kind : Type)
    (first second : Person)
    (portion : Person → Kind)
    (distinctDimensions earlierThanForm : Prop)
    (bodies : portion first ≠ portion second)
    (dimension : ∀ x y, portion x ≠ portion y → distinctDimensions)
    (before : distinctDimensions → earlierThanForm)
    : distinctDimensions ∧ earlierThanForm := by
  have h := dimension _ _ bodies
  exact ⟨h,before h⟩

/-- ST I. 76.6, arg. 3 Contact by power. -/
theorem an_accidental_power_which_transmits_motion_would_mediate_substantial_union_only_if_these_two_unions_had_the_same_condition
    (Kind : Type)
    (power : Kind)
    (accidental mediatesMotion mediatesBeing : Kind → Prop)
    (faculty : accidental power ∧ mediatesMotion power)
    (transfer : ∀ m, mediatesMotion m → mediatesBeing m)
    : ∃ m, accidental m ∧ mediatesBeing m := by
  exact ⟨power,faculty.1,transfer _ faculty.2⟩

/-- ST I. 76.6, s. c. The priority of substance in Metaphysics VII. -/
theorem an_accident_whose_account_presupposes_its_substance_cannot_itself_be_prior_to_that_substance_in_the_same_order
    (Kind : Type)
    (form accident : Kind)
    (prior : Kind → Kind → Prop)
    (substance : prior form accident)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ x, ¬ prior x x)
    : ¬ prior accident form ∧ form ≠ accident := by
  exact ⟨fun h => strict _ (transitive _ _ _ substance h),fun e => strict _ (e ▸ substance)⟩

/-- ST I. 76.6, co. Being before being hot or extended. -/
theorem a_subject_cannot_already_be_hot_or_quantified_at_a_stage_that_still_awaits_its_first_substantial_actuality
    (Kind : Type)
    (matter : Kind)
    (hot quantified accidental actual awaitsFirst : Kind → Prop)
    (initial : awaitsFirst matter)
    (qualities : ∀ x, hot x ∨ quantified x → accidental x)
    (subject : ∀ x, accidental x → actual x)
    (priority : ∀ x, awaitsFirst x → ¬ actual x)
    : ¬ accidental matter ∧ ¬ (hot matter ∨ quantified matter) := by
  have n := an_accident_cannot_mediate_the_first_substantial_actuality Kind matter accidental actual awaitsFirst initial subject priority
  exact ⟨n,fun h => n (qualities _ h)⟩

/-- ST I. 76.6, ad 1 Successive respects of one substantial form. -/
theorem a_disposition_can_be_anterior_to_a_later_effect_of_one_form_while_remaining_posterior_to_its_first_effect
    (Person Kind : Type)
    (form : Person)
    (being disposition later : Kind)
    (source : Kind → Person)
    (prior : Kind → Kind → Prop)
    (same : source being = form ∧ source later = form)
    (sequence : prior being disposition ∧ prior disposition later)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ x, ¬ prior x x)
    : (source being = source later ∧ prior disposition later) ∧ ¬ prior disposition being := by
  exact ⟨⟨same.1.trans same.2.symm,sequence.2⟩,fun h => strict _ (transitive _ _ _ sequence.1 h)⟩

/-- ST I. 76.6, ad 2 What dimensions presuppose. -/
theorem dimensions_can_presuppose_corporeity_and_yet_be_available_in_the_explanation_of_a_later_distinction_of_parts
    (Kind : Type)
    (corporeity dimension portions : Kind)
    (rank : Kind → Nat)
    (body : rank corporeity < rank dimension)
    (parts : rank dimension < rank portions)
    : (rank corporeity < rank portions ∧ rank dimension < rank portions) ∧ ¬ rank dimension < rank corporeity := by
  exact ⟨⟨Nat.lt_trans body parts,parts⟩,Nat.not_lt_of_ge (Nat.le_of_lt body)⟩

/-- ST I. 76.6, ad 3 Constitution and government of the body. -/
theorem the_accidental_motive_power_can_be_indispensable_for_motion_without_mediating_the_souls_giving_being
    (Kind : Type)
    (power : Kind)
    (mediatesMotion mediatesBeing accidental : Kind → Prop)
    (operation : mediatesMotion power ∧ accidental power)
    (formal : ∀ x, accidental x → ¬ mediatesBeing x)
    : (mediatesMotion power ∧ ¬ mediatesBeing power) ∧ ¬ (∀ x, mediatesMotion x → mediatesBeing x) := by
  have n := formal _ operation.2
  exact ⟨⟨operation.1,n⟩,fun all => n (all _ operation.1)⟩

end Aquinas.Prima
