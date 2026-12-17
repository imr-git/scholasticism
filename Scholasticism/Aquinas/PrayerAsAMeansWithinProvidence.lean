import Scholasticism.Aquinas.NumberMembershipAndTheMeasureOfTheWhole

namespace Aquinas.Prima

/-- ST I. 23.8, arg. 1 The temporal priority required by the objection. -/
theorem no_temporal_prayer_can_be_a_prior_cause_of_the_eternal_preordination
    (Kind : Type)
    (prayer plan : Kind)
    (temporal eternal : Kind → Prop)
    (prior bringsAbout : Kind → Kind → Prop)
    (uttered : temporal prayer)
    (abiding : eternal plan)
    (priority : ∀ x y, bringsAbout x y → prior x y)
    (time : ∀ x y, temporal x → eternal y → ¬ prior x y)
    : ¬ bringsAbout prayer plan := fun h => time _ _ uttered abiding (priority _ _ h)

/-- ST I. 23.8, arg. 2 Who aided and who advised?. -/
theorem defect_supplying_assistance_and_counsel_are_excluded_on_different_grounds
    (Kind : Type)
    (god : Kind)
    (assisted counseled lacksPower lacksKnowledge : Kind → Prop)
    (power : ¬ lacksPower god)
    (knowledge : ¬ lacksKnowledge god)
    (help : ∀ x, assisted x → lacksPower x)
    (advice : ∀ x, counseled x → lacksKnowledge x)
    : ¬ assisted god ∧ ¬ counseled god := ⟨fun h => power (help _ h),fun h => knowledge (advice _ h)⟩

/-- ST I. 23.8, arg. 3 Must what admits help also admit obstruction?. -/
theorem absence_of_obstruction_excludes_help_only_when_help_and_obstructibility_have_the_same_domain
    (Person Kind : Type)
    (plan : Kind)
    (helps hinders : Person → Kind → Prop)
    (symmetry : ∀ x d, helps x d → (∃ y, hinders y d))
    (efficacy : ∀ y, ¬ hinders y plan)
    : ¬ (∃ x, helps x plan) := by
  rintro ⟨x,h⟩
  obtain ⟨y,obstruct⟩ := symmetry _ _ h
  exact efficacy y obstruct

/-- ST I. 23.8, s. c. Genesis describes an answered prayer. -/
theorem isaacs_intercession_precedes_the_conception_through_which_jacob_is_born
    (Kind : Type)
    (isaacsPrayer conception birth : Kind)
    (answeredBy leadsTo necessaryForJacob : Kind → Kind → Prop)
    (finalEnd : Kind)
    (petition : answeredBy isaacsPrayer conception)
    (narrative : leadsTo conception birth)
    (condition : necessaryForJacob birth finalEnd)
    : ∃ x y, answeredBy isaacsPrayer x ∧ leadsTo x y ∧ necessaryForJacob y finalEnd := ⟨conception,birth,petition,narrative,condition⟩

/-- ST I. 23.8, co. The decree and its means. -/
theorem an_unchanging_ordination_can_include_an_appointed_act_that_no_actual_attainment_omits
    (Person Kind : Type)
    (person : Person)
    (prayer : Kind)
    (predestined attains : Person → Prop)
    (prescribed performed : Kind → Person → Prop)
    (canRevise : Kind → Prop)
    (chosen : predestined person)
    (appointed : prescribed prayer person)
    (certainty : ∀ x, predestined x → attains x)
    (means : ∀ f x, prescribed f x → attains x → performed f x)
    (stability : ¬ canRevise prayer)
    : (attains person ∧ performed prayer person) ∧ ¬ canRevise prayer := by
  have h := prayer_as_a_secondary_cause_in_the_plan Person Kind predestined attains prescribed performed prayer certainty means person chosen appointed
  exact ⟨h,stability⟩

/-- ST I. 23.8, co. Second Peter’s exhortation. -/
theorem an_admonition_to_make_the_calling_firm_can_enjoin_an_effectual_act_without_making_the_eternal_choice_revisable
    (Kind : Type)
    (practice : Kind)
    (enjoined appointed aidsPerseverance originatesDecree : Kind → Prop)
    (apostle : enjoined practice)
    (reading : ∀ p, enjoined p → appointed p)
    (execution : ∀ p, appointed p → aidsPerseverance p)
    (temporal : ∀ p, enjoined p → ¬ originatesDecree p)
    : aidsPerseverance practice ∧ ¬ originatesDecree practice := ⟨execution _ (reading _ apostle),temporal _ apostle⟩

/-- ST I. 23.8, ad 1 The limited reach of the first objection. -/
theorem excluding_prayer_from_the_origin_of_the_plan_is_compatible_with_a_temporal_effect_of_that_prayer
    (Kind : Type)
    (prayer plan gift : Kind)
    (temporal eternal : Kind → Prop)
    (prior produces answeredBy : Kind → Kind → Prop)
    (uttered : temporal prayer)
    (abiding : eternal plan)
    (priority : ∀ x y, produces x y → prior x y)
    (time : ∀ x y, temporal x → eternal y → ¬ prior x y)
    (answer : answeredBy prayer gift)
    : answeredBy prayer gift ∧ ¬ (∀ p g, answeredBy p g → produces p plan) := by
  have h := no_temporal_prayer_can_be_a_prior_cause_of_the_eternal_preordination Kind prayer plan temporal eternal prior produces uttered abiding priority time
  exact ⟨answer,fun r => h (r _ _ answer)⟩

/-- ST I. 23.8, ad 2 Two senses of cooperation. -/
theorem a_created_minister_can_execute_a_work_within_divine_design_without_supplying_deficient_power
    (Person Kind : Type)
    (isWork inPlan : Person → Prop)
    (granted executes suppliesDefect : Kind → Person → Prop)
    (design : ∀ e, isWork e → inPlan e)
    (minister : ∃ c e, isWork e ∧ granted c e)
    (power : ∀ c e, granted c e → executes c e)
    (perfect : ∀ c e, ¬ suppliesDefect c e)
    : ∃ e c, inPlan e ∧ executes c e ∧ ¬ suppliesDefect c e := by
  obtain ⟨e,p,c,x⟩ := direct_design_and_created_execution_have_a_common_witness_in_the_same_effect Person Kind isWork inPlan granted executes design minister power
  exact ⟨e,c,p,x,perfect _ _⟩

/-- ST I. 23.8, ad 3 Help without symmetry. -/
theorem a_secondary_cause_can_help_realize_the_order_while_no_secondary_cause_can_frustrate_the_whole
    (Person Kind : Type)
    (agent : Person)
    (work : Kind)
    (appointed produces : Person → Kind → Prop)
    (inPlan : Kind → Prop)
    (frustrates : Person → Prop)
    (office : appointed agent work)
    (effectiveness : ∀ c e, appointed c e → produces c e)
    (universal : ∀ c e, produces c e → inPlan e)
    (obstruction : ∀ c, frustrates c → (∃ e, produces c e ∧ ¬ inPlan e))
    : (produces agent work ∧ inPlan work) ∧ ¬ (∃ c, frustrates c) := by
  have h := effectiveness _ _ office
  refine ⟨⟨h,universal _ _ h⟩,?_⟩
  rintro ⟨c,f⟩
  obtain ⟨e,p,n⟩ := obstruction _ f
  exact n (universal _ _ p)

end Aquinas.Prima
