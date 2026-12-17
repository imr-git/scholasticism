import Scholasticism.Aquinas.TheDiggersTreasureAndTheProvidenceOfTheMeeting

namespace Aquinas.Prima

/-- ST I. 116.2, arg. 1 Two possible bearers of the name. -/
theorem naming_the_will_of_the_source_as_fate_would_locate_it_in_god_only_under_that_particular_use_of_the_name
    (Entity : Type)
    (will order : Entity)
    (divine inheresInThings named : Entity → Prop)
    (first : divine will ∧ named will)
    (execution : inheresInThings order ∧ named order)
    (distinct : ¬ divine order)
    : (named will ∧ named order ∧ will ≠ order) ∧ ¬ (∀ x, named x → divine x) := by
  exact ⟨⟨first.2,execution.2,fun eq => distinct (eq ▸ first.1)⟩,fun all => distinct (all _ execution.2)⟩

/-- ST I. 116.2, arg. 2 The universal cause of the coincidence. -/
theorem one_universal_cause_ordering_an_incidental_meeting_does_not_remove_the_several_causes_that_execute_the_order
    (Cause : Type)
    (governor left right : Cause)
    (orders executes : Cause → Prop)
    (plan : orders governor)
    (first : executes left ∧ ¬ orders left)
    (second : executes right ∧ left ≠ right)
    : (orders governor ∧ governor ≠ left ∧ executes left ∧ executes right) ∧ ¬ (∀ x, executes x → orders x) := by
  exact ⟨⟨plan,fun eq => first.2 (eq ▸ plan),first.1,second.1⟩,fun law => first.2 (law _ first.1)⟩

/-- ST I. 116.2, arg. 3 Counting a common order. -/
theorem one_common_order_can_stand_in_distinct_relations_to_created_members_without_multiplying_the_source
    (Cause Source : Type)
    (left right : Cause)
    (first : Source)
    (sourceOf : Cause → Source)
    (two : left ≠ right)
    (oneSource : sourceOf left = first ∧ sourceOf right = first)
    : (left ≠ right ∧ sourceOf left = sourceOf right) ∧ ¬ (∀ x y, x ≠ y → sourceOf x ≠ sourceOf y) := by
  have eq := oneSource.1.trans oneSource.2.symm
  exact ⟨⟨two,eq⟩,fun all => all _ _ two eq⟩

/-- ST I. 116.2, s. c. Boethius’s moving subjects. -/
theorem boethiuss_definition_identifies_the_created_location_by_identifying_what_carries_the_disposition
    (Order Subject : Type)
    (arrangement : Order)
    (mobile : Subject → Prop)
    (inSubject : Order → Subject → Prop)
    (fate : Order → Prop)
    (identified : fate arrangement)
    (definitionOfFate : ∀ orderItem, fate orderItem → ∃ x, mobile x ∧ inSubject orderItem x)
    : (∃ x, mobile x ∧ inSubject arrangement x) ∧ ¬ (∀ x, mobile x → ¬ inSubject arrangement x) := by
  obtain ⟨x,h,k⟩ := definitionOfFate _ identified
  exact ⟨⟨x,h,k⟩,fun all => all _ h k⟩

/-- ST I. 116.2, co. Two locations of one ordering. -/
theorem one_provided_effect_can_be_related_to_its_planning_source_and_to_the_distinct_created_series_that_executes_it
    (Agent Effect : Type)
    (god instrument : Agent)
    (event : Effect)
    (plans : Agent → Effect → Prop)
    (mediated underFate : Effect → Prop)
    (decree : plans god event)
    (chain : mediated event)
    (application : ∀ e, plans god e → mediated e → underFate e)
    (subordinate : ¬ plans instrument event)
    : (plans god event ∧ underFate event ∧ god ≠ instrument) ∧ ¬ (∀ x, underFate event → plans x event) := by
  have h := one_planned_effect_can_have_a_created_order_of_execution Agent Effect god event plans mediated underFate decree chain application
  exact ⟨⟨h.1,h.2,fun eq => subordinate (eq ▸ h.1)⟩,fun all => subordinate (all _ h.2)⟩

/-- ST I. 116.2, ad 1 Causal denomination. -/
theorem causing_the_order_of_secondary_causes_and_being_that_order_distinguish_the_two_uses_of_the_name_fate
    (Entity : Type)
    (source series : Entity)
    (causes : Entity → Entity → Prop)
    (essential causalName : Entity → Prop)
    (arrangement : essential series ∧ ¬ essential source)
    (dependence : causes source series)
    (usage : ∀ x y, causes x y → essential y → causalName x)
    : (causalName source ∧ essential series ∧ source ≠ series) ∧ ¬ (∀ x, causalName x → essential x) := by
  have n := usage _ _ dependence arrangement.1
  exact ⟨⟨n,arrangement.1,fun eq => arrangement.2 (eq ▸ arrangement.1)⟩,fun all => arrangement.2 (all _ n)⟩

/-- ST I. 116.2, ad 2 How a series causes. -/
theorem a_series_can_be_described_as_causal_through_the_ordered_causes_that_act_in_it
    (Cause Series Effect : Type)
    (tool : Cause)
    (course : Series)
    (result : Effect)
    (member : Cause → Series → Prop)
    (produces : Cause → Effect → Prop)
    (throughSeries : Series → Effect → Prop)
    (position : member tool course)
    (operation : produces tool result)
    (meaning : ∀ s e, throughSeries s e ↔ ∃ c, member c s ∧ produces c e)
    : throughSeries course result ∧ (∃ c, member c course ∧ produces c result) := by
  have h : ∃ c, member c course ∧ produces c result := ⟨tool,position,operation⟩
  exact ⟨(meaning _ _).2 h,h⟩

/-- ST I. 116.2, ad 3 One with respect to a source, many among the members. -/
theorem one_army_under_one_commander_can_include_different_orders_of_office_among_its_members
    (Unit Authority Office : Type)
    (first second : Unit)
    (commander : Authority)
    (under : Unit → Authority)
    (post : Unit → Office)
    (one : under first = commander ∧ under second = commander)
    (many : post first ≠ post second)
    : (under first = under second ∧ post first ≠ post second ∧ first ≠ second) ∧ ¬ (∀ x y, under x = under y → post x = post y) := by
  have h := one.1.trans one.2.symm
  exact ⟨⟨h,many,fun eq => many (congrArg post eq)⟩,fun all => many (all _ _ h)⟩

end Aquinas.Prima
