import Scholasticism.Aquinas.ReasonablePersuasionAndTheExecutionOfSensitiveDesire
import Scholasticism.Aquinas.MoralVoluntary
import Scholasticism.Aquinas.MeritAndTheDesireForHappiness

namespace Aquinas.Prima

/-- ST I. 82.1, arg. 1 Augustine on necessity and willing. -/
theorem necessity_under_which_an_agent_suffers_against_its_will_cannot_be_extended_to_every_necessary_truth_about_willing
    (Kind : Type)
    (mortality freeAct : Kind)
    (necessary coercive voluntary : Kind → Prop)
    (contrary : necessary mortality ∧ coercive mortality)
    (condition : necessary freeAct ∧ voluntary freeAct)
    (conflict : ∀ a, voluntary a → ¬ coercive a)
    : (necessary freeAct ∧ ¬ coercive freeAct) ∧ mortality ≠ freeAct ∧ ¬ (∀ a, necessary a → coercive a) := by
  have n := conflict _ condition.2
  exact ⟨⟨condition.1,n⟩,fun e => n (e ▸ contrary.2),fun all => n (all _ condition.1)⟩

/-- ST I. 82.1, arg. 2 A rational power and opposed acts. -/
theorem the_capacity_to_choose_alternatives_in_one_matter_does_not_make_every_object_of_will_reversible
    (Kind : Type)
    (happiness road : Kind)
    (canChoose canDecline : Kind → Prop)
    (options : canChoose road ∧ canDecline road)
    (endCase : canChoose happiness ∧ ¬ canDecline happiness)
    : (∃ x, canChoose x ∧ canDecline x) ∧ ¬ (∀ x, canChoose x → canDecline x) ∧ road ≠ happiness := by
  exact ⟨⟨_,options⟩,fun all => endCase.2 (all _ endCase.1),fun e => endCase.2 (e ▸ options.2)⟩

/-- ST I. 82.1, arg. 3 What makes a person master of an act. -/
theorem control_over_deliberate_choices_does_not_make_every_desire_an_object_of_choice
    (Kind : Type)
    (journey happiness : Kind)
    (willing elected masterOf : Kind → Prop)
    (selected : elected journey ∧ willing journey)
    (control : ∀ x, elected x → masterOf x)
    (finalEnd : willing happiness ∧ ¬ elected happiness)
    : (masterOf journey ∧ willing happiness) ∧ ¬ (∀ x, willing x → elected x) := by
  exact ⟨⟨control _ selected.1,finalEnd.1⟩,fun all => finalEnd.2 (all _ finalEnd.1)⟩

/-- ST I. 82.1, s. c. Augustine’s audience and the modal inference. -/
theorem the_common_desire_for_happiness_implies_necessity_only_with_a_bridge_from_contingency_to_an_exception
    (Person : Type)
    (seeksHappy rejectsMisery seeksBargain : Person → Prop)
    (contingently : Prop)
    (recognition : ∀ p, seeksHappy p ∧ rejectsMisery p)
    (exception : ∃ p, ¬ seeksBargain p)
    (manifestation : contingently → (∃ p, ¬ seeksHappy p))
    : (∀ p, seeksHappy p) ∧ ¬ contingently ∧ ¬ (∀ p, seeksBargain p) := by
  have report := Aquinas.MeritAndTheDesireForHappiness.a_common_desire_for_happiness_can_survive_a_counterexample_to_the_mimes_market_claim seeksHappy rejectsMisery seeksBargain recognition exception
  refine ⟨report.1,?_,report.2.2⟩
  intro flexible
  obtain ⟨person,absent⟩ := manifestation flexible
  exact absent (report.1 person)

/-- ST I. 82.1, co. Formal necessity illustrated by a triangle. -/
theorem the_sum_of_a_triangles_angles_follows_from_the_parallel_angle_equalities_and_the_straight_angle
    (Kind : Type)
    (alpha beta gamma firstPart secondPart exterior right : Kind)
    (add : Kind → Kind → Kind)
    (parallelAngles : alpha = firstPart ∧ beta = secondPart)
    (splitAngle : exterior = add firstPart secondPart)
    (straight : add exterior gamma = add right right)
    : (exterior = add alpha beta) ∧ add (add alpha beta) gamma = add right right := by
  have e : exterior = add alpha beta := by rw [parallelAngles.1,parallelAngles.2,← splitAngle]
  exact ⟨e,e ▸ straight⟩

/-- ST I. 82.1, co. A necessary means and a useful means. -/
theorem what_is_needed_to_make_a_journey_convenient_can_be_absent_from_a_successful_journey
    (Kind : Type)
    (onFoot : Kind)
    (reaches rides travelsWell : Kind → Prop)
    (journey : reaches onFoot ∧ ¬ rides onFoot)
    (convenience : ∀ j, travelsWell j → rides j)
    : (reaches onFoot ∧ ¬ travelsWell onFoot) ∧ ¬ (∀ j, reaches j → rides j) := by
  exact ⟨⟨journey.1,fun h => journey.2 (convenience _ h)⟩,fun all => journey.2 (all _ journey.1)⟩

/-- ST I. 82.1, co. Inclination and violence. -/
theorem the_very_act_of_elicited_willing_excludes_coercion_in_that_same_respect
    (Kind : Type)
    (act : Kind)
    (elicited inclined coercive imposedCircumstances : Kind → Prop)
    (willing : elicited act)
    (source : ∀ x, elicited x → inclined x)
    (violence : ∀ x, coercive x → ¬ inclined x)
    (constrained : imposedCircumstances act)
    : (inclined act ∧ ¬ coercive act) ∧ imposedCircumstances act := by
  exact ⟨⟨source _ willing,Aquinas.MoralVoluntary.elicited_willing_excludes_coercion elicited inclined coercive act source violence willing⟩,constrained⟩

/-- ST I. 82.1, co. The ship required for crossing the sea. -/
theorem willing_a_sea_crossing_with_one_available_means_can_require_the_ship_without_any_external_constraint
    (Kind : Type)
    (crossing ship : Kind)
    (wills forced : Kind → Prop)
    (available : Kind → Kind → Prop)
    (goal : wills crossing)
    (exclusive : ∀ m, available crossing m → m = ship)
    (practical : ∀ e, wills e → (∃ m, available e m ∧ wills m))
    (free : ¬ forced ship)
    : (wills crossing ∧ wills ship ∧ ¬ forced ship) ∧ ¬ (∀ m, wills m → forced m) := by
  have vessel := a_sole_necessary_means_inherits_a_willed_end Kind crossing ship wills available goal exclusive practical
  exact ⟨⟨goal,vessel,free⟩,fun all => free (all _ vessel)⟩

/-- ST I. 82.1, co. The end as a principle of practical activity. -/
theorem a_common_final_orientation_can_persist_across_distinct_realizations_of_practical_choice
    (Person Kind : Type)
    (first second : Person)
    (happiness : Kind)
    (finalAim selection : Person → Kind)
    (natural : ∀ p, finalAim p = happiness)
    (alternatives : selection first ≠ selection second)
    : (finalAim first = finalAim second ∧ selection first ≠ selection second) ∧ ¬ (∀ p q, finalAim p = finalAim q → selection p = selection q) := by
  have h := (natural first).trans (natural second).symm
  exact ⟨⟨h,alternatives⟩,fun all => alternatives (all _ _ h)⟩

/-- ST I. 82.1, ad 1 Augustine’s qualification. -/
theorem a_uniform_willing_in_accordance_with_nature_is_compatible_with_the_absence_of_external_coercion
    (Kind : Type)
    (actual : Kind)
    (inclines forced : Kind → Prop)
    (natural : ∀ k, inclines k)
    (voluntary : ∀ k, inclines k → ¬ forced k)
    : (∀ k, ¬ forced k) ∧ inclines actual := by
  exact ⟨fun k => voluntary _ (natural _),natural _⟩

/-- ST I. 82.1, ad 2 Intellect and reason as analogues. -/
theorem the_certainty_of_a_first_principle_and_a_choice_between_means_belong_to_different_offices
    (Kind : Type)
    (left right : Kind)
    (eligible : Kind → Prop)
    (respectsPrinciple : Kind → Prop)
    (routes : eligible left ∧ eligible right)
    (standard : ∀ x, eligible x → respectsPrinciple x)
    (distinct : left ≠ right)
    : (respectsPrinciple left ∧ respectsPrinciple right) ∧ ¬ (∀ x y, respectsPrinciple x → respectsPrinciple y → x = y) := by
  have l := standard _ routes.1
  have r := standard _ routes.2
  exact ⟨⟨l,r⟩,fun only => distinct (only _ _ l r)⟩

/-- ST I. 82.1, ad 3 The object of choice in Ethics III. -/
theorem choosing_the_route_to_an_end_does_not_make_that_end_one_of_the_routes_under_deliberation
    (Kind : Type)
    (happiness path : Kind)
    (willing elected meansToEnd : Kind → Prop)
    (wished : willing happiness)
    (ultimate : ¬ meansToEnd happiness)
    (chosen : elected path)
    (scope : ∀ x, elected x → meansToEnd x)
    : (willing happiness ∧ ¬ elected happiness) ∧ meansToEnd path ∧ path ≠ happiness := by
  have n : ¬ elected happiness := fun h => ultimate (scope _ h)
  exact ⟨⟨wished,n⟩,scope _ chosen,fun e => n (e ▸ chosen)⟩

end Aquinas.Prima
