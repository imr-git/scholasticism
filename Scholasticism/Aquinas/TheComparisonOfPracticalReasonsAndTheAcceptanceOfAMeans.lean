import Scholasticism.Aquinas.TheFacultyOfChoosingItsActsAndItsAcquiredDispositions
import Scholasticism.Aquinas.JudgmentPreferenceAndPracticalEnds

namespace Aquinas.Prima

/-- ST I. 83.3, arg. 1 What accompanies reason. -/
theorem the_presence_of_reason_wherever_free_choice_is_found_does_not_classify_the_two_under_one_power
    (Subject Power : Type)
    (human : Subject)
    (reason appetite : Power)
    (has : Subject → Power → Prop)
    (canDiscern : Power → Prop)
    (rational : has human reason)
    (accompanies : ∀ s, has s reason → has s appetite)
    (difference : canDiscern reason ∧ ¬ canDiscern appetite)
    : (has human reason ∧ has human appetite) ∧ reason ≠ appetite ∧ ¬ (∀ p q, has human p → has human q → p = q) := by
  have together := accompanies _ rational
  have ne := fun e : reason = appetite => difference.2 (e ▸ difference.1)
  exact ⟨⟨rational,together⟩,ne,fun all => ne (all _ _ rational together)⟩

/-- ST I. 83.3, arg. 2 The argument from the name judgment. -/
theorem a_verdict_and_its_acceptance_can_perfect_one_deliberation_in_distinct_acts
    (Act Good : Type)
    (comparison verdict decision : Act)
    (before : Act → Act → Prop)
    (objectOf : Act → Good)
    (deliberation : before comparison verdict)
    (acceptance : before verdict decision)
    (transitive : ∀ x y z, before x y → before y z → before x z)
    (irreflexive : ∀ x, ¬ before x x)
    (same : objectOf verdict = objectOf decision)
    : (before comparison decision ∧ verdict ≠ decision) ∧ ¬ (∀ a b, objectOf a = objectOf b → a = b) := by
  have h := Aquinas.JudgmentPreferenceAndPracticalEnds.a_judgment_can_conclude_comparison_and_precede_the_choice_it_explains comparison verdict decision before objectOf deliberation acceptance transitive irreflexive same
  exact ⟨⟨transitive _ _ _ deliberation acceptance,h.2.1⟩,h.2.2⟩

/-- ST I. 83.3, arg. 3 The comparison within the name choice. -/
theorem choosing_the_option_one_has_compared_does_not_assign_the_prior_comparison_to_the_appetitive_power
    (Power Object : Type)
    (reason appetite : Power)
    (first second : Object)
    (evaluates prefers : Power → Object → Object → Prop)
    (judgment : evaluates reason first second)
    (acceptance : prefers appetite first second)
    (competence : ∀ p x y, evaluates p x y → p = reason)
    (distinct : appetite ≠ reason)
    : (evaluates reason first second ∧ prefers appetite first second ∧ ¬ evaluates appetite first second) ∧ ¬ (∀ p x y, prefers p x y → evaluates p x y) := by
  have n : ¬ evaluates appetite first second := fun h => distinct (competence _ _ _ h)
  exact ⟨⟨judgment,acceptance,n⟩,fun all => n (all _ _ _ acceptance)⟩

/-- ST I. 83.3, s. c. Deliberate desire in Ethics III. -/
theorem aristotles_deliberate_desire_excludes_an_unattainable_wish_from_choice_while_placing_choice_among_appetitive_acts
    (Object : Type)
    (attainable impossible : Object)
    (chosen inPower desired : Object → Prop)
    (selection : chosen attainable)
    (wish : desired impossible ∧ ¬ inPower impossible)
    (account : ∀ x, chosen x → desired x ∧ inPower x)
    : (desired attainable ∧ inPower attainable) ∧ (desired impossible ∧ ¬ chosen impossible) ∧ ¬ (∀ x, desired x → chosen x) := by
  have n := fun h => wish.2 (account _ h).2
  exact ⟨account _ selection,⟨wish.1,n⟩,fun all => n (all _ wish.1)⟩

/-- ST I. 83.3, co. The two elements in Aristotle’s formulas. -/
theorem a_deliberated_choice_can_be_rational_in_its_order_and_appetitive_in_its_motion
    (Act : Type)
    (selection : Act)
    (chosen movesToGood ordered appetitive rationalForm : Act → Prop)
    (ingredients : ∀ a, chosen a → movesToGood a ∧ ordered a)
    (movement : ∀ a, movesToGood a → appetitive a)
    (direction : ∀ a, ordered a → rationalForm a)
    (chosenAct : chosen selection)
    : (appetitive selection ∧ rationalForm selection) ∧ ¬ (∀ a, rationalForm a → ¬ appetitive a) := by
  have h := Aquinas.MoralChoice.choice_is_appetite_informed_by_reason chosen movesToGood ordered appetitive rationalForm selection ingredients movement direction chosenAct
  exact ⟨h,fun all => all _ h.2 h.1⟩

/-- ST I. 83.3, co. What determines priority. -/
theorem the_utility_of_the_selected_means_classifies_its_acceptance_as_appetitive_in_respect_of_its_object
    (Object : Type)
    (route : Object)
    (means useful soughtAsGood appetitive compared : Object → Prop)
    (chosen : means route)
    (service : ∀ x, means x → useful x)
    (formalGood : ∀ x, useful x → soughtAsGood x)
    (specifies : ∀ x, soughtAsGood x → appetitive x)
    (prior : compared route)
    : (compared route ∧ appetitive route) ∧ (useful route ∧ soughtAsGood route) := by
  have app := choice_of_a_means_has_an_appetitive_formal_object Object route means useful soughtAsGood appetitive chosen service formalGood specifies
  exact ⟨⟨prior,app⟩,⟨service _ chosen,formalGood _ (service _ chosen)⟩⟩

/-- ST I. 83.3, ad 1 The kind of accompaniment John describes. -/
theorem appetite_can_follow_a_rational_presentation_while_its_determining_act_remains_acceptance
    (Object : Type)
    (chosen rejected : Object)
    (presented accepts : Object → Prop)
    (rule : ∀ x, accepts x → presented x)
    (uptake : accepts chosen)
    (other : presented rejected ∧ ¬ accepts rejected)
    : (presented chosen ∧ accepts chosen) ∧ (presented rejected ∧ ¬ accepts rejected) ∧ ¬ (∀ x, presented x → accepts x) := by
  exact ⟨⟨rule _ uptake,uptake⟩,other,fun all => other.2 (all _ other.1)⟩

/-- ST I. 83.3, ad 2 Two determinations of counsel. -/
theorem the_two_termini_of_counsel_distinguish_the_sentence_of_reason_from_the_acceptance_of_the_good_it_points_out
    (Moment Good : Type)
    (before after : Moment)
    (route : Good)
    (judged accepted : Moment → Good → Prop)
    (firstDecision : judged before route ∧ ¬ accepted before route)
    (completion : judged after route ∧ accepted after route)
    : before ≠ after ∧ (∃ t, judged t route ∧ accepted t route) ∧ ¬ (∀ t, judged t route → accepted t route) := by
  exact ⟨fun e => firstDecision.2 (e.symm ▸ completion.2),⟨after,completion⟩,fun all => firstDecision.2 (all _ firstDecision.1)⟩

/-- ST I. 83.3, ad 3 How an appetitive preference resembles comparison. -/
theorem a_preference_can_retain_the_order_of_a_comparison_without_performing_the_comparison
    (Object Power : Type)
    (chosen rejected : Object)
    (reason appetite : Power)
    (ranks prefers : Power → Object → Object → Prop)
    (better : ranks reason chosen rejected)
    (asymmetry : ∀ x y, ranks reason x y → ¬ ranks reason y x)
    (fit : ∀ x y, prefers appetite x y ↔ ranks reason x y)
    (distinction : ∀ x y, ¬ ranks appetite x y)
    : (prefers appetite chosen rejected ∧ ¬ prefers appetite rejected chosen) ∧ ¬ ranks appetite chosen rejected ∧ chosen ≠ rejected := by
  have no := asymmetry _ _ better
  exact ⟨⟨(fit _ _).2 better,fun h => no ((fit _ _).1 h)⟩,distinction _ _,fun e => no (by simpa only [e] using better)⟩

end Aquinas.Prima
