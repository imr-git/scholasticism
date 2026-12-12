import Scholasticism.Lombard.ObjectMotiveAndVoluntarinessArguments
import Scholasticism.Aquinas.MoralExterior

namespace Aquinas.TheExteriorDeedAsObjectAsEffectAndAsFruit

/-- I–II.20.1 arg. 1, co., ad 1. The deed apprehended by reason is the object, while the executed deed is an effect of choice. Transitivity further puts consideration of the deed before the completed work without reversing the object-to-volition dependence. -/
theorem the_alms_considered_the_choice_and_the_gift_delivered_have_a_three_stage_order {Stage : Type}
    (conceived choice completed : Stage)
    (before : Stage → Stage → Prop)
    (presented : before conceived choice)
    (performed : before choice completed)
    (strict : ∀ x y, before x y → ¬ before y x)
    (transitive : ∀ x y z, before x y → before y z → before x z) :
    (before conceived choice ∧ before choice completed ∧ conceived ≠ completed) ∧ before conceived completed ∧ ¬ before completed choice := by
  have chain := Aquinas.MoralExterior.apprehended_deed_and_executed_deed before conceived choice completed presented performed strict
  exact ⟨chain,transitive _ _ _ presented performed,strict _ _ performed⟩

/-- I–II.20.1 arg. 2 and ad 2. The intended end supplies the reason for using the means. The realized end follows their execution. Identifying the two orders would turn a strict comparison back upon itself. -/
theorem what_comes_first_in_intention_can_come_last_in_execution {Object : Type}
    (goal means : Object)
    (inIntention inExecution : Object → Object → Prop)
    (purpose : inIntention goal means)
    (completion : inExecution means goal)
    (strict : ∀ x y, inExecution x y → ¬ inExecution y x) :
    (inIntention goal means ∧ inExecution means goal) ∧ ¬ (∀ a b, inIntention a b → inExecution a b) := by
  exact ⟨⟨purpose,completion⟩,fun identifies => strict _ _ completion (identifies _ _ purpose)⟩

/-- I–II.20.1 arg. 3 and ad 3. Received form follows the material principle in generation. The form in an efficient agent precedes the effected work. The objection transfers the first comparison to the agent. -/
theorem the_form_as_present_in_the_agent_can_precede_the_work_that_receives_it {Stage : Type}
    (material received agentForm work : Stage)
    (precedes : Stage → Stage → Prop)
    (generation : precedes material received)
    (agency : precedes agentForm work)
    (asym : ∀ x y, precedes x y → ¬ precedes y x) :
    (precedes material received ∧ precedes agentForm work) ∧ ¬ precedes work agentForm := by
  exact ⟨⟨generation,agency⟩,asym _ _ agency⟩

/-- I–II.20.1 s.c., Augustine Retractions I.9.4. Right living proceeds through the will. Augustine expressly requires liberating and assisting grace in the same paragraph. His principle supports the priority of willing in execution without implying its self-sufficiency. -/
theorem augustines_claim_about_living_rightly_allows_the_need_of_grace_in_the_will {Person : Type}
    (agent : Person)
    (livesRightly willsRightly aided : Person → Prop)
    (life : livesRightly agent)
    (byWill : ∀ a, livesRightly a → willsRightly a)
    (liberation : ∀ a, livesRightly a → aided a) :
    (willsRightly agent ∧ aided agent) ∧ ¬ (∃ a, livesRightly a ∧ ¬ aided a) := by
  exact ⟨⟨byWill _ life,liberation _ life⟩,fun ⟨a,h,n⟩ => n (liberation _ h)⟩

/-- I–II.20.2 arg. 1, co. and ad 1. In the interpretation identifying the tree with the will, the complete good will includes both a good end and a suitable choice. This explains how the good tree produces good fruit and why a good purpose alone cannot ensure it. -/
theorem the_good_tree_in_the_gloss_includes_the_goodness_of_the_deed_chosen {Choice : Type}
    (unsuitable : Choice)
    (goodAim fitting goodTree goodFruit : Choice → Prop)
    (aim : goodAim unsuitable)
    (fault : ¬ fitting unsuitable)
    (whole : ∀ a, goodTree a ↔ fitting a ∧ goodAim a)
    (outward : ∀ a, goodFruit a ↔ fitting a ∧ goodAim a) :
    (∀ a, goodTree a → goodFruit a) ∧ ¬ (∀ a, goodAim a → goodTree a) ∧ ¬ goodFruit unsuitable := by
  have h := Aquinas.MoralExterior.a_good_end_does_not_repair_defective_matter fitting goodAim goodFruit unsuitable aim fault (fun x h => (outward x).1 h)
  exact ⟨fun x g => (outward x).2 ((whole x).1 g),
    fun all => fault ((whole _).1 (all _ aim)).1,h.2⟩

/-- I–II.20.2 s.c. and ad 2 with Lombard II.40. Augustine discusses giving to the poor from theft. The good further aim is necessary in the proposed standard of right performance. Its conjunction with a forbidden act refutes its sufficiency. -/
theorem augustines_case_of_theft_for_alms_preserves_the_difference_between_a_good_end_and_permissible_means {Act : Type}
    (theft : Act)
    (worthy permitted right : Act → Prop)
    (alms : worthy theft)
    (theftWrong : ¬ permitted theft)
    (needBoth : ∀ a, right a → permitted a ∧ worthy a) :
    ((∀ a, right a → worthy a) ∧ ¬ (∀ a, worthy a → right a)) ∧ ¬ right theft := by
  have distinction := Lombard.good_performance_requires_more_than_a_worthy_further_end theft worthy permitted right alms theftWrong needBoth
  exact ⟨distinction,fun g => theftWrong (needBoth _ g).1⟩

/-- I–II.20.2 arg. 3 and ad 3. The division by good and evil applies to both the elicited interior act and the exterior act proceeding from reason and will. The class of voluntary deeds therefore contains a genuine exterior case. -/
theorem a_voluntary_exterior_action_falls_under_moral_differences_through_reason_and_will {Act : Type}
    (deed : Act)
    (proceedsFromReason proceedsFromWill exterior voluntary morallyAppraisable : Act → Prop)
    (execution : exterior deed ∧ proceedsFromReason deed ∧ proceedsFromWill deed)
    (proceeds : ∀ a, proceedsFromReason a → proceedsFromWill a → voluntary a)
    (genus : ∀ a, voluntary a → morallyAppraisable a) :
    (voluntary deed ∧ morallyAppraisable deed) ∧ ¬ (∀ a, morallyAppraisable a → ¬ exterior a) := by
  have v := proceeds _ execution.2.1 execution.2.2
  have m := genus _ v
  exact ⟨⟨v,m⟩,fun onlyInterior => onlyInterior _ m execution.1⟩

/-- I–II.20.1 co. and I–II.20.2 ad 1 with Lombard II.40.7. Under the stated circumstances mercy and vainglory qualify otherwise similar alms differently. The defect is attributable to what moves the agent to give. -/
theorem mercy_and_vainglory_can_move_choices_of_the_same_outward_kind {Act Kind : Type}
    (merciful boastful : Act)
    (alms : Kind)
    (kind : Act → Kind)
    (right forMercy forPraise dueCircumstances : Act → Prop)
    (firstKind : kind merciful = alms)
    (secondKind : kind boastful = alms)
    (compassion : forMercy merciful)
    (vanity : forPraise boastful)
    (circumstances : dueCircumstances merciful ∧ dueCircumstances boastful)
    (fit : ∀ a, kind a = alms → dueCircumstances a → forMercy a → right a)
    (disorder : ∀ a, forPraise a → ¬ right a) :
    (∃ a b, kind a = kind b ∧ right a ∧ ¬ right b) ∧ ¬ (∀ a b, kind a = kind b → (right a ↔ right b)) := by
  exact Lombard.the_same_kind_of_almsgiving_can_be_good_from_mercy_or_corrupt_from_vainglory merciful boastful alms kind right firstKind secondKind (fit _ firstKind circumstances.1 compassion) (disorder _ vanity)

end Aquinas.TheExteriorDeedAsObjectAsEffectAndAsFruit
