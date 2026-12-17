import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.MoralConsent

namespace Aquinas.ApprovedMeansAndTheFinalVerdict

/-- I–II.15.3 arg. 1–2, s.c., co. and ad 1–2. The end is simply willed. An action undertaken for pleasure is a means to the pleasure that supplies its motive. A prior end of counsel does not become an object of consent by giving the means its attractiveness. -/
theorem simple_willing_of_the_end_and_consent_to_the_operation_can_ground_one_another_in_only_one_order {Good : Type}
    (act pleasure lastEnd : Good)
    (consents settled means ultimate willed : Good → Prop)
    (forSake : Good → Good → Prop)
    (counseled : ∀ g, consents g → settled g)
    (relation : ∀ g, settled g → means g)
    (finality : ∀ g, ultimate g → ¬ means g)
    (last : ultimate lastEnd ∧ willed lastEnd)
    (indulgence : consents act ∧ forSake act pleasure)
    (motive : ∀ x y, forSake x y → willed y) :
    (willed lastEnd ∧ ¬ consents lastEnd) ∧ (means act ∧ willed pleasure) ∧ ¬ (∀ g, willed g → consents g) := by
  have no := Aquinas.MoralConsent.consent_follows_counsel_about_means consents settled means ultimate lastEnd counseled relation finality last.1
  exact ⟨⟨last.2,no⟩,⟨relation _ (counseled _ indulgence.1),motive _ _ indulgence.2⟩,fun all => no (all _ last.2)⟩

/-- I–II.15.3 arg. 3 and ad 3. Deliberation discovers several means and each pleases. Approval applies to both; election contributes the comparative preference. The courses remain distinct even though both lead to one end. -/
theorem several_acceptable_means_can_receive_consent_while_only_one_receives_preference {Course : Type}
    (first second : Course)
    (fits pleases consented selected : Course → Prop)
    (approval : ∀ c, fits c → pleases c → consented c)
    (firstGood : fits first ∧ pleases first)
    (secondGood : fits second ∧ pleases second)
    (chosen : selected first)
    (single : ∀ x y, selected x → selected y → x = y)
    (distinct : first ≠ second) :
    (consented first ∧ selected first) ∧ (consented second ∧ ¬ selected second) ∧ ¬ (∀ c, consented c → selected c) := by
  have a := approval _ firstGood.1 firstGood.2
  have b := approval _ secondGood.1 secondGood.2
  have no : ¬ selected second := fun h => distinct (single _ _ chosen h)
  exact ⟨⟨a,chosen⟩,⟨b,no⟩,fun all => no (all _ b)⟩

/-- I–II.15.3 ad 3. On Aquinas’s single-acceptable-course case the same act approves the course and prefers it to those that displease. Approval and comparison remain distinct descriptions. This conclusion concerns a response actually directed to that pleasant course. -/
theorem when_one_course_alone_pleases_a_single_response_can_have_both_descriptions {Course Response : Type}
    (good : Course)
    (target : Response → Course)
    (decision : Response)
    (pleases : Course → Prop)
    (approved preferred : Response → Prop)
    (ranks : Response → Course → Course → Prop)
    (uniqueGood : ∀ c, pleases c ↔ c = good)
    (targetGood : target decision = good)
    (approval : ∀ a, approved a ↔ pleases (target a))
    (preference : ∀ a, preferred a ↔ pleases (target a) ∧ (∀ c, ¬ pleases c → ranks a (target a) c))
    (rejectsOthers : ∀ c, c ≠ good → ranks decision good c) :
    approved decision ∧ preferred decision ∧ (∀ c, ¬ pleases c → c ≠ target decision) := by
  have pleased : pleases (target decision) := (uniqueGood _).2 targetGood
  have rank : ∀ c, ¬ pleases c → ranks decision (target decision) c := by
    intro c bad
    have different : c ≠ good := fun eq => bad ((uniqueGood _).2 eq)
    simpa only [targetGood] using rejectsOthers c different
  exact ⟨(approval _).2 pleased,(preference _).2 ⟨pleased,rank⟩,fun c bad eq => bad (eq.symm ▸ pleased)⟩

/-- I–II.15.4 s.c. and co. A lower assessment can recommend a course while divine criteria remain to be consulted. Augustine gives the capacity to release or withhold execution to the highest office. Its participation in a completed decision must be distinguished from the lower favorable judgment. -/
theorem final_consent_to_act_requires_completion_of_the_review_still_available_to_higher_reason {Decision : Type}
    (pending resolved : Decision)
    (finalConsent finalVerdict reviewOpen recommended releases higherAssent : Decision → Prop)
    (consent : ∀ d, finalConsent d → finalVerdict d)
    (hierarchy : ∀ d, reviewOpen d → ¬ finalVerdict d)
    (awaits : reviewOpen pending ∧ recommended pending)
    (acts : releases resolved)
    (authority : ∀ d, releases d → higherAssent d) :
    (recommended pending ∧ ¬ finalConsent pending) ∧ higherAssent resolved ∧ ¬ (∀ d, recommended d → finalConsent d) := by
  have no := Aquinas.MoralConsent.final_consent_requires_higher_reason finalConsent finalVerdict reviewOpen pending consent hierarchy awaits.1
  exact ⟨⟨awaits.2,no⟩,authority _ acts,fun all => no (all _ awaits.2)⟩

/-- I–II.15.4 arg. 1 and ad 1. Higher reason judges the act of thinking and its pleasure when these are considered in their own right. Lower reason considers the thought as a means to another action. Lombard II.24 distinguishes these functions within one rational mind. -/
theorem thinking_as_an_act_and_thinking_toward_another_action_are_reviewed_under_different_offices {Mind Office Respect : Type}
    (higher lower : Office)
    (bearer : Office → Mind)
    (eternal : Office → Prop)
    (asAct asMeans : Respect)
    (reviews : Respect → Office)
    (sameMind : bearer higher = bearer lower)
    (higherNorm : eternal higher)
    (lowerNorm : ¬ eternal lower)
    (consideredInItself : reviews asAct = higher)
    (subordinate : reviews asMeans = lower) :
    (reviews asAct ≠ reviews asMeans ∧ bearer (reviews asAct) = bearer (reviews asMeans)) ∧ asAct ≠ asMeans := by
  obtain ⟨distinct,same⟩ := Lombard.distinct_offices_of_one_reason_do_not_require_two_rational_souls higher lower bearer eternal sameMind higherNorm lowerNorm
  have offices : reviews asAct ≠ reviews asMeans := fun eq => distinct (consideredInItself.symm.trans (eq.trans subordinate))
  exact ⟨⟨offices,by simpa only [consideredInItself,subordinate] using same⟩,fun eq => offices (congrArg reviews eq)⟩

/-- I–II.15.4 arg. 2 and ad 2. A plurality of powers contributes to voluntary actions. A common willing authorization can account for this predicate without identifying the executors with the power that consents. -/
theorem several_powers_can_execute_voluntary_operations_under_a_single_consenter {Act Power : Type}
    (first second : Act)
    (will : Power)
    (executor authorizer : Act → Power)
    (voluntary : Act → Prop)
    (oneWill : authorizer first = will ∧ authorizer second = will)
    (denomination : ∀ a, authorizer a = will → voluntary a)
    (distinct : executor first ≠ executor second) :
    (voluntary first ∧ voluntary second) ∧ ¬ (∀ a, voluntary a → executor a = authorizer a) := by
  have f := denomination _ oneWill.1
  have s := denomination _ oneWill.2
  exact ⟨⟨f,s⟩,fun all => distinct (((all _ f).trans oneWill.1).trans ((all _ s).trans oneWill.2).symm)⟩

/-- I–II.15.4 arg. 3 and ad 3. Consider a decision that has reached final action. Affirmatively invoking an eternal principle as motive and declining to veto the action on that principle differ. Lack of a veto alone supplies no conclusion of actual decision in an idle case. -/
theorem temporal_motivation_for_an_action_can_coexist_with_the_higher_offices_failure_to_dissent {Case : Type}
    (acting idle : Case)
    (decided temporal higherMotive veto : Case → Prop)
    (exampleAct : decided acting ∧ temporal acting ∧ ¬ higherMotive acting)
    (governance : ∀ w, decided w → ¬ veto w)
    (unsettled : ¬ veto idle ∧ ¬ decided idle) :
    (decided acting ∧ temporal acting ∧ ¬ veto acting) ∧ ¬ (∀ w, decided w → higherMotive w) ∧ ¬ (∀ w, ¬ veto w → decided w) := by
  exact ⟨⟨exampleAct.1,exampleAct.2.1,governance _ exampleAct.1⟩,fun all => exampleAct.2.2 (all _ exampleAct.1),fun all => unsettled.2 (all _ unsettled.1)⟩

/-- I–II.15.3 co. The ordering is one of dependence within practical reasoning. Apprehension of the end precedes its desire; desire precedes counsel, and consent takes up a determination of counsel. This excludes explaining the initial desire for the end as that which is applied to a previous result of the very same counsel. -/
theorem consent_depends_on_counsel_which_in_turn_presupposes_desire_for_the_apprehended_end {Act : Type}
    (apprehend desire inquiry approval : Act)
    (precedes : Act → Act → Prop)
    (presentation : precedes apprehend desire)
    (motive : precedes desire inquiry)
    (application : precedes inquiry approval)
    (transitive : ∀ a b c, precedes a b → precedes b c → precedes a c)
    (asymmetry : ∀ a b, precedes a b → ¬ precedes b a) :
    (precedes apprehend approval ∧ precedes desire approval) ∧ ¬ precedes inquiry desire ∧ desire ≠ approval := by
  have d := transitive _ _ _ motive application
  exact ⟨⟨transitive _ _ _ presentation d,d⟩,asymmetry _ _ motive,fun eq => asymmetry _ _ d (eq ▸ d)⟩

end Aquinas.ApprovedMeansAndTheFinalVerdict
