import Scholasticism.Aquinas.MoralChoice

namespace Aquinas.WhatCanBeChosen

/-- I–II.13.4 arg. 1, s.c., co. and ad 1. The physician produces health, an instrument is taken up in use, and the miser’s relation to money is possession. An action can mediate a relation to a thing without making that thing. -/
theorem selecting_an_instrument_or_possessing_money_involves_an_act_of_the_agent {Act Thing : Type}
    (tool money : Thing)
    (usingTool holding : Act)
    (chosen : Thing → Prop)
    (makes uses involves : Act → Thing → Prop)
    (intervention : ∀ g, chosen g → ∃ a, makes a g ∨ uses a g)
    (production : ∀ a g, makes a g → involves a g)
    (application : ∀ a g, uses a g → involves a g)
    (selectTool : chosen tool)
    (byUse : uses usingTool tool)
    (possession : uses holding money)
    (notMade : ¬ makes holding money) :
    (∃ a, involves a tool) ∧ involves usingTool tool ∧ involves holding money ∧ ¬ (∀ a g, involves a g → makes a g) := by
  have route := Aquinas.MoralChoice.things_chosen_through_action chosen makes uses involves tool intervention production application selectTool
  have h := application _ _ possession
  exact ⟨route,application _ _ byUse,h,fun all => notMade (all _ _ h)⟩

/-- I–II.13.4 arg. 2–3 and ad 2–3. Contemplation includes intellectual assent. Nominating a bishop or civic ruler gives the elector a constitutive act. One who performs no act toward the appointment has no such electoral role. -/
theorem assenting_to_an_opinion_is_an_internal_act_and_nominating_a_candidate_an_electors_act {Act Object Person : Type}
    (assent naming : Act)
    (opinion office : Object)
    (voter bystander : Person)
    (actOf : Person → Act → Prop)
    (toward : Act → Object → Prop)
    (external : Act → Prop)
    (elects : Person → Object → Prop)
    (assents : actOf voter assent ∧ toward assent opinion ∧ ¬ external assent)
    (nominates : actOf voter naming ∧ toward naming office)
    (requiredAct : ∀ a obj, elects a obj → ∃ x, actOf a x ∧ toward x obj)
    (bystands : ¬ (∃ x, actOf bystander x ∧ toward x office)) :
    (∃ x, actOf voter x ∧ toward x opinion ∧ ¬ external x) ∧ (∃ x, actOf voter x ∧ toward x office) ∧ ¬ elects bystander office := by
  exact ⟨⟨assent,assents⟩,⟨naming,nominates⟩,fun h => bystands (requiredAct _ _ h)⟩

/-- I–II.13.5 arg. 1–2, s.c., co. and ad 1–2. One can wish for a task regarded as impossible if it were possible. A different task may be chosen through mistaken belief in its feasibility. Actual incapacity is compatible with both cases. -/
theorem a_conditional_wish_and_an_erroneously_chosen_project_have_different_conditions {Task : Type}
    (wish project : Task)
    (wouldWant chosen effective appearsFeasible feasible : Task → Prop)
    (route : ∀ t, chosen t → effective t)
    (judged : ∀ t, effective t → appearsFeasible t)
    (wishes : wouldWant wish)
    (seenLimit : ¬ appearsFeasible wish)
    (undertaken : chosen project)
    (incapacity : ¬ feasible wish ∧ ¬ feasible project) :
    (wouldWant wish ∧ ¬ chosen wish ∧ ¬ feasible wish) ∧ (chosen project ∧ appearsFeasible project ∧ ¬ feasible project) ∧ wish ≠ project := by
  have no := Aquinas.MoralChoice.choice_requires_apparent_possibility chosen effective appearsFeasible wish route judged seenLimit
  exact ⟨⟨wishes,no,incapacity.1⟩,⟨undertaken,judged _ (route _ undertaken),incapacity.2⟩,fun h => no (h ▸ undertaken)⟩

/-- I–II.13.5 co. The practical inference is indexed to the route actually under counsel. Every situation realizing this route would realize its indispensable step. A possible end by another route need not make every proposed means possible. -/
theorem impossibility_of_one_indispensable_step_blocks_that_route_to_the_end {Case : Type}
    (byRoute makesStep achieves : Case → Prop)
    (witness : Case)
    (indispensable : ∀ w, byRoute w → makesStep w)
    (impossible : ∀ w, ¬ makesStep w)
    (otherWay : achieves witness) :
    (¬ (∃ w, byRoute w)) ∧ (∃ w, achieves w ∧ ¬ byRoute w) := by
  have no : ∀ w, ¬ byRoute w := fun w h => impossible w (indispensable w h)
  exact ⟨fun ⟨w,h⟩ => no w h,⟨witness,otherWay,no witness⟩⟩

/-- I–II.13.5 arg. 3 and ad 3. A monk’s preliminary assessment can differ from the practical assessment on which he attempts the work after an order persists. Either success or failure is consistent with making the same attempt. -/
theorem deference_to_a_superior_can_reopen_an_attempt_without_ensuring_its_success {Case : Type}
    (first second : Case)
    (initial accepts attempts succeeds : Case → Prop)
    (ownEstimate : ¬ initial first ∧ ¬ initial second)
    (deference : accepts first ∧ accepts second)
    (obedience : ∀ w, accepts w → attempts w)
    (outcomes : succeeds first ∧ ¬ succeeds second) :
    (attempts first ∧ attempts second) ∧ ¬ (∀ w, attempts w → initial w) ∧ ¬ (∀ w, attempts w → succeeds w) := by
  have a := obedience _ deference.1
  have b := obedience _ deference.2
  exact ⟨⟨a,b⟩,fun all => ownEstimate.1 (all _ a),fun all => outcomes.2 (all _ b)⟩

/-- I–II.13.6 s.c. and co. Aquinas distinguishes acting or abstaining from choosing this or that. The will’s adherence to happiness can persist in a state with no selection and in states that select different particular goods. -/
theorem liberty_in_exercising_an_act_and_liberty_among_particular_goods_are_distinct {Case Good : Type}
    (rest left right : Case)
    (a b : Good)
    (picks : Case → Good → Prop)
    (willsHappiness : Case → Prop)
    (always : ∀ w, willsHappiness w)
    (omission : ∀ g, ¬ picks rest g)
    (alternatives : picks left a ∧ picks right b)
    (different : a ≠ b)
    (single : ∀ w x y, picks w x → picks w y → x = y) :
    (willsHappiness rest ∧ ¬ (∃ g, picks rest g)) ∧ (willsHappiness left ∧ picks left a ∧ ¬ picks left b) ∧ (willsHappiness right ∧ picks right b ∧ ¬ picks right a) := by
  exact ⟨⟨always _,fun ⟨g,h⟩ => omission _ h⟩,⟨always _,alternatives.1,fun h => different (single _ _ _ alternatives.1 h)⟩,⟨always _,alternatives.2,fun h => different (single _ _ _ h alternatives.2)⟩⟩

/-- I–II.13.6 co. The same particular means can attract under a good aspect and admit refusal because of a defect. The argument places happiness outside the class to which Aquinas ascribes this defect. -/
theorem a_means_open_to_refusal_can_be_appraised_as_a_good_under_another_aspect {Good : Type}
    (means particular defect mayRefuse necessary attractive : Good → Prop)
    (candidate happiness : Good)
    (relative : ∀ x, means x → particular x)
    (limits : ∀ x, particular x → defect x)
    (avoid : ∀ x, defect x → mayRefuse x)
    (necessity : ∀ x, necessary x → ¬ mayRefuse x)
    (proposed : means candidate)
    (appeal : attractive candidate)
    (perfect : ¬ defect happiness) :
    (attractive candidate ∧ mayRefuse candidate ∧ ¬ necessary candidate) ∧ ¬ means happiness := by
  have no := Aquinas.MoralChoice.particular_goods_leave_choice_open means particular defect mayRefuse necessary candidate relative limits avoid necessity proposed
  exact ⟨⟨appeal,avoid _ (limits _ (relative _ proposed)),no⟩,fun h => perfect (limits _ (relative _ h))⟩

/-- I–II.13.6 arg. 1–2 and ad 1–2. An end can be reached without a proposed means. Even an indispensable means can be considered without recognizing the dependence. The conditional necessity of motion if one runs does not entail an unconditional necessity of motion. -/
theorem conditional_necessity_of_motion_while_running_allows_a_case_without_motion {Case : Type}
    (runner resting : Case)
    (runs moves reaches usesStep seesNeed : Case → Prop)
    (implication : ∀ w, runs w → moves w)
    (exercise : runs runner)
    (still : ¬ moves resting)
    (withoutStep : reaches resting ∧ ¬ usesStep resting)
    (unrecognized : ¬ seesNeed runner) :
    (moves runner ∧ ¬ runs resting) ∧ ¬ (∀ w, moves w) ∧ ¬ (∀ w, reaches w → usesStep w) ∧ (runs runner ∧ ¬ seesNeed runner) := by
  exact ⟨⟨implication _ exercise,fun h => still (implication _ h)⟩,fun all => still (all resting),fun all => withoutStep.2 (all _ withoutStep.1),exercise,unrecognized⟩

/-- I–II.13.6 arg. 3 and ad 3. The hungry person faces two foods at the same distance and equally desirable under the given comparison. Attending to a further condition can distinguish them. This defeats the inference from the initial symmetry alone. -/
theorem equality_under_one_comparison_does_not_require_equality_under_every_consideration {Food : Type}
    (left right : Food)
    (distance firstMeasure : Food → Nat)
    (furtherReason : Food → Prop)
    (equalDistance : distance left = distance right)
    (equalTaste : firstMeasure left = firstMeasure right)
    (additional : furtherReason left ∧ ¬ furtherReason right) :
    left ≠ right ∧ ¬ (∀ x y, distance x = distance y → firstMeasure x = firstMeasure y → (furtherReason x ↔ furtherReason y)) := by
  exact ⟨fun h => additional.2 (h ▸ additional.1),fun all => additional.2 ((all _ _ equalDistance equalTaste).1 additional.1)⟩

end Aquinas.WhatCanBeChosen
