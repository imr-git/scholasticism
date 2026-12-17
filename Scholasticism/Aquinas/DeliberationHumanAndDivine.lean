import Scholasticism.Aquinas.MoralCounsel
import Scholasticism.Aquinas.Knowledge

namespace Aquinas.DeliberationHumanAndDivine

/-- I–II.14.1 s.c. and co. A doubtful particular about to be chosen needs inquiry before judgment. The object and end of that inquiry mark it as counsel. An inquiry with a different object supplies a counterexample to the converse. -/
theorem inquiry_into_a_doubtful_practical_particular_is_a_proper_kind_of_inquiry {Matter : Type}
    (decision speculation : Matter)
    (chosen judged doubtful investigated practical counsel : Matter → Prop)
    (decisions : ∀ x, chosen x → judged x)
    (questions : ∀ x, judged x → doubtful x → investigated x)
    (doubt : doubtful decision)
    (selects : chosen decision)
    (action : practical decision)
    (domain : ∀ x, counsel x ↔ investigated x ∧ practical x)
    (other : investigated speculation ∧ ¬ practical speculation) :
    counsel decision ∧ (∀ x, counsel x → investigated x) ∧ ¬ (∀ x, investigated x → counsel x) := by
  have search := Aquinas.MoralCounsel.uncertainty_calls_for_inquiry chosen judged doubtful investigated decision decisions questions doubt selects
  exact ⟨(domain _).2 ⟨search,action⟩,fun x h => ((domain x).1 h).1,fun all => other.2 (((domain _).1 (all _ other.1)).2)⟩

/-- I–II.14.1 arg. 1 and ad 1. In Damascene’s expression for deliberation the will gives the matter and the motive of inquiry. Reason elicits the investigation. Conversely, reason’s ordering belongs to choice, whose eliciting faculty is will. -/
theorem the_wills_end_can_move_rational_inquiry_about_what_the_agent_wants_to_do {Act Faculty Project : Type}
    (inquiry decision : Act)
    (reason will : Faculty)
    (elicits motivates orders : Faculty → Act → Prop)
    (plan : Project)
    (seeks examines : Act → Project → Prop)
    (search : elicits reason inquiry ∧ examines inquiry plan)
    (desire : motivates will inquiry ∧ seeks decision plan)
    (choice : elicits will decision ∧ orders reason decision)
    (principal : ∀ u v a, elicits u a → elicits v a → u = v)
    (distinct : reason ≠ will) :
    (examines inquiry plan ∧ seeks decision plan) ∧ (motivates will inquiry ∧ ¬ elicits will inquiry) ∧ (orders reason decision ∧ ¬ elicits reason decision) := by
  exact ⟨⟨search.2,desire.2⟩,⟨desire.1,fun h => distinct (principal _ _ _ search.1 h)⟩,choice.2,fun h => distinct (principal _ _ _ h choice.1)⟩

/-- I–II.14.1 arg. 2 and ad 2. Ephesians 1:11 attributes counsel to God. Aquinas preserves certainty of judgment and removes the human passage from ignorance to knowledge. I.14.7 secures the non-discursive consequence for an effect known in its first cause. -/
theorem the_counsel_of_the_divine_will_can_signify_certainty_without_a_prior_search {Effect : Type}
    (effect inCause unknown inferred certain : Effect → Prop)
    (work : Effect)
    (immediate : ∀ x, effect x → inCause x)
    (known : ∀ x, inCause x → ¬ unknown x)
    (learning : ∀ x, inferred x → unknown x)
    (assured : ∀ x, inCause x → certain x)
    (created : effect work) :
    (certain work ∧ ¬ inferred work) ∧ ¬ (∀ x, certain x → inferred x) := by
  have no := Aquinas.Prima.immediate_knowledge_excludes_discourse Effect effect inCause unknown inferred immediate known learning work created
  have c := assured _ (immediate _ created)
  exact ⟨⟨c,no⟩,fun all => no (all _ c)⟩

/-- I–II.14.1 arg. 3 and ad 3. In 1 Corinthians 7:25 Paul gives counsel concerning virgins without claiming a command. Aquinas distinguishes the confidence of the wise about the good from its reception by hearers who do not share that judgment. -/
theorem what_is_settled_for_the_person_giving_counsel_can_remain_uncertain_to_its_recipient {Matter Person : Type}
    (giver hearer : Person)
    (matter : Matter)
    (sure : Person → Matter → Prop)
    (advises commands : Person → Matter → Prop)
    (settled : sure giver matter)
    (unsettled : ¬ sure hearer matter)
    (pauline : advises giver matter ∧ ¬ commands giver matter) :
    giver ≠ hearer ∧ ¬ (∀ x y m, advises x m → sure y m) ∧ ¬ (∀ x m, advises x m → commands x m) := by
  exact ⟨fun eq => unsettled (eq ▸ settled),fun all => unsettled (all giver hearer matter pauline.1),fun all => pauline.2 (all _ _ pauline.1)⟩

/-- I–II.14.2 arg. 1–2, s.c., co. and both replies. An action may be an end in one inquiry and a question in another. Calling the object a human operation does not settle its practical role. Aquinas compares principles in distinct demonstrations. -/
theorem one_inquiry_can_presuppose_as_an_end_the_operation_another_inquiry_calls_into_question {Inquiry Object : Type}
    (first second : Inquiry)
    (operation : Object)
    (assumesEnd proposes debates : Inquiry → Object → Prop)
    (humanAct : Object → Prop)
    (fixed : assumesEnd first operation)
    (subordinate : proposes second operation)
    (settled : ∀ r g, assumesEnd r g → ¬ debates r g)
    (openIssue : ∀ r g, proposes r g → debates r g)
    (act : humanAct operation) :
    (¬ debates first operation ∧ debates second operation ∧ first ≠ second) ∧ ¬ (∀ r g, humanAct g → debates r g) ∧ ¬ assumesEnd second operation := by
  have h := Aquinas.MoralCounsel.counsel_is_relative_to_an_end assumesEnd proposes debates first second operation fixed subordinate settled openIssue
  exact ⟨h,fun all => h.1 (all first operation act),fun yes => settled _ _ yes h.2.1⟩

end Aquinas.DeliberationHumanAndDivine
