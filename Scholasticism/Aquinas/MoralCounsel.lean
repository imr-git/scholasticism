import Scholasticism.Aquinas.MoralChoice

namespace Aquinas.MoralCounsel

/-- I-II.14.1. Judgment about an uncertain practical particular requires an antecedent rational inquiry. -/
theorem uncertainty_calls_for_inquiry
    {G : Type}
    (chosen judged uncertain investigated : G → Prop)
    (g : G)
    (practical : ∀ x, chosen x → judged x)
    (inquiry : ∀ x, judged x → uncertain x → investigated x)
    (doubt : uncertain g)
    (h : chosen g) :
    investigated g := inquiry g (practical g h) doubt

/-- I-II.14.2. What one line of inquiry presupposes as end may become a means considered in another. -/
theorem counsel_is_relative_to_an_end
    {R G : Type}
    (assumesEnd considersMeans queries : R → G → Prop)
    (medical higher : R)
    (health : G)
    (first : assumesEnd medical health)
    (subordinate : considersMeans higher health)
    (given : ∀ r g, assumesEnd r g → ¬ queries r g)
    (openIssue : ∀ r g, considersMeans r g → queries r g) :
    ¬ queries medical health ∧ queries higher health ∧ medical ≠ higher := by
  have settled := given medical health first
  have openQuestion := openIssue higher health subordinate
  exact ⟨settled, openQuestion, fun eq => settled (eq ▸ openQuestion)⟩

/-- I-II.14.3. Several deliberators can jointly consider a circumstance missed by one. -/
theorem counsel_collects_overlooked_circumstances
    {P C : Type}
    (notices : P → C → Prop)
    (inCouncil : P → Prop)
    (first second : P)
    (c : C)
    (others : inCouncil second)
    (observed : notices second c)
    (missed : ¬ notices first c) :
    (∃ p, inCouncil p ∧ notices p c) ∧ first ≠ second := ⟨⟨second, others, observed⟩, fun eq => missed (eq ▸ observed)⟩

/-- I-II.14.4. Craft rules and negligible differences independently remove practical doubt. -/
theorem settled_or_negligible_matters_need_no_counsel
    {G : Type}
    (settled negligible doubtful debated : G → Prop)
    (g : G)
    (inquiry : ∀ x, debated x → doubtful x)
    (fixed : ∀ x, settled x → ¬ doubtful x)
    (slight : ∀ x, negligible x → ¬ doubtful x)
    (alternatives : settled g ∨ negligible g) :
    ¬ debated g := fun h => (alternatives.elim (fixed g) (slight g)) (inquiry g h)

/-- I-II.14.5. Counsel begins with a future end and traces its conditions in the reverse order of execution. -/
theorem counsel_resolves_from_end_to_means
    {G : Type}
    (requiredFor earlierInExecution priorInInquiry : G → G → Prop)
    (first middle endGood : G)
    (immediate : requiredFor first middle)
    (remote : requiredFor middle endGood)
    (causal : ∀ x y, requiredFor x y → earlierInExecution x y)
    (resolve : ∀ x y, requiredFor x y → priorInInquiry y x) :
    (earlierInExecution first middle ∧ earlierInExecution middle endGood) ∧ (priorInInquiry endGood middle ∧ priorInInquiry middle first) := ⟨⟨causal first middle immediate, causal middle endGood remote⟩, ⟨resolve middle endGood remote, resolve first middle immediate⟩⟩

/-- I-II.14.6. The last conclusion of a completed deliberation lies in present power and furnishes the first act of execution. -/
theorem counsel_stops_at_the_first_doable_act
    {G : Type}
    (immediatelyDoable finalConclusion firstExecutable : G → Prop)
    (inquiryReaches : G → Prop)
    (complete : ∃ x, inquiryReaches x ∧ immediatelyDoable x)
    (terminus : ∀ x, inquiryReaches x → immediatelyDoable x → finalConclusion x)
    (beginning : ∀ x, finalConclusion x → immediatelyDoable x → firstExecutable x) :
    ∃ x, finalConclusion x ∧ firstExecutable x := by
  obtain ⟨x, hx, doable⟩ := complete
  have last := terminus x hx doable
  exact ⟨x, last, beginning x last doable⟩

end Aquinas.MoralCounsel
