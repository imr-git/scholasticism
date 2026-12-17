import Scholasticism.Aquinas.MoralIntention

namespace Aquinas.MoralChoice

/-- I-II.13.1. Choice has its substantial act from appetite and its determinate ordering from the judgment of reason. -/
theorem choice_is_appetite_informed_by_reason
    {A : Type}
    (chosen movesToGood orderedByJudgment appetitive rationalForm : A → Prop)
    (a : A)
    (elements : ∀ x, chosen x → movesToGood x ∧ orderedByJudgment x)
    (substance : ∀ x, movesToGood x → appetitive x)
    (form : ∀ x, orderedByJudgment x → rationalForm x)
    (h : chosen a) :
    appetitive a ∧ rationalForm a := ⟨substance a (elements a h).1, form a (elements a h).2⟩

/-- I-II.13.2. Election needs distinct alternatives whereas brute sensitive appetite is fixed in the relevant case. -/
theorem determination_to_one_excludes_choice
    {P G : Type}
    (chooses beast : P → Prop)
    (available : P → G → Prop)
    (b : P)
    (options : ∀ p, chooses p → ∃ x y, available p x ∧ available p y ∧ x ≠ y)
    (fixed : ∀ p x y, beast p → available p x → available p y → x = y)
    (animal : beast b) :
    ¬ chooses b := by
  intro h
  obtain ⟨x, y, hx, hy, ne⟩ := options b h
  exact ne (fixed b x y animal hx hy)

/-- I-II.13.3. Choice settles the conclusion of a practical inference whose end is already presupposed. -/
theorem an_end_as_principle_is_not_chosen
    {R G : Type}
    (chosen conclusion presupposed : R → G → Prop)
    (practicalOrder : R)
    (endGood : G)
    (choice : ∀ r g, chosen r g → conclusion r g)
    (excludes : ∀ r g, presupposed r g → ¬ conclusion r g)
    (givenEnd : presupposed practicalOrder endGood) :
    ¬ chosen practicalOrder endGood := fun h => excludes practicalOrder endGood givenEnd (choice practicalOrder endGood h)

/-- I-II.13.4. Choosing a thing as a means requires an action by which the agent makes or uses it. -/
theorem things_chosen_through_action
    {G Act : Type}
    (chosen : G → Prop)
    (makes uses involves : Act → G → Prop)
    (thing : G)
    (mediation : ∀ g, chosen g → ∃ a, makes a g ∨ uses a g)
    (production : ∀ a g, makes a g → involves a g)
    (application : ∀ a g, uses a g → involves a g)
    (h : chosen thing) :
    ∃ a, involves a thing := by
  obtain ⟨a, hm⟩ := mediation thing h
  exact ⟨a, hm.elim (production a thing) (application a thing)⟩

/-- I-II.13.5. Choice is of means thought capable of attaining the end, so perceived impossibility excludes choice. -/
theorem choice_requires_apparent_possibility
    {G : Type}
    (chosen appearsEffective appearsPossible : G → Prop)
    (means : G)
    (reason : ∀ g, chosen g → appearsEffective g)
    (meansToEnd : ∀ g, appearsEffective g → appearsPossible g)
    (seenImpossible : ¬ appearsPossible means) :
    ¬ chosen means := fun h => seenImpossible (meansToEnd means (reason means h))

/-- I-II.13.6. A particular good can be considered under a defect and so admits refusal. -/
theorem particular_goods_leave_choice_open
    {G : Type}
    (means particular seenDeficient canRefuse necessaryChoice : G → Prop)
    (g : G)
    (relative : ∀ x, means x → particular x)
    (limits : ∀ x, particular x → seenDeficient x)
    (avoid : ∀ x, seenDeficient x → canRefuse x)
    (necessity : ∀ x, necessaryChoice x → ¬ canRefuse x)
    (m : means g) :
    ¬ necessaryChoice g := fun h => necessity g h (avoid g (limits g (relative g m)))

end Aquinas.MoralChoice
