import Scholasticism.Aquinas.MoralOriginalSubject

namespace Aquinas.MoralCapitalVices

/-- I-II.84.1. Wealth supplies access to diverse temporal objects and can thereby facilitate otherwise distinct vices. -/
theorem wealth_can_be_a_general_enabling_condition
    {V O : Type}
    (objectOf : V → O)
    (accessible : O → Prop)
    (facilitated : V → Prop)
    (means : ∀ v, accessible (objectOf v))
    (aid : ∀ v, accessible (objectOf v) → facilitated v) :
    ∀ v, facilitated v := fun v => aid v (means v)

/-- I-II.84.2. Pride figures first in the intention of excellence and wealth provides means in execution. -/
theorem the_root_in_execution_differs_from_the_beginning_in_intention
    {V : Type}
    (endSought suppliesMeans firstInIntention rootInExecution : V → Prop)
    (pride avarice : V)
    (excellence : endSought pride)
    (resources : suppliesMeans avarice)
    (finality : ∀ x, endSought x → firstInIntention x)
    (execution : ∀ x, suppliesMeans x → rootInExecution x) :
    firstInIntention pride ∧ rootInExecution avarice := ⟨finality pride excellence, execution avarice resources⟩

/-- I-II.84.3. Subordinate acts undertaken for the object of a vice are directed by that vice as by a head. -/
theorem a_capital_vice_directs_other_faults_by_the_end
    {V A : Type}
    (forEndOf guidedBy : A → V → Prop)
    (capital : V → Prop)
    (v : V)
    (a : A)
    (head : capital v)
    (endSought : forEndOf a v)
    (finalDirection : ∀ x h, capital h → forEndOf x h → guidedBy x h) :
    guidedBy a v := finalDirection a v head endSought

/-- I-II.84.4. In Aquinas’s account flight from a good may be directed to one’s own difficult good, another’s excellence, or vindictive resistance. -/
theorem sorrow_at_goods_can_take_three_different_directions
    {A : Type}
    (ownDifficult neighborQuiet neighborVindictive sloth envy anger : A → Prop)
    (a : A)
    (division : ownDifficult a ∨ neighborQuiet a ∨ neighborVindictive a)
    (burdensome : ∀ x, ownDifficult x → sloth x)
    (rival : ∀ x, neighborQuiet x → envy x)
    (strikingBack : ∀ x, neighborVindictive x → anger x) :
    sloth a ∨ envy a ∨ anger a := by
  rcases division with h | h | h
  · exact Or.inl (burdensome a h)
  · exact Or.inr (Or.inl (rival a h))
  · exact Or.inr (Or.inr (strikingBack a h))

end Aquinas.MoralCapitalVices
