import Scholasticism.Aquinas.MoralTheologicalVirtues

namespace Aquinas.MoralVirtueOrigins

/-- I-II.63.1. A natural beginning determined to one manner of operation falls short of virtue across variable circumstances. -/
theorem natural_aptitude_leaves_variable_action_to_formation
    {H : Type}
    (naturalBeginning fixedMode complete : H → Prop)
    (h : H)
    (aptitude : naturalBeginning h)
    (determination : ∀ x, naturalBeginning x → fixedMode x)
    (circumstances : ∀ x, complete x → ¬ fixedMode x) :
    naturalBeginning h ∧ ¬ complete h := ⟨aptitude, fun c => circumstances h c (determination h aptitude)⟩

/-- I-II.63.2. A good measured exclusively by divine law cannot be produced by human practice proceeding under the rule of human reason. -/
theorem practice_cannot_exceed_the_measure_of_its_principle
    {H : Type}
    (acquired humanMeasure divineMeasure : H → Prop)
    (h : H)
    (higher : divineMeasure h)
    (exceeds : ¬ humanMeasure h)
    (practice : ∀ v, acquired v → humanMeasure v) :
    divineMeasure h ∧ ¬ acquired h := ⟨higher, fun a => exceeds (practice h a)⟩

/-- I-II.63.3. Applying the proportion of a habit to its principle yields an infused disposition corresponding to a theological principle. -/
theorem supernatural_principle_calls_for_proportionate_operative_habit
    {P H : Type}
    (theological : P → Prop)
    (corresponds : H → P → Prop)
    (infused : H → Prop)
    (p : P)
    (given : theological p)
    (proportion : ∀ x, theological x → ∃ h, corresponds h x)
    (origin : ∀ h x, corresponds h x → theological x → infused h) :
    ∃ h, corresponds h p ∧ infused h := by
  obtain ⟨h, c⟩ := proportion p given
  exact ⟨h, c, origin h p c given⟩

/-- I-II.63.4. Applying the previously established criterion of formal relation to temperance distinguishes the acquired and infused species. -/
theorem different_rules_specify_two_temperances
    {H R S : Type}
    (ruleOf : H → R)
    (kind : H → S)
    (acquired infused : H)
    (measure : ruleOf acquired ≠ ruleOf infused)
    (criterion : ∀ x y, kind x = kind y → ruleOf x = ruleOf y) :
    kind acquired ≠ kind infused := Aquinas.MoralVirtueSpecies.different_relations_to_reason_specify_habits ruleOf kind acquired infused measure criterion

end Aquinas.MoralVirtueOrigins
