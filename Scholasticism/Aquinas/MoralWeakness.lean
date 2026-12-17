import Scholasticism.Aquinas.MoralIgnorance

namespace Aquinas.MoralWeakness

/-- I-II.77.1. Passion can fix the imagination on its object and thereby alter the practical judgment followed by will. -/
theorem passion_can_move_the_will_through_judgment
    {A : Type}
    (imaginationFixed alteredJudgment willMoved : A → Prop)
    (a : A)
    (attention : imaginationFixed a)
    (estimate : ∀ x, imaginationFixed x → alteredJudgment x)
    (practical : ∀ x, alteredJudgment x → willMoved x) :
    willMoved a := practical a (estimate a attention)

/-- I-II.77.2. One can know the universal rule in habit while passion blocks its actual application here. -/
theorem knowledge_in_habit_does_not_entail_particular_application
    {A : Type}
    (knowsUniversal passionInterferes appliesHere : A → Prop)
    (a : A)
    (habit : knowsUniversal a)
    (passion : passionInterferes a)
    (impediment : ∀ x, passionInterferes x → ¬ appliesHere x) :
    ¬ (∀ x, knowsUniversal x → appliesHere x) := fun h => impediment a passion (h a habit)

/-- I-II.77.3. Disorder in subordinate appetite can obstruct the operation which reason prescribes and so constitute weakness in action. -/
theorem weakness_is_the_impairment_of_due_governance
    {A : Type}
    (resistsRule obstructsDueAct weakness : A → Prop)
    (a : A)
    (passion : resistsRule a)
    (impairment : ∀ x, resistsRule x → obstructsDueAct x)
    (analogy : ∀ x, obstructsDueAct x → weakness x) :
    weakness a := analogy a (impairment a passion)

/-- I-II.77.4. Aquinas traces the inordinate willing of a temporal good for oneself to the love through which one wills oneself that good. -/
theorem inordinate_self_love_underlies_the_appropriation_of_apparent_good
    {A : Type}
    (sins wantsTemporalWrongly inordinateSelfLove : A → Prop)
    (a : A)
    (fault : sins a)
    (conversion : ∀ x, sins x → wantsTemporalWrongly x)
    (love : ∀ x, wantsTemporalWrongly x → inordinateSelfLove x) :
    inordinateSelfLove a := love a (conversion a fault)

/-- I-II.77.5. The flesh, eyes and pride divide desire by the bodily, apprehended or arduous good sought. -/
theorem the_threefold_division_follows_the_good_sought
    {A : Type}
    (bodily imagined arduous flesh eyes pride : A → Prop)
    (a : A)
    (objectClass : bodily a ∨ imagined a ∨ arduous a)
    (naturalDesire : ∀ x, bodily x → flesh x)
    (curiosity : ∀ x, imagined x → eyes x)
    (excellence : ∀ x, arduous x → pride x) :
    flesh a ∨ eyes a ∨ pride a := by
  rcases objectClass with b | i | d
  · exact Or.inl (naturalDesire a b)
  · exact Or.inr (Or.inl (curiosity a i))
  · exact Or.inr (Or.inr (excellence a d))

/-- I-II.77.6. Antecedent impulse reducing control mitigates while passion proceeding from intense choice can indicate its strength. -/
theorem the_order_of_passion_to_choice_changes_its_significance
    {A : Type}
    (diminishesControl manifestsChoice mitigates indicatesIntensity : A → Prop)
    (antecedent consequent : A)
    (priorImpulse : diminishesControl antecedent)
    (subsequentMotion : manifestsChoice consequent)
    (control : ∀ x, diminishesControl x → mitigates x)
    (expression : ∀ x, manifestsChoice x → indicatesIntensity x) :
    mitigates antecedent ∧ indicatesIntensity consequent := ⟨control antecedent priorImpulse, expression consequent subsequentMotion⟩

/-- I-II.77.7. If a passion not voluntarily induced wholly disables reason, the resulting act is involuntary and is excused. -/
theorem unwilled_total_loss_of_reason_excuses
    {A : Type}
    (unwilled totalLoss whollyInvoluntary voluntary culpable : A → Prop)
    (a : A)
    (origin : unwilled a)
    (reason : totalLoss a)
    (effect : ∀ x, unwilled x → totalLoss x → whollyInvoluntary x)
    (control : ∀ x, whollyInvoluntary x → ¬ voluntary x)
    (imputation : ∀ x, culpable x → voluntary x) :
    ¬ culpable a := Aquinas.MoralSinGravity.complete_involuntariness_excludes_sin culpable voluntary whollyInvoluntary a (effect a origin reason) control imputation

/-- I-II.77.8. Passion leaves room for mortal fault when deliberation and consent in grave matter remain. -/
theorem passion_can_coexist_with_deliberate_mortal_choice
    {A : Type}
    (passion graveMatter deliberates consents mortal : A → Prop)
    (a : A)
    (impulse : passion a)
    (facts : graveMatter a ∧ deliberates a ∧ consents a)
    (judgmentRule : ∀ x, graveMatter x → deliberates x → consents x → mortal x) :
    ∃ x, passion x ∧ mortal x := ⟨a, impulse, judgmentRule a facts.1 facts.2.1 facts.2.2⟩

end Aquinas.MoralWeakness
