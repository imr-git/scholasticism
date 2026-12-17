import Scholasticism.Aquinas.MoralAcquisition

namespace Aquinas.MoralVoluntary

/-- I-II.6.1. A properly human act originates from within with knowledge of its end. -/
theorem known_end_and_internal_origin
    {Act G : Type}
    (human internal : Act → Prop)
    (intended known : Act → G → Prop)
    (a : Act)
    (deliberation : ∀ x, human x → internal x)
    (object : ∀ x, human x → ∃ g, intended x g)
    (apprehension : ∀ x g, intended x g → known x g)
    (h : human a) :
    internal a ∧ (∃ g, intended a g ∧ known a g) := by
  obtain ⟨g, hg⟩ := object a h
  exact ⟨deliberation a h, g, hg, apprehension a g hg⟩

/-- I-II.6.2. A brute senses its end but lacks the rational apprehension required for perfect voluntariness. -/
theorem animal_voluntary_in_an_imperfect_sense
    {Act : Type}
    (animal internal sensesEnd knowsRatio rational : Act → Prop)
    (a : Act)
    (brute : animal a)
    (selfMotion : ∀ x, animal x → internal x ∧ sensesEnd x)
    (reason : ∀ x, knowsRatio x → rational x)
    (nonrational : ∀ x, animal x → ¬ rational x) :
    (internal a ∧ sensesEnd a) ∧ ¬ knowsRatio a := ⟨selfMotion a brute, fun k => nonrational a brute (reason a k)⟩

/-- I-II.6.3. The pilot who can and ought to steer may be the indirect cause of the resulting wreck. -/
theorem omission_imputable_without_positive_act
    {P E : Type}
    (canPrevent duty occursThroughOmission liable : P → E → Prop)
    (positiveAct : P → Prop)
    (pilot : P)
    (wreck : E)
    (capacity : canPrevent pilot wreck)
    (office : duty pilot wreck)
    (event : occursThroughOmission pilot wreck)
    (idle : ¬ positiveAct pilot)
    (attribution : ∀ p e, canPrevent p e → duty p e → occursThroughOmission p e → liable p e) :
    liable pilot wreck ∧ ¬ positiveAct pilot := ⟨attribution pilot wreck capacity office event, idle⟩

/-- I-II.6.4. Elicited willing is an inclination from within whereas violence imposes an opposite source. -/
theorem elicited_willing_excludes_coercion
    {Act : Type}
    (elicited fromInclination violent : Act → Prop)
    (a : Act)
    (source : ∀ x, elicited x → fromInclination x)
    (outside : ∀ x, violent x → ¬ fromInclination x)
    (will : elicited a) :
    ¬ violent a := fun v => outside a v (source a will)

/-- I-II.6.5. An externally forced movement of a knowing agent opposes the agent’s inclination. -/
theorem violence_and_involuntariness
    {Act : Type}
    (forced opposingInclination knowing againstWill involuntary : Act → Prop)
    (a : Act)
    (extrinsic : ∀ x, forced x → opposingInclination x)
    (cognitive : ∀ x, knowing x → opposingInclination x → againstWill x)
    (refusal : ∀ x, againstWill x → involuntary x)
    (force : forced a)
    (knows : knowing a) :
    involuntary a := refusal a (cognitive a knows (extrinsic a force))

/-- I-II.6.6. The sailor chooses to jettison cargo in the storm while resisting the same loss in the abstract. -/
theorem fear_changes_the_circumstances_of_choice
    {Situation Act : Type}
    (chooses refuses : Situation → Act → Prop)
    (storm calm : Situation)
    (throwCargo : Act)
    (lesserEvil : chooses storm throwCargo)
    (abstracted : refuses calm throwCargo)
    (opposition : ∀ s a, refuses s a → ¬ chooses s a) :
    chooses storm throwCargo ∧ ¬ chooses calm throwCargo ∧ storm ≠ calm := by
  have n := opposition calm throwCargo abstracted
  exact ⟨lesserEvil, n, fun eq => n (eq ▸ lesserEvil)⟩

/-- I-II.6.7. Desire inclines the will toward its object while involuntariness involves opposition to the will. -/
theorem concupiscence_inclines_toward_the_object
    {Act : Type}
    (desired inclined againstWill involuntary : Act → Prop)
    (a : Act)
    (attraction : ∀ x, desired x → inclined x)
    (opposition : ∀ x, inclined x → ¬ againstWill x)
    (repugnance : ∀ x, involuntary x → againstWill x)
    (d : desired a) :
    ¬ involuntary a := fun h => opposition a (attraction a d) (repugnance a h)

/-- I-II.6.8. Counterfactual refusal distinguishes antecedent ignorance from an ignorance merely accompanying the act. -/
theorem antecedent_and_concomitant_ignorance
    {Act : Type}
    (omittedKnowledge wouldDoIfInformed voluntaryIgnorance againstWill : Act → Prop)
    (antecedent concomitant : Act)
    (unaware : omittedKnowledge antecedent)
    (inculpable : ¬ voluntaryIgnorance antecedent)
    (avoid : ¬ wouldDoIfInformed antecedent)
    (unchanged : wouldDoIfInformed concomitant)
    (contrary : ∀ x, omittedKnowledge x → ¬ voluntaryIgnorance x → ¬ wouldDoIfInformed x → againstWill x)
    (aligned : ∀ x, wouldDoIfInformed x → ¬ againstWill x) :
    againstWill antecedent ∧ ¬ againstWill concomitant := ⟨contrary antecedent unaware inculpable avoid, aligned concomitant unchanged⟩

end Aquinas.MoralVoluntary
