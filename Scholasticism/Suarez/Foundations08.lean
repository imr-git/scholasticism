/-! Arguments from Suárez, Disputation 8. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 8.1 §§3–8. An affirmation is true when its predicate applies as asserted. A denial is true when
    the predicate fails to apply as denied. A sentence can express either judgment. It is the
    thinker who undertakes the commitment to how things stand. -/
theorem truth_of_composition_and_division
    {α : Type u} {β : Type v}
    (affirms denies : α)
    (content : β)
    (stateObtains : β → Prop)
    (trueJudgment : α → Prop)
    (affirmation : trueJudgment affirms ↔ stateObtains content)
    (negation : trueJudgment denies ↔ ¬ stateObtains content)
    : (trueJudgment affirms ∨ trueJudgment denies) ∧ ¬ (trueJudgment affirms ∧ trueJudgment denies) := by
  constructor
  · by_cases h : stateObtains content
    · exact Or.inl (affirmation.mpr h)
    · exact Or.inr (negation.mpr h)
  · intro h
    exact (negation.mp h.2) (affirmation.mp h.1)

/-- DM 8.2 §§6–10, 16–18. Hold fixed the intrinsic character of a judgment and vary whether the object
    is as represented. Its truth value can change. An extra intrinsic feature of the act cannot be
    required to account for that change. -/
theorem truth_connotes_the_object
    {α : Type u} {β : Type v}
    (atFirst atSecond : α)
    (intrinsicCharacter : α → β)
    (objectIsAsRepresented trueJudgment : α → Prop)
    (sameAct : intrinsicCharacter atFirst = intrinsicCharacter atSecond)
    (change : objectIsAsRepresented atFirst ∧ ¬ objectIsAsRepresented atSecond)
    (truthCondition : ∀ x, trueJudgment x ↔ objectIsAsRepresented x)
    : ¬ (∀ x y, intrinsicCharacter x = intrinsicCharacter y → (trueJudgment x ↔ trueJudgment y)) := by
  intro intrinsicOnly
  have ht := (truthCondition _).mpr change.1
  exact change.2 ((truthCondition _).mp ((intrinsicOnly _ _ sameAct).mp ht))

/-- DM 8.3 §§6–9, 17–19. A concept can represent an object accurately. A judgment additionally asserts
    that things are as represented. Making a true judgment requires no second assertion that the
    first agrees with reality. -/
theorem simple_and_complex_truth
    {α : Type u}
    (nonassertiveThought judgmentAct : α)
    (faithful asserts correctRepresentation trueAsAssertion : α → Prop)
    (instances : faithful nonassertiveThought ∧ ¬ asserts nonassertiveThought ∧ faithful judgmentAct ∧ asserts judgmentAct)
    (representation : ∀ a, faithful a → correctRepresentation a)
    (judgmental : ∀ a, trueAsAssertion a ↔ faithful a ∧ asserts a)
    : correctRepresentation nonassertiveThought ∧ ¬ trueAsAssertion nonassertiveThought ∧ trueAsAssertion judgmentAct := by
  exact ⟨representation _ instances.1, fun h => instances.2.1 ((judgmental _).mp h).2, (judgmental _).mpr instances.2.2⟩

/-- DM 8.4 §§2–8. A thinker can entertain a false proposition without accepting it. Falsity as a
    cognitive error requires judgment. Suárez allows a simpler apprehension to exhibit truth insofar
    as it already involves a limited judgment. -/
theorem truth_requires_judgment
    {α : Type u}
    (entertaining : α)
    (hasJudgment judgesTruly falseJudgment : α → Prop)
    (suspension : ¬ hasJudgment entertaining)
    (truthRequiresJudgment : ∀ a, judgesTruly a → hasJudgment a)
    (errorRequiresAct : ∀ a, falseJudgment a → hasJudgment a)
    : ¬ judgesTruly entertaining ∧ ¬ falseJudgment entertaining := by
  exact ⟨fun h => suspension (truthRequiresJudgment _ h), fun h => suspension (errorRequiresAct _ h)⟩

/-- DM 8.5 §§1–6. As a representation, an artisan’s design can be assessed for accuracy against its
    object. As a plan for making something, it supplies the standard against which the finished
    artifact is assessed. The direction of assessment depends on which role the design occupies. -/
theorem practical_truth_and_exemplar
    {α : Type u}
    (plan house : α)
    (represents isDesignFor assessedAgainstObject assessedAgainstDesign : α → α → Prop)
    (art : represents plan house ∧ isDesignFor plan house)
    (cognitiveMeasure : ∀ a x, represents a x → assessedAgainstObject a x)
    (productiveMeasure : ∀ a x, isDesignFor a x → assessedAgainstDesign x a)
    : assessedAgainstObject plan house ∧ assessedAgainstDesign house plan := by
  exact ⟨cognitiveMeasure _ _ art.1, productiveMeasure _ _ art.2⟩

/-- DM 8.6 §§1–3. A denial gets things right when the proposed predication fails, just as an affirmation
    gets things right when it holds. In either case the thinker can make a true judgment without a
    further judgment about its truth. -/
theorem truth_belongs_equally_to_denial
    {α : Type u}
    (s : α)
    (predicateHolds trueAffirmation trueDenial : α → Prop)
    (affirming : ∀ x, trueAffirmation x ↔ predicateHolds x)
    (denying : ∀ x, trueDenial x ↔ ¬ predicateHolds x)
    : trueDenial s ↔ ¬ trueAffirmation s := by
  exact ⟨fun hd ha => (denying _).mp hd ((affirming _).mp ha), fun hn => (denying _).mpr (fun h => hn ((affirming _).mpr h))⟩

/-- DM 8.7 §§24–29, 33–37. Suárez calls an object true insofar as an intellect can represent it as it
    is. The basis for this capacity lies in the object. It need never actually be considered by a
    human thinker. A product can also be assessed against its maker’s design. -/
theorem transcendental_truth_of_things
    {α : Type u} {β : Type v}
    (realBeing trueThing : α → Prop)
    (representableAsItIs : α → β → Prop)
    (intelligibility : ∀ x, realBeing x → ∃ i, representableAsItIs x i)
    (truthCondition : ∀ x, trueThing x ↔ realBeing x ∧ (∃ i, representableAsItIs x i))
    : ∀ x, trueThing x ↔ realBeing x := by
  intro x
  exact ⟨fun h => ((truthCondition _).mp h).1, fun h => (truthCondition _).mpr ⟨h, intelligibility _ h⟩⟩

/-- DM 8.8 §§8–13. A false judgment can still be a genuine act of judging. Truth applies primarily to
    judgments by their agreement with their objects. Calling a thing true insofar as it can be
    represented accurately is a derivative use. A third attribution, calling an object truly judged,
    refers to an actual judgment. -/
theorem two_senses_of_truth
    {α : Type u}
    (judgmentAct : α)
    (realAct trueThing judgesTruly agrees : α → Prop)
    (realJudgment : realAct judgmentAct)
    (entityTruth : ∀ x, realAct x → trueThing x)
    (discordance : ¬ agrees judgmentAct)
    (cognitiveTruth : ∀ x, judgesTruly x → agrees x)
    : ∃ x, trueThing x ∧ ¬ judgesTruly x := by
  exact ⟨judgmentAct, entityTruth _ realJudgment, fun h => discordance (cognitiveTruth _ h)⟩

end Suarez
