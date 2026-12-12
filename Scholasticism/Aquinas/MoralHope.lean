import Scholasticism.Aquinas.MoralSorrowValue

namespace Aquinas.MoralHope

/-- I-II.40.1. Desire can concern an easy future good; hope has the additional requirement of arduous attainment. -/
theorem hope_is_narrower_than_desire
    {G : Type}
    (desired hoped arduous futureGood possible : G → Prop)
    (easy : G)
    (division : ∀ x, hoped x → futureGood x ∧ arduous x ∧ possible x)
    (craving : desired easy)
    (facility : ¬ arduous easy) :
    desired easy ∧ ¬ hoped easy := ⟨craving, fun h => facility (division easy h).2.1⟩

/-- I-II.40.2. Knowing a possible good presents the object while hope extends appetite toward it. -/
theorem hope_is_appetite_following_knowledge
    {A : Type}
    (hope considers movement appetitive : A → Prop)
    (a : A)
    (object : ∀ x, hope x → considers x ∧ movement x)
    (tendency : ∀ x, movement x → appetitive x)
    (h : hope a) :
    considers a ∧ appetitive a := ⟨(object a h).1, tendency a (object a h).2⟩

/-- I-II.40.3. Aquinas reads approach to reachable prey and refusal to pursue remote prey as signs of sensitive appraisal of attainability. -/
theorem animal_hope_inferred_from_selective_pursuit
    {G : Type}
    (pursues judgedReachable : G → Prop)
    (near distant : G)
    (approach : pursues near)
    (remote : ¬ judgedReachable distant)
    (sign : ∀ x, pursues x → judgedReachable x) :
    judgedReachable near ∧ ¬ pursues distant := ⟨sign near approach, fun h => remote (sign distant h)⟩

/-- I-II.40.4. Hope and despair face the same arduous good under incompatible estimates of attainability. -/
theorem despair_recedes_from_the_same_good
    {P G : Type}
    (hopes despairs possible : P → G → Prop)
    (p : P)
    (g : G)
    (approach : ∀ x y, hopes x y → possible x y)
    (retreat : ∀ x y, despairs x y → ¬ possible x y)
    (hope : hopes p g) :
    ¬ despairs p g := fun h => retreat p g h (approach p g hope)

/-- I-II.40.5. Experience can increase ability or correct the estimate of ability; a disappointing experience can remove hope. -/
theorem experience_changes_hope_in_two_ways
    {P : Type}
    (trained failure actualPower believesPossible hopeful : P → Prop)
    (successful disappointed : P)
    (practice : trained successful)
    (skill : ∀ x, trained x → actualPower x)
    (failed : failure disappointed)
    (correction : ∀ x, failure x → ¬ believesPossible x)
    (hope : ∀ x, hopeful x → believesPossible x) :
    actualPower successful ∧ ¬ hopeful disappointed := ⟨skill successful practice, fun h => correction disappointed failed (hope disappointed h)⟩

/-- I-II.40.6. Inexperience of obstacles can make an arduous good appear attainable and increase hope. -/
theorem inexperience_can_raise_expectation
    {P : Type}
    (inexperienced expectsPossible seesArduousGood hopeful : P → Prop)
    (p : P)
    (youth : inexperienced p)
    (desire : seesArduousGood p)
    (estimate : ∀ x, inexperienced x → expectsPossible x)
    (object : ∀ x, seesArduousGood x → expectsPossible x → hopeful x) :
    hopeful p := object p desire (estimate p youth)

/-- I-II.40.7. Hope presupposes love of the good it seeks and can produce love of a helper through whom that good seems possible. -/
theorem loved_good_and_trusted_helper
    {P G : Type}
    (hopesFor lovesGood : P → G → Prop)
    (hopesThrough lovesHelper : P → P → Prop)
    (expectsAid : P → P → G → Prop)
    (p helper : P)
    (g : G)
    (hope : hopesFor p g)
    (help : expectsAid p helper g)
    (attraction : ∀ x y, hopesFor x y → lovesGood x y)
    (reliance : ∀ x z y, hopesFor x y → expectsAid x z y → hopesThrough x z)
    (affection : ∀ x z, hopesThrough x z → lovesHelper x z) :
    lovesGood p g ∧ lovesHelper p helper := ⟨attraction p g hope, affection p helper (reliance p helper g hope help)⟩

/-- I-II.40.8. Arduousness calls forth attention while perceived possibility keeps the effort from being abandoned. -/
theorem hope_supports_attentive_effort
    {A : Type}
    (hoped difficult attainable attends persists : A → Prop)
    (a : A)
    (object : ∀ x, hoped x → difficult x ∧ attainable x)
    (challenge : ∀ x, difficult x → attends x)
    (prospect : ∀ x, attainable x → persists x)
    (h : hoped a) :
    attends a ∧ persists a := ⟨challenge a (object a h).1, prospect a (object a h).2⟩

end Aquinas.MoralHope
