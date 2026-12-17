import Scholasticism.Aquinas.ObservanceAndCausalGrounds

namespace Aquinas.TestingGod

/-- II-II.97.1, co.. Aquinas distinguishes turning to God when ordinary resources fail from making an experiment of deliverance without necessity or benefit. -/
theorem reliance_in_genuine_need_differs_from_an_unnecessary_test
    {A : Type}
    (ordinaryMeansUnavailable hasGroundForReliance gratuitousTrial : A → Prop)
    (need : A)
    (helpless : ordinaryMeansUnavailable need)
    (ground : ∀ a, ordinaryMeansUnavailable a → hasGroundForReliance a)
    (gratuitous : ∀ a, gratuitousTrial a → ¬ hasGroundForReliance a) :
    ¬ gratuitousTrial need := fun h => gratuitous need h (ground need helpless)

/-- II-II.97.2, co.. The apostles’ petition in Acts 4 is directed to the manifestation of divine power to others, allowing a request for a sign without a private test of faith. -/
theorem a_sign_asked_for_others_need_not_express_personal_doubt
    {A : Type}
    (asksForManifestation seeksToResolveOwnDoubt personalTrial : A → Prop)
    (petition : A)
    (witness : asksForManifestation petition)
    (confidence : ¬ seeksToResolveOwnDoubt petition)
    (test : ∀ a, personalTrial a → seeksToResolveOwnDoubt a) :
    ∃ a, asksForManifestation a ∧ ¬ personalTrial a := ⟨petition, witness, fun h => confidence (test petition h)⟩

/-- II-II.97.3, co.. Aquinas classifies the test under irreligion by its direct opposition to the reverence religion elicits. -/
theorem putting_divine_excellence_on_trial_conflicts_with_reverence
    {A : Type}
    (putsDivineExcellenceOnTrial irreverent opposesReligion : A → Prop)
    (demand : A)
    (experiment : putsDivineExcellenceOnTrial demand)
    (posture : ∀ a, putsDivineExcellenceOnTrial a → irreverent a)
    (virtue : ∀ a, irreverent a → opposesReligion a) :
    opposesReligion demand := virtue demand (posture demand experiment)

/-- II-II.97.4, co.. Aquinas’s comparison turns on degrees of opposition to divine excellence expressed by the acts. -/
theorem professing_contrary_error_and_professing_doubt_differ_in_gravity
    {A : Type}
    (manifestsSettledError manifestsDoubt : A → Prop)
    (furtherFromReverence graver : A → A → Prop)
    (superstition trial : A)
    (errorAct : manifestsSettledError superstition)
    (doubtAct : manifestsDoubt trial)
    (measure : ∀ a c, manifestsSettledError a → manifestsDoubt c → furtherFromReverence a c)
    (weight : ∀ a c, furtherFromReverence a c → graver a c) :
    graver superstition trial := weight superstition trial (measure superstition trial errorAct doubtAct)

end Aquinas.TestingGod
