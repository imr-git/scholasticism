import Scholasticism.Aquinas.PartsOfFortitude

namespace Aquinas.MagnanimityAndHonor

/-- II-II.129.1, co.. Aquinas distinguishes the act at which the great-souled person aims from honor as the matter with which magnanimity deals. -/
theorem a_great_act_worthy_of_honor_and_honor_itself_play_different_roles
    {A H : Type}
    (worthyOf receives : A → H → Prop)
    (deed : A)
    (honor : H)
    (desert : worthyOf deed honor)
    (unrecognized : ¬ receives deed honor) :
    ¬ (∀ a h, worthyOf a h → receives a h) := fun k => unrecognized (k deed honor desert)

/-- II-II.129.2, co.. Both small and great honors admit moderation, though great honor is the particular matter of magnanimity. -/
theorem moderation_about_an_ordinary_honor_falls_outside_the_specific_matter_of_magnanimity
    {H : Type}
    (measured great belongsToMagnanimity : H → Prop)
    (modestHonor : H)
    (proportion : measured modestHonor)
    (ordinary : ¬ great modestHonor)
    (properMatter : ∀ h, belongsToMagnanimity h → great h) :
    ∃ h, measured h ∧ ¬ belongsToMagnanimity h := ⟨modestHonor, proportion, fun k => ordinary (properMatter modestHonor k)⟩

/-- II-II.129.3, co.. Magnanimity is called a virtue through its preservation of reason’s measure in a leading external good. -/
theorem reasoned_measure_in_great_honors_supplies_the_good_of_magnanimity
    {A : Type}
    (proportionateToGreatHonor preservesReasonedGood goodAct : A → Prop)
    (response : A)
    (honor : proportionateToGreatHonor response)
    (reason : ∀ a, proportionateToGreatHonor a → preservesReasonedGood a)
    (good : ∀ a, preservesReasonedGood a → goodAct a) :
    goodAct response := good response (reason response honor)

/-- II-II.129.4, co.. Honor is a special good but can be a reward of many different virtues, accounting for the wider reach of magnanimity. -/
theorem a_special_virtue_about_honor_can_relate_to_all_virtues_indirectly
    {V H : Type}
    (honoredBy : V → H → Prop)
    (matterOfMagnanimity : H → Prop)
    (indirectlyConcerns : V → Prop)
    (reward : ∀ v, ∃ h, honoredBy v h)
    (sharedMatter : ∀ v h, honoredBy v h → matterOfMagnanimity h)
    (connection : ∀ v h, honoredBy v h → matterOfMagnanimity h → indirectlyConcerns v) :
    ∀ v, indirectlyConcerns v := fun v => (reward v).elim (fun h k => connection v h k (sharedMatter v h k))

/-- II-II.129.5, co.. Magnanimity shares firmness about an arduous object while treating a difficulty below that of mortal danger. -/
theorem firmness_in_a_lesser_difficulty_explains_the_alliance_with_fortitude
    {V : Type}
    (steadyAboutArduous treatsMortalDanger alliedToFortitude : V → Prop)
    (magnanimity : V)
    (steadfast : steadyAboutArduous magnanimity)
    (lesser : ¬ treatsMortalDanger magnanimity)
    (analogy : ∀ v, steadyAboutArduous v → (¬ treatsMortalDanger v) → alliedToFortitude v) :
    alliedToFortitude magnanimity := analogy magnanimity steadfast lesser

/-- II-II.129.6, co.. Aquinas’s account of confidence includes trusting a promise of help as a basis for firm hope about an arduous good. -/
theorem credible_promised_assistance_can_strengthen_hope
    {P : Type}
    (trustsPromisedHelp firmlyHopes confident : P → Prop)
    (person : P)
    (trust : trustsPromisedHelp person)
    (expectation : ∀ p, trustsPromisedHelp p → firmlyHopes p)
    (confidence : ∀ p, firmlyHopes p → confident p) :
    confident person := confidence person (expectation person trust)

/-- II-II.129.7, co.. Security has an indirect relation to magnanimity through the hindrance fear can bring to hoping for difficult goods. -/
theorem removing_fear_can_assist_magnanimity_by_removing_an_impediment_to_hope
    {P : Type}
    (secure freeOfParalyzingFear facesHopeObstacle : P → Prop)
    (person : P)
    (security : secure person)
    (quiet : ∀ p, secure p → freeOfParalyzingFear p)
    (condition : ∀ p, facesHopeObstacle p → ¬ freeOfParalyzingFear p) :
    ¬ facesHopeObstacle person := fun h => condition person h (quiet person security)

/-- II-II.129.8, co.. Wealth, influence and friends can provide the means to carry out an important work. -/
theorem external_goods_can_aid_execution_without_constituting_the_virtue
    {P A : Type}
    (hasMeans canExecute : P → A → Prop)
    (goodWork : A → Prop)
    (person : P)
    (work : A)
    (resources : hasMeans person work)
    (suitable : goodWork work)
    (aid : ∀ p a, hasMeans p a → goodWork a → canExecute p a) :
    canExecute person work := aid person work resources suitable

end Aquinas.MagnanimityAndHonor
