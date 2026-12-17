import Scholasticism.Aquinas.CharityAndCorrection

namespace Aquinas.CharityAndHatred

/-- II-II.34.1, co.. The apparent obstacle to a disordered will explains how something attributed to God can be hated under a particular description. -/
theorem hatred_under_a_perceived_effect_differs_from_hatred_of_goodness_as_good
    {D : Type}
    (appearsHarmful hatedAsObstacle apprehendedAsPureGood : D → Prop)
    (effect : D)
    (interference : appearsHarmful effect)
    (aversion : hatedAsObstacle effect)
    (formalObject : ∀ d, apprehendedAsPureGood d → ¬ appearsHarmful d) :
    hatedAsObstacle effect ∧ ¬ apprehendedAsPureGood effect := ⟨aversion, fun h => formalObject effect h interference⟩

/-- II-II.34.2, co.. Hatred aims at rejecting the divine good itself, while pursuit of a disordered pleasure can occasion that rejection as an accompanying consequence. -/
theorem direct_rejection_and_aversion_by_consequence_are_distinct
    {A : Type}
    (directlyRejects aversionFollows : A → Prop)
    (hatred pleasure : A)
    (direct : directlyRejects hatred)
    (indirect : aversionFollows pleasure)
    (distinction : ¬ directlyRejects pleasure) :
    hatred ≠ pleasure ∧ aversionFollows pleasure := ⟨fun h => distinction (h ▸ direct), indirect⟩

/-- II-II.34.3, co.. A person’s fault and their created nature are distinct objects of response, as in the earlier account of neighbor love. -/
theorem opposing_a_neighbors_fault_can_be_consistent_with_loving_the_person
    {P F : Type}
    (capable willsBeatitude : P → Prop)
    (impedes opposes : F → P → Prop)
    (person : P)
    (fault : F)
    (nature : capable person)
    (injury : impedes fault person)
    (love : ∀ p, capable p → willsBeatitude p)
    (remedy : ∀ f p, impedes f p → willsBeatitude p → opposes f p) :
    willsBeatitude person ∧ opposes fault person := CharityAndItsObjects.a_persons_capacity_for_beatitude_and_the_fault_have_distinct_objects capable willsBeatitude impedes opposes person fault nature injury love remedy

/-- II-II.34.4, co.. Aquinas distinguishes an inward act of hatred from an external injury according to disorder in the agent and actual loss to the neighbor. -/
theorem the_disorder_of_a_will_and_the_harm_suffered_follow_different_comparisons
    {A : Type}
    (worseInWill greaterHarm : A → A → Prop)
    (hatred injury : A)
    (first : worseInWill hatred injury)
    (second : greaterHarm injury hatred)
    (asymmetry : ∀ a b, greaterHarm a b → ¬ greaterHarm b a) :
    ¬ (∀ a b, worseInWill a b → greaterHarm a b) := fun h => asymmetry injury hatred second (h hatred injury first)

/-- II-II.34.5, co.. The priority of love in the order of construction can place its contrary late in the progress of corruption. -/
theorem what_is_lost_last_need_not_initiate_the_loss_of_virtue
    {V : Type}
    (earlierInConstruction laterInCorruption : V → V → Prop)
    (naturalLove lesserAttachment : V)
    (root : earlierInConstruction naturalLove lesserAttachment)
    (reversal : ∀ x y, earlierInConstruction x y → laterInCorruption x y)
    (asymmetry : ∀ x y, laterInCorruption x y → ¬ laterInCorruption y x) :
    ¬ laterInCorruption lesserAttachment naturalLove := asymmetry naturalLove lesserAttachment (reversal naturalLove lesserAttachment root)

/-- II-II.34.6, co.. When envy makes another’s good appear an evil to oneself, sorrow can give rise to aversion toward that good. -/
theorem envy_can_turn_anothers_good_into_an_object_of_hatred
    {G : Type}
    (envied appearsEvil objectOfAversion : G → Prop)
    (good : G)
    (envy : envied good)
    (sorrow : ∀ g, envied g → appearsEvil g)
    (recoil : ∀ g, appearsEvil g → objectOfAversion g) :
    objectOfAversion good := recoil good (sorrow good envy)

end Aquinas.CharityAndHatred
