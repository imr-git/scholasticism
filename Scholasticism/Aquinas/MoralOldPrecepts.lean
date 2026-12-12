import Scholasticism.Aquinas.MoralOldLaw

namespace Aquinas.MoralOldPrecepts

/-- I-II.99.1. Distinct means can remain distinct precepts even where their legislator orders them to the same end. -/
theorem many_prescriptions_can_be_unified_by_one_end
    {P G : Type}
    (goalOf : P → G)
    (first second : P)
    (different : first ≠ second)
    (common : goalOf first = goalOf second) :
    ¬ (∀ x y, goalOf x = goalOf y → x = y) := fun h => different (h first second common)

/-- I-II.99.2. The intended friendship with God calls for likeness in goodness and therefore for the formation of virtue. -/
theorem friendship_with_a_good_god_requires_moral_direction
    {P : Type}
    (friendship likeness virtuous : P → Prop)
    (a : P)
    (endSought : friendship a)
    (love : ∀ x, friendship x → likeness x)
    (goodness : ∀ x, likeness x → virtuous x) :
    virtuous a := goodness a (love a endSought)

/-- I-II.99.3. The natural obligation of reverence can be made particular in a determinate observance of divine worship. -/
theorem ceremonial_precept_determines_worship
    {P : Type}
    (specifiesWorship outwardObservance ceremonial : P → Prop)
    (p : P)
    (determination : specifiesWorship p)
    (rite : ∀ x, specifiesWorship x → outwardObservance x)
    (classification : ∀ x, specifiesWorship x → outwardObservance x → ceremonial x) :
    ceremonial p := classification p determination (rite p determination)

/-- I-II.99.4. Natural dictates, determinations of worship and determinations of civil justice yield the threefold classification. -/
theorem the_three_kinds_of_precept_follow_the_form_of_direction
    {P : Type}
    (naturalRule worshipDetermination justiceDetermination moral ceremonial judicial : P → Prop)
    (p : P)
    (division : naturalRule p ∨ worshipDetermination p ∨ justiceDetermination p)
    (common : ∀ x, naturalRule x → moral x)
    (religious : ∀ x, worshipDetermination x → ceremonial x)
    (civil : ∀ x, justiceDetermination x → judicial x) :
    moral p ∨ ceremonial p ∨ judicial p := by
  rcases division with n | w | j
  · exact Or.inl (common p n)
  · exact Or.inr (Or.inl (religious p w))
  · exact Or.inr (Or.inr (civil p j))

/-- I-II.99.5. Material that commends or explains an observance need not itself impose an additional duty. -/
theorem a_motive_for_observance_is_not_a_fourth_kind_of_precept
    {P : Type}
    (supportsObservance imposesDuty precept : P → Prop)
    (testimony : P)
    (instruction : supportsObservance testimony)
    (explanatory : ¬ imposesDuty testimony)
    (obligation : ∀ x, precept x → imposesDuty x) :
    supportsObservance testimony ∧ ¬ precept testimony := ⟨instruction, fun h => explanatory (obligation testimony h)⟩

/-- I-II.99.6. The promise of a temporal good already desired can move an imperfect learner and orient that movement toward God. -/
theorem temporal_rewards_can_direct_learners_to_a_further_end
    {P : Type}
    (desiresReward motivated directedToGod rewardUsedAsMeans : P → Prop)
    (learner : P)
    (desire : desiresReward learner)
    (pedagogy : rewardUsedAsMeans learner)
    (attraction : ∀ x, desiresReward x → motivated x)
    (direction : ∀ x, motivated x → rewardUsedAsMeans x → directedToGod x) :
    directedToGod learner := direction learner (attraction learner desire) pedagogy

end Aquinas.MoralOldPrecepts
