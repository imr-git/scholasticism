import Scholasticism.Aquinas.FaithBlasphemy

namespace Aquinas.FaithImpenitence

/-- II-II.14.1, co.. The third reading in the article concerns a deliberate choice that removes an impediment to choosing evil. -/
theorem contempt_can_remove_a_restraint_given_by_the_spirit
    {G A : Type}
    (restrains rejects : G → A → Prop)
    (choiceUnrestrainedBy : A → G → Prop)
    (gift : G)
    (act : A)
    (spiritualRestraint : restrains gift act)
    (contempt : rejects gift act)
    (removal : ∀ g a, restrains g a → rejects g a → choiceUnrestrainedBy a g) :
    ∃ g, restrains g act ∧ choiceUnrestrainedBy act g := ⟨gift, spiritualRestraint, removal gift act spiritualRestraint contempt⟩

/-- II-II.14.2, co.. Hope in merciful forgiveness and fear of just judgment give different restraints, allowing their removal to distinguish despair from presumption. -/
theorem despair_and_presumption_remove_distinct_restraints
    {F R : Type}
    (removed : F → R)
    (despair presumption : F)
    (hope fear : R)
    (lossOfHope : removed despair = hope)
    (lossOfFear : removed presumption = fear)
    (kinds : hope ≠ fear) :
    despair ≠ presumption := fun h => kinds (lossOfHope.symm.trans ((congrArg removed h).trans lossOfFear))

/-- II-II.14.3, co.. Excluding what ordinary remission presupposes rules out that route while remaining consistent with the divine healing Aquinas affirms. -/
theorem removing_an_ordinary_remedy_leaves_extraordinary_healing_open
    {A : Type}
    (ordinaryReturn remedyAvailable healedByGod : A → Prop)
    (person : A)
    (ordinaryMeans : ∀ x, ordinaryReturn x → remedyAvailable x)
    (refusal : ¬ remedyAvailable person)
    (mercy : healedByGod person) :
    ¬ ordinaryReturn person ∧ healedByGod person := ⟨fun h => refusal (ordinaryMeans person h), mercy⟩

/-- II-II.14.4, co.. The requirement of antecedent acts rules out one explanation of a first fault, while deliberate contempt has a different explanation. -/
theorem a_first_act_cannot_issue_from_a_habit_formed_by_prior_acts
    {A : Type}
    (fromAcquiredVice hadPriorActs contempt : A → Prop)
    (firstFault : A)
    (firstAct : ¬ hadPriorActs firstFault)
    (acquisition : ∀ x, fromAcquiredVice x → hadPriorActs x)
    (choice : contempt firstFault) :
    contempt firstFault ∧ ¬ fromAcquiredVice firstFault := ⟨choice, fun h => firstAct (acquisition firstFault h)⟩

end Aquinas.FaithImpenitence
