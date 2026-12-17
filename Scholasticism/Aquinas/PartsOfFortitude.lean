import Scholasticism.Aquinas.DaringAndMeasure

namespace Aquinas.PartsOfFortitude

inductive Mode where
  | undertake | endure

inductive Stage where
  | initial | sustained

inductive Part where
  | confidence | magnificence | patience | perseverance
  deriving DecidableEq

def component : Mode → Stage → Part
  | .undertake, .initial => .confidence
  | .undertake, .sustained => .magnificence
  | .endure, .initial => .patience
  | .endure, .sustained => .perseverance

/-- II-II.128.1, co. Two acts and two moments of difficulty jointly account for confidence, magnificence, patience and perseverance. -/
theorem each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude :
    (∀ p : Part, ∃ m s, component m s = p) ∧
      (∀ m s n t, component m s = component n t → m = n ∧ s = t) := by
  constructor
  · intro p
    cases p with
    | confidence => exact ⟨.undertake, .initial, rfl⟩
    | magnificence => exact ⟨.undertake, .sustained, rfl⟩
    | patience => exact ⟨.endure, .initial, rfl⟩
    | perseverance => exact ⟨.endure, .sustained, rfl⟩
  · intro m s n t
    cases m <;> cases s <;> cases n <;> cases t <;> simp [component]

/-- II-II.128.1, arg. 1. Under the objection’s inference from shared monetary matter and exclusive affiliation, magnificence would be excluded from fortitude. -/
theorem the_money_objection_uses_a_principle_of_unique_affiliation
    {V : Type}
    (concernsMoney alliedToJustice alliedToFortitude : V → Prop)
    (magnificence : V)
    (wealth : concernsMoney magnificence)
    (affinity : ∀ v, concernsMoney v → alliedToJustice v)
    (exclusive : ∀ v, alliedToJustice v → ¬ alliedToFortitude v) :
    ¬ alliedToFortitude magnificence := exclusive magnificence (affinity magnificence wealth)

/-- II-II.128.1, arg. 2. The objector identifies confidence with hope taken as a distinct virtue and treats distinctness as excluding the proposed part relation. -/
theorem identifying_confidence_with_distinct_hope_would_exclude_it_on_the_objectors_premises
    {V : Type}
    (countsAsPart : V → Prop)
    (confidence hope : V)
    (identification : confidence = hope)
    (independent : ¬ countsAsPart hope) :
    ¬ countsAsPart confidence := fun h => independent (identification ▸ h)

/-- II-II.128.1, arg. 3. If every part expressly concerns danger, the objector can reject two parts lacking that specification. -/
theorem the_danger_objection_imposes_an_explicit_danger_condition_on_every_part
    {V : Type}
    (explicitDanger listedPart : V → Prop)
    (confidence magnificence : V)
    (criterion : ∀ v, listedPart v → explicitDanger v)
    (absence : ¬ explicitDanger confidence ∧ ¬ explicitDanger magnificence) :
    ¬ listedPart confidence ∧ ¬ listedPart magnificence := ⟨fun h => absence.1 (criterion confidence h), fun h => absence.2 (criterion magnificence h)⟩

/-- II-II.128.1, arg. 4. The fourth objection takes endurance of difficulty as sufficient for identifying both virtues. -/
theorem identifying_habits_by_endurance_would_identify_patience_and_fortitude
    {V : Type}
    (enduresDifficulty : V → Prop)
    (patience fortitude : V)
    (common : enduresDifficulty patience ∧ enduresDifficulty fortitude)
    (identifies : ∀ v w, enduresDifficulty v → enduresDifficulty w → v = w) :
    patience = fortitude := identifies patience fortitude common.1 common.2

/-- II-II.128.1, arg. 5. The fifth objection combines Matthew 24 on perseverance with a prohibition on counting a universal condition as a part. -/
theorem a_general_condition_would_be_excluded_by_a_strict_part_criterion
    {V : Type}
    (requiredForEveryVirtue partOfCourage : V → Prop)
    (perseverance : V)
    (scripturalExtent : requiredForEveryVirtue perseverance)
    (proposedCriterion : ∀ v, requiredForEveryVirtue v → ¬ partOfCourage v) :
    ¬ partOfCourage perseverance := proposedCriterion perseverance scripturalExtent

/-- II-II.128.1, arg. 6. A term appearing explicitly in Macrobius but absent by name from Cicero shows that the literal lists differ. -/
theorem a_literal_comparison_of_lists_leaves_unmatched_names
    {N : Type}
    (namedByMacrobius namedByCicero : N → Prop)
    (security : N)
    (first : namedByMacrobius security)
    (second : ¬ namedByCicero security) :
    ¬ (∀ n, namedByMacrobius n ↔ namedByCicero n) := fun h => second ((h security).1 first)

/-- II-II.128.1, arg. 7. The objection finds a mode listed by Aristotle that the preceding lists do not explicitly enumerate. -/
theorem aristotles_modes_supply_a_second_challenge_to_an_inventory_by_name
    {N : Type}
    (aristotelianMode includedInLists : N → Prop)
    (fearOfDisgrace : N)
    (modeListed : aristotelianMode fearOfDisgrace)
    (absent : ¬ includedInLists fearOfDisgrace) :
    ∃ n, aristotelianMode n ∧ ¬ includedInLists n := ⟨fearOfDisgrace, modeListed, absent⟩

/-- II-II.128.1, ad 1. One virtue can handle monetary matter and also share the difficulty of great undertakings with fortitude. -/
theorem magnificence_adds_the_difficulty_of_scale_to_the_matter_of_liberality
    {V : Type}
    (concernsMoney worksOnGreatScale alliedToFortitude : V → Prop)
    (magnificence : V)
    (wealth : concernsMoney magnificence)
    (scale : worksOnGreatScale magnificence)
    (affinity : ∀ v, worksOnGreatScale v → alliedToFortitude v) :
    ∃ v, concernsMoney v ∧ alliedToFortitude v := ⟨magnificence, wealth, affinity magnificence scale⟩

/-- II-II.128.1, ad 2. Theological hope rests on God, while the confidence of fortitude concerns the agent’s own capacity under God. -/
theorem theological_hope_and_confidence_differ_in_immediate_ground
    {V G : Type}
    (immediateGround : V → G)
    (hope confidence : V)
    (divineHelp ownCapacity : G)
    (hopeGround : immediateGround hope = divineHelp)
    (confidenceGround : immediateGround confidence = ownCapacity)
    (distinction : divineHelp ≠ ownCapacity) :
    hope ≠ confidence := fun h => distinction (hopeGround.symm.trans ((congrArg immediateGround h).trans confidenceGround))

/-- II-II.128.1, ad 3. The risk of serious harm from failure supplies an affinity with fortitude even outside its most special matter. -/
theorem a_great_undertaking_can_have_danger_from_what_failure_would_cost
    {A : Type}
    (highCostOfFailure carriesRisk alliedByDifficulty : A → Prop)
    (work : A)
    (cost : highCostOfFailure work)
    (danger : ∀ a, highCostOfFailure a → carriesRisk a)
    (affinity : ∀ a, carriesRisk a → alliedByDifficulty a) :
    alliedByDifficulty work := affinity work (danger work cost)

/-- II-II.128.1, ad 4. Patience is integral to fortitude in its strict matter and extends as an allied virtue to other hardships. -/
theorem patience_can_extend_to_hardships_outside_mortal_danger
    {A : Type}
    (requiresPatience mortalDanger : A → Prop)
    (hardship : A)
    (difficulty : requiresPatience hardship)
    (lesser : ¬ mortalDanger hardship) :
    ¬ (∀ a, requiresPatience a → mortalDanger a) := fun h => lesser (h hardship difficulty)

/-- II-II.128.1, ad 5. The reply distinguishes an ordinary condition of well-doing from the particular office of resisting weariness over time. -/
theorem perseverance_can_name_continuity_generally_and_a_response_to_protracted_difficulty
    {A : Type}
    (continuesGood overcomesProtractedDifficulty : A → Prop)
    (simpleAct longTrial : A)
    (ordinary : continuesGood simpleAct ∧ ¬ overcomesProtractedDifficulty simpleAct)
    (difficult : continuesGood longTrial ∧ overcomesProtractedDifficulty longTrial) :
    (∃ a, continuesGood a ∧ ¬ overcomesProtractedDifficulty a) ∧ (∃ a, continuesGood a ∧ overcomesProtractedDifficulty a) := ⟨⟨simpleAct, ordinary⟩, ⟨longTrial, difficult⟩⟩

/-- II-II.128.1, ad 6. Aquinas can include distinct names from a longer list under the greater scope of a single Ciceronian part. -/
theorem finer_distinctions_may_map_to_the_same_principal_component
    {N C : Type}
    (classifiedAs : N → C)
    (assurance magnanimity : N)
    (confidence : C)
    (first : classifiedAs assurance = confidence)
    (second : classifiedAs magnanimity = confidence)
    (distinct : assurance ≠ magnanimity) :
    ¬ (∀ n m, classifiedAs n = classifiedAs m → n = m) := fun h => distinct (h assurance magnanimity (first.trans second.symm))

/-- II-II.128.1, ad 7. The Aristotelian modes resemble courageous conduct while differing from virtue in their motive. -/
theorem behavior_like_courage_can_arise_from_a_different_motive
    {A : Type}
    (looksCourageous rightMotive trueCourage : A → Prop)
    (imitation : A)
    (outward : looksCourageous imitation)
    (motive : ¬ rightMotive imitation)
    (virtue : ∀ a, trueCourage a → rightMotive a) :
    ∃ a, looksCourageous a ∧ ¬ trueCourage a := ⟨imitation, outward, fun h => motive (virtue imitation h)⟩

end Aquinas.PartsOfFortitude
