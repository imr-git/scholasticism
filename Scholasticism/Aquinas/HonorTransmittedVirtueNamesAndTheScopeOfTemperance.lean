import Scholasticism.Aquinas.DivisionsOfPrudenceJusticeAndWorship

namespace Aquinas.HonorTransmittedVirtueNamesAndTheScopeOfTemperance

inductive CiceronianHeading where
  | magnificence | confidence | patience | perseverance
  deriving DecidableEq

inductive ThomisticHeading where
  | magnanimity | magnificence | patience | perseverance
  deriving DecidableEq

def correspondingHeading : CiceronianHeading → ThomisticHeading
  | .magnificence => .magnificence
  | .confidence => .magnanimity
  | .patience => .patience
  | .perseverance => .perseverance

/-- II-II.103, prologue. Dulia gives honor to persons of standing and obedience concerns their commands. A person can receive a sign of honor without having issued a command on that occasion. The feature that identifies the act of honor therefore does not establish an act of obedience to a particular command. -/
theorem recognizing_a_superiors_dignity_and_following_a_particular_command_have_different_conditions
    {A : Type}
    (expressesHonor commandPresent obeysCommand : A → Prop)
    (greeting : A)
    (respect : expressesHonor greeting)
    (noDirection : ¬ commandPresent greeting)
    (obedience : ∀ a, obeysCommand a → commandPresent a) :
    expressesHonor greeting ∧ ¬ (∀ a, expressesHonor a → obeysCommand a) := ⟨respect,fun all => noDirection (obedience _ (all _ respect))⟩

/-- II-II.112, prologue. Aquinas invokes Ethics IV for treating boasting and irony as kinds of falsehood. A claim assigning more than the actual amount and a claim assigning less can each be false. Measuring the reported feature by a natural number demonstrates their shared failure of equality and their different directions. -/
theorem boasting_and_dissembling_by_understatement_can_depart_from_the_truth_in_opposite_directions
    (actual inflated understated : Nat)
    (above : actual < inflated)
    (below : understated < actual) :
    (inflated ≠ actual ∧ understated ≠ actual) ∧ understated < inflated := ⟨⟨Nat.ne_of_gt above,Nat.ne_of_lt below⟩,Nat.lt_trans below above⟩

/-- II-II.123, prologue. The prologue distinguishes fortitude, its principal act of martyrdom, and opposed vices. The proof asks what follows from the relation of principal act to virtue. A courageous endurance outside martyrdom is consistent with every act of martyrdom exemplifying fortitude. -/
theorem naming_a_principal_act_of_fortitude_does_not_turn_every_instance_of_the_virtue_into_martyrdom
    {A : Type}
    (martyrdom fortitude : A → Prop)
    (witness other : A)
    (principal : ∀ a, martyrdom a → fortitude a)
    (testimony : martyrdom witness)
    (endurance : fortitude other ∧ ¬ martyrdom other) :
    fortitude witness ∧ ¬ (∀ a, fortitude a → martyrdom a) := ⟨principal _ testimony,fun all => endurance.2 (all _ endurance.1)⟩

/-- II-II.129, prologue. Cicero gives magnificence, confidence, patience and perseverance. Aquinas explicitly puts the Aristotelian magnanimity in the place of confidence and treats it first. The correspondence is bijective at the level of headings. The result does not assert that the two moral concepts are synonyms.. -/
theorem aquinas_replaces_confidence_with_magnanimity_while_preserving_a_one_to_one_correspondence_of_four_headings
:
    correspondingHeading .confidence = .magnanimity ∧
    (∀ x y, correspondingHeading x = correspondingHeading y → x = y) ∧
    (∀ y, ∃ x, correspondingHeading x = y) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [correspondingHeading]
  · intro y
    cases y with
    | magnanimity => exact ⟨.confidence,rfl⟩
    | magnificence => exact ⟨.magnificence,rfl⟩
    | patience => exact ⟨.patience,rfl⟩
    | perseverance => exact ⟨.perseverance,rfl⟩

/-- II-II.130, prologue. The prologue puts presumption, ambition and vainglory on the side of excess and pusillanimity on the side of defect. Two different faults on the side of excess suffice to show that specifying the direction does not yet identify the fault. -/
theorem excess_in_the_pursuit_of_greatness_has_several_named_faults_and_defect_has_another
    {V : Type}
    (excess defect : V → Prop)
    (presumption ambition fainthearted : V)
    (first : excess presumption)
    (second : excess ambition)
    (distinct : presumption ≠ ambition)
    (failure : defect fainthearted)
    (directions : ∀ v, defect v → ¬ excess v) :
    (∃ a d, excess a ∧ excess d ∧ a ≠ d) ∧ (∃ v, defect v ∧ ¬ excess v) := ⟨⟨_,_,first,second,distinct⟩,⟨_,failure,directions _ failure⟩⟩

/-- II-II.146, prologue. Aquinas assigns abstinence both food and drink and singles out drink for sobriety. Drink therefore lies within both material descriptions. Food which is not drink separates their extensions, while the formal character of each virtue remains a question for the articles. -/
theorem the_domain_of_sobriety_can_overlap_the_domain_of_abstinence_without_covering_it
    {G : Type}
    (food drink underAbstinence underSobriety : G → Prop)
    (bread cup : G)
    (first : food bread ∧ ¬ drink bread)
    (second : drink cup)
    (broad : ∀ g, underAbstinence g ↔ food g ∨ drink g)
    (special : ∀ g, underSobriety g ↔ drink g) :
    (underAbstinence cup ∧ underSobriety cup) ∧ (underAbstinence bread ∧ ¬ underSobriety bread) := ⟨⟨(broad _).2 (Or.inr second),(special _).2 second⟩,⟨(broad _).2 (Or.inl first.1),fun h => first.2 ((special _).1 h)⟩⟩

end Aquinas.HonorTransmittedVirtueNamesAndTheScopeOfTemperance
