import Scholasticism.Aquinas.CuriosityAndKnowledge

namespace Aquinas.PlayAndOutwardConduct

/-- II-II.168.1, co.. Aquinas distinguishes the appearance suited to the agent from its fittingness to other people, business and place. -/
theorem a_gesture_can_fit_a_person_yet_fail_to_fit_an_occasion
    {A : Type}
    (fitsPerson fitsOccasion fittingInAllRespects : A → Prop)
    (gesture : A)
    (bearing : fitsPerson gesture)
    (context : ¬ fitsOccasion gesture)
    (fullFitness : ∀ a, fittingInAllRespects a → fitsOccasion a) :
    ∃ a, fitsPerson a ∧ ¬ fittingInAllRespects a := ⟨gesture, bearing, fun h => context (fullFitness gesture h)⟩

/-- II-II.168.2, co.. The need for rest in the soul’s work allows suitable recreation to be ordered to a serious end. -/
theorem fitting_play_can_restore_finite_powers_for_further_work
    {A : Type}
    (refreshesAttention restoresCapacity servesGoodWork : A → Prop)
    (recreation : A)
    (rest : refreshesAttention recreation)
    (renewal : ∀ a, refreshesAttention a → restoresCapacity a)
    (endOfPlay : ∀ a, restoresCapacity a → servesGoodWork a) :
    servesGoodWork recreation := endOfPlay recreation (renewal recreation rest)

/-- II-II.168.3, co.. Aquinas distinguishes excess because of the action chosen from excess in time or intensity of attachment to play. -/
theorem a_playful_purpose_does_not_remove_a_wrong_in_the_kind_of_act
    {A : Type}
    (playful wrongfulMatter fittingPlay : A → Prop)
    (amusement : A)
    (funPurpose : playful amusement)
    (wrong : wrongfulMatter amusement)
    (objectRule : ∀ a, fittingPlay a → ¬ wrongfulMatter a) :
    ∃ a, playful a ∧ ¬ fittingPlay a := ⟨amusement, funPurpose, fun h => objectRule amusement h wrong⟩

/-- II-II.168.4, co.. The person who rejects even measured recreation can obstruct the reasonable delight of companions. -/
theorem a_defect_of_play_can_burden_other_people_in_common_life
    {A : Type}
    (refusesFittingPlay burdensCompanions sociable : A → Prop)
    (refusal : A)
    (rigidity : refusesFittingPlay refusal)
    (effect : ∀ a, refusesFittingPlay a → burdensCompanions a)
    (company : ∀ a, sociable a → ¬ burdensCompanions a) :
    ¬ sociable refusal := fun h => company refusal h (effect refusal rigidity)

end Aquinas.PlayAndOutwardConduct
