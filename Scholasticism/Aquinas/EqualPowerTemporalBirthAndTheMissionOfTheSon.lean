import Scholasticism.Lombard.AssumptionAndCompleteHumanityArguments
import Scholasticism.Aquinas.AssumingPerson
import Scholasticism.Aquinas.AdoptionAndTheNaturalSon

namespace Aquinas.EqualPowerTemporalBirthAndTheMissionOfTheSon

/-- III.3.5 s.c. and co., also Lombard III.1 c.2. The shared power can terminate its action in anyone satisfying the common account of person. Actual incarnation in the Son and an admissible order in which the Father assumes are thus compatible. Distinguish the ability to bring about a union from its actual personal terminus. -/
theorem the_actual_birth_in_the_son_leaves_an_unrealized_personal_possibility
    {Order Nature : Type} (humanity : Nature) (possibleOrder : Order → Prop)
    (effects : Order → Aquinas.AssumingPerson.Person → Aquinas.AssumingPerson.Person → Nature → Prop)
    (personal incarnate : Aquinas.AssumingPerson.Person → Prop)
    (commonCharacter : ∀ p, personal p)
    (indifference : ∀ p, personal p → ∃ w, possibleOrder w ∧ ∀ a, effects w a p humanity)
    (actual : incarnate .son) (onlySon : ∀ p, incarnate p → p = .son) :
    (∀ p, ∃ w, possibleOrder w ∧ Aquinas.AssumingPerson.takesToSelf (effects w) p humanity) ∧
    (∃ p, (∃ w, possibleOrder w ∧ Aquinas.AssumingPerson.takesToSelf (effects w) p humanity) ∧ ¬ incarnate p) := by
  let possible := fun p => ∃ w, possibleOrder w ∧ Aquinas.AssumingPerson.takesToSelf (effects w) p humanity
  have allCan := Aquinas.AssumingPerson.each_person_can_be_the_terminus humanity effects possibleOrder personal commonCharacter indifference
  have history := Lombard.one_filial_subject_by_both_births_is_compatible_with_another_possible_incarnation
    .son .son .father incarnate possible rfl actual onlySon (by decide) (allCan .father)
  exact ⟨allCan,history.2⟩

/-- III.3.5 arg. 1 and ad 1. Even if the Father were born of a human mother, temporal sonship would follow birth in the assumed humanity. It does not constitute the divine person. Confusion would require the additional universal that every temporal sonship is eternal. -/
theorem a_temporal_name_of_sonship_in_the_supposition_does_not_constitute_eternal_filiation {Person : Type}
    (father : Person)
    (bornInTime childOfWoman eternalSon : Person → Prop)
    (supposition : bornInTime father)
    (humanBirth : ∀ p, bornInTime p → childOfWoman p)
    (property : ¬ eternalSon father) :
    (childOfWoman father ∧ ¬ eternalSon father) ∧ ¬ (∀ p, childOfWoman p → eternalSon p) := by
  have child := humanBirth _ supposition
  exact ⟨⟨child,property⟩,fun equiv => property (equiv _ child)⟩

/-- III.3.5 arg. 2 and ad 2. Romans 8 attributes conformity to the Son. Galatians 4 gives the sending of the Spirit and the invocation of the Father. The natural Son is the exemplar of adoption without being its only efficient agent. -/
theorem source_exemplar_and_gift_distinguish_the_personal_relations_in_the_same_adoption {Effect Person : Type}
    (father son spirit : Person)
    (gift : Effect)
    (works source exemplar imprint : Person → Effect → Prop)
    (common : ∀ p, (p = father ∨ p = son ∨ p = spirit) → works p gift)
    (origin : source father gift)
    (imageOfSon : exemplar son gift)
    (spiritGift : imprint spirit gift)
    (difference : father ≠ son) :
    (source father gift ∧ exemplar son gift ∧ imprint spirit gift) ∧ (works father gift ∧ works son gift ∧ works spirit gift) ∧ ¬ (∀ p, works p gift → p = son) := by
  have roles := Aquinas.AdoptionAndTheNaturalSon.appropriating_source_exemplar_and_impression_preserves_the_common_effect father son spirit gift works source exemplar imprint common origin imageOfSon spiritGift difference
  have f := common father (Or.inl rfl)
  exact ⟨roles.1,⟨f,roles.2.1,roles.2.2.1⟩,fun only => difference (only _ f)⟩

/-- III.3.5 arg. 3 and ad 3, with Lombard III.1 and I.15. To be sent presupposes being from another. The Father in the counterfactual could be manifested by a temporal birth and still lack that eternal relation. The actual Son satisfies the mission premise. -/
theorem a_visible_temporal_birth_is_insufficient_for_mission_without_an_eternal_origin {Person : Type}
    (father son : Person)
    (temporalBirth manifested fromAnother sent : Person → Prop)
    (suppose : temporalBirth father)
    (reveals : ∀ p, temporalBirth p → manifested p)
    (unbegotten : ¬ fromAnother father)
    (relation : ∀ p, sent p → fromAnother p)
    (sonSent : sent son) :
    (temporalBirth father ∧ ¬ sent father) ∧ son ≠ father ∧ ¬ (∀ p, temporalBirth p → sent p) := by
  have exampleOfMission := Lombard.visible_manifestation_of_the_father_does_not_make_him_the_one_sent father son manifested fromAnother sent (reveals _ suppose) unbegotten relation sonSent
  have excluded : ¬ sent father := fun s => unbegotten (relation _ s)
  exact ⟨⟨suppose,excluded⟩,exampleOfMission.2,fun rule => excluded (rule _ suppose)⟩

end Aquinas.EqualPowerTemporalBirthAndTheMissionOfTheSon
