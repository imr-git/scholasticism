import Scholasticism.Lombard.HypostasisAndNatureArguments
import Scholasticism.Aquinas.AssumingPerson

namespace Aquinas.TheOneWhoTakesTheServantsForm

/-- III.3.1, objection 1. The objection moves from the perfection of the divine person to excluding assumption by a premise about addition to the person. -/
theorem the_first_objection_requires_that_what_is_taken_enlarge_the_one_who_takes_it {Nature Person : Type}
    (word : Person)
    (human : Nature)
    (takesNature enlarges : Person → Nature → Prop)
    (perfection : ∀ n, ¬ enlarges word n)
    (addition : ∀ p n, takesNature p n → enlarges p n) :
    ¬ takesNature word human := by
  exact fun takes => perfection human (addition word human takes)

/-- III.3.1, reply 1. Aquinas compares the direction in which adoption confers perfection. This counterexample concerns what union entails about the perfection of its terms. -/
theorem in_adoption_a_real_union_can_perfect_the_recipient_without_adding_to_god {Subject : Type}
    (god adopted : Subject)
    (united : Subject → Subject → Prop)
    (perfectedByUnion : Subject → Prop)
    (adoption : united adopted god)
    (gift : perfectedByUnion adopted)
    (infinity : ¬ perfectedByUnion god) :
    (∃ x y, united x y ∧ perfectedByUnion x ∧ ¬ perfectedByUnion y) ∧ ¬ (∀ x y, united x y → perfectedByUnion y) := by
  exact ⟨⟨adopted,god,adoption,gift,infinity⟩, fun both => infinity (both _ _ adoption)⟩

/-- III.3.1, objection 2 and reply 2. Uniqueness of the referent of a personal name is consistent with plurality of the natures in which that one subsists. The quantifiers have different variables. -/
theorem incommunicability_of_one_subject_allows_two_distinct_natures_to_be_predicated_of_him {Nature Person : Type}
    (word : Person)
    (human divine : Nature)
    (denoted : Person → Prop)
    (subsistsIn : Person → Nature → Prop)
    (name : denoted word)
    (personal : ∀ p, denoted p → p = word)
    (humanity : subsistsIn word human)
    (divinity : subsistsIn word divine)
    (distinct : human ≠ divine) :
    (∀ p q, denoted p → denoted q → p = q) ∧ (∃ p n m, denoted p ∧ subsistsIn p n ∧ subsistsIn p m ∧ n ≠ m) := by
  exact ⟨fun p q hp hq => (personal p hp).trans (personal q hq).symm, ⟨word,human,divine,name,humanity,divinity,distinct⟩⟩

/-- III.3.1, objection 3 and reply 3. If being simpliciter depended on possessing humanity, every state of his existence would be one in which he possessed it. Pre-existence refutes that necessity while his being man still depends on humanity. -/
theorem the_earlier_existence_of_the_son_limits_what_his_humanity_can_constitute {State : Type}
    (prior incarnate : State)
    (existsAsSon hasHumanity isMan : State → Prop)
    (eternalSon : existsAsSon prior)
    (priorToAssumption : ¬ hasHumanity prior)
    (nowHuman : hasHumanity incarnate)
    (denomination : ∀ t, isMan t ↔ hasHumanity t) :
    ¬ (∀ t, existsAsSon t → hasHumanity t) ∧ (isMan incarnate ∧ ¬ isMan prior) := by
  exact ⟨fun depends => priorToAssumption (depends prior eternalSon), (denomination incarnate).mpr nowHuman, fun man => priorToAssumption ((denomination prior).mp man)⟩

/-- III.3.1, counter-authority. Fulgentius reads the servant form of Phil 2 as the nature received into the personal unity of the only-begotten. Lombard III.5 transmits the same passage. The personal identity in the exegesis yields a personal subject and excludes a different bearer of this humanity. -/
theorem the_servants_form_is_assumed_by_the_person_paul_calls_the_son {Nature Person : Type}
    (servant : Nature)
    (son : Person)
    (divinePerson : Person → Prop)
    (borneBy : Nature → Person → Prop)
    (taken : Nature → Prop)
    (begotten : divinePerson son)
    (form : taken servant)
    (recipient : borneBy servant son)
    (personal : ∀ p, borneBy servant p → p = son) :
    (∃ p n, divinePerson p ∧ taken n ∧ borneBy n p) ∧ ¬ (∃ p, p ≠ son ∧ borneBy servant p) := by
  obtain ⟨⟨n,assumed,borne⟩,unique⟩ := Lombard.concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person servant son borneBy taken form recipient personal
  exact ⟨⟨son,n,begotten,assumed,borne⟩,unique⟩

/-- III.3.1, objection 2. Receiving a dignity communicates the dignity to its recipient. The objection extends that model to a personal terminus and treats the communication as predicating that person of distinct supposits. -/
theorem the_objection_from_dignity_transfers_communicability_to_every_terminus_of_assumption {Nature Person : Type}
    (word : Person)
    (human : Nature)
    (receivesInSelf : Person → Nature → Prop)
    (predicatedOfSeveral : Person → Prop)
    (incommunicable : ¬ predicatedOfSeveral word)
    (dignityAnalogy : ∀ p n, receivesInSelf p n → predicatedOfSeveral p) :
    ¬ receivesInSelf word human := by
  exact fun receives => incommunicable (dignityAnalogy _ _ receives)

/-- III.3.1, objection 3. If assumption involves action on its object, an effect cannot assume what causes its own existence under a prohibition on acting on its cause. The reply contests the application of this causal premise to the humanity. -/
theorem the_objection_from_constitution_needs_the_assumed_nature_to_be_a_cause_of_the_agents_own_being {Nature Person : Type}
    (person : Person)
    (human : Nature)
    (takesNature actsOn : Person → Nature → Prop)
    (causeOfBeing : Nature → Person → Prop)
    (act : ∀ p n, takesNature p n → actsOn p n)
    (effectRule : ∀ p n, causeOfBeing n p → ¬ actsOn p n) :
    causeOfBeing human person → ¬ takesNature person human := by
  intro cause assumesHumanity
  exact effectRule person human cause (act person human assumesHumanity)

end Aquinas.TheOneWhoTakesTheServantsForm
