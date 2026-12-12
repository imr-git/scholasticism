import Scholasticism.Lombard.AssumptionAndCompleteHumanityArguments
import Scholasticism.Aquinas.AssumingPerson
import Scholasticism.Aquinas.PersonalPredication

namespace Aquinas.SeveralPersonsOneHumanityAndTheScopeOfPersonalNames

/-- III.3.6 arg. 1, s.c., co., ad 1. A single token of the assumed nature may have each of the three as bearer in the supposition. The corresponding claim about one personal subject would identify Father and Son. This is a consistency witness; Aquinas’s further theological premise concerns what divine power can effect. -/
theorem one_numerically_designated_humanity_can_be_shared_without_a_single_person_common_to_father_and_son :
    (∃ united : Aquinas.AssumingPerson.Person → Unit → Prop,
       ∀ p, ∃! n, united p n) ∧
    ¬ (∃ h : Aquinas.AssumingPerson.Person, h = .father ∧ h = .son) := by
  obtain ⟨⟨held,present⟩,excluded⟩ := Aquinas.AssumingPerson.three_bearers_one_nature_not_one_hypostasis
  exact ⟨⟨held,fun p => ⟨(),present p,fun n _ => Subsingleton.elim n ()⟩⟩,excluded⟩

/-- III.3.6 arg. 2 and ad 2. Each particular union terminates in its own personal subject. Identifying all those subjects would identify two persons whom the hypothesis keeps distinct. This tests the exchanged quantifiers in the objection. -/
theorem personal_unity_for_each_bearer_does_not_require_one_bearer_for_all_the_unions {Nature Person : Type}
    (father son : Person)
    (humanity : Nature)
    (perUnion : Person → Nature → Person)
    (unites : Person → Nature → Prop)
    (two : father ≠ son)
    (allAssume : ∀ p, unites p humanity)
    (personal : ∀ p n, unites p n → perUnion p n = p) :
    (∀ p, perUnion p humanity = p) ∧ ¬ (∃ x, ∀ p, perUnion p humanity = x) := by
  have each : ∀ p, perUnion p humanity = p := fun p => personal _ _ (allAssume p)
  refine ⟨each,?_⟩
  rintro ⟨x,shared⟩
  exact two ((each father).symm.trans ((shared father).trans ((shared son).symm.trans (each son))))

/-- III.3.6 co. and ad 2, with Lombard III.1 c.3. A work with one recipient cannot be the identical work of Father and Son if its recipient must be exclusively its particular agent. It remains possible for a common work to be related to both persons as recipients in the supposition Aquinas considers. -/
theorem the_single_recipient_of_a_work_in_lombards_argument_is_a_condition_on_the_work {Person Work : Type}
    (father son : Person)
    (work : Person → Work)
    (soleRecipient : Work → Person)
    (serves : Work → Person → Prop)
    (different : father ≠ son)
    (common : work father = work son)
    (participants : ∀ p, serves (work p) p) :
    (serves (work father) father ∧ serves (work father) son) ∧ ¬ (soleRecipient (work father) = father ∧ soleRecipient (work son) = son) := by
  have other : serves (work father) son := common.symm ▸ participants son
  exact ⟨⟨participants father,other⟩,Lombard.each_person_assuming_for_himself_would_divide_the_work_by_its_recipient father son work soleRecipient different common⟩

/-- III.3.6 ad 1, 1 Corinthians 6:17 and Augustine, Trinity VI.3.4. A shared qualified predication of unity can be true of two things different in nature. It does not supply a general inference to identity of the subjects. -/
theorem one_spirit_by_adherence_leaves_the_natures_of_the_adhering_spirits_distinct {Nature Spirit : Type}
    (human divine : Spirit)
    (natureOf : Spirit → Nature)
    (adheres oneSpirit : Spirit → Spirit → Prop)
    (different : natureOf human ≠ natureOf divine)
    (adherence : adheres human divine)
    (verse : ∀ x y, adheres x y → oneSpirit x y) :
    (oneSpirit human divine ∧ human ≠ divine) ∧ ¬ (∀ x y, oneSpirit x y → x = y) := by
  have joined := verse _ _ adherence
  have two : human ≠ divine := fun e => different (congrArg natureOf e)
  exact ⟨⟨joined,two⟩,fun rule => two (rule _ _ joined)⟩

/-- III.3.6 arg. 3 and ad 3 with I.39.4. In the hypothesis the Father and Son can both receive the name man. To beget eternally belongs properly to the Father. Predicating it of the man standing for the Father keeps that reference fixed. The attempted syllogism silently changes the referent. -/
theorem the_human_name_can_stand_for_the_father_without_carrying_his_personal_property_to_the_son {Person : Type}
    (father son : Person)
    (divine human begets unbegotten : Person → Prop)
    (bothDivine : divine father ∧ divine son)
    (bothHuman : human father ∧ human son)
    (paternity : begets father)
    (proper : ∀ p, begets p → p = father)
    (unoriginated : unbegotten father)
    (origin : ¬ unbegotten son)
    (different : father ≠ son) :
    ((∃ p, human p ∧ unbegotten p) ∧ ¬ (∀ p, human p → unbegotten p)) ∧ (human son ∧ ¬ begets son) := by
  have fixesName := Aquinas.Prima.the_concrete_name_supposes_for_a_person Person father divine begets bothDivine.1 paternity proper
  exact ⟨⟨⟨father,bothHuman.1,unoriginated⟩,fun all => origin (all _ bothHuman.2)⟩,⟨bothHuman.2,fun b => different ((fixesName son).1 ⟨bothDivine.2,b⟩).symm⟩⟩

/-- III.3.6 arg. 3 and ad 3. A property belonging to the numerically shared assumed nature reaches every person subsisting in it. The Father’s incommunicable property gives a counterinstance to an unrestricted passage of predicates among the persons. -/
theorem communicating_a_predicate_of_nature_and_communicating_a_personal_relation_have_different_conditions {Attribute Nature Person : Type}
    (father son : Person)
    (humanity : Nature)
    (subsists : Person → Nature → Prop)
    (natural : Nature → Attribute → Prop)
    (predicated : Person → Attribute → Prop)
    (proper : Attribute)
    (shared : subsists father humanity ∧ subsists son humanity)
    (transfer : ∀ p n a, subsists p n → natural n a → predicated p a)
    (personal : predicated father proper ∧ ¬ predicated son proper) :
    (∀ a, natural humanity a → predicated father a ∧ predicated son a) ∧ ¬ natural humanity proper := by
  exact ⟨fun a h => ⟨transfer _ _ _ shared.1 h,transfer _ _ _ shared.2 h⟩,fun h => personal.2 (transfer _ _ _ shared.2 h)⟩

end Aquinas.SeveralPersonsOneHumanityAndTheScopeOfPersonalNames
