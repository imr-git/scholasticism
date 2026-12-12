import Scholasticism.Lombard.HypostasisAndNatureArguments
import Scholasticism.Aquinas.AssumingPerson

namespace Aquinas.TheDivineNatureConsideredInTheWord

/-- III.3.2 arg. 1 and ad 1. The divine nature considered in the Word and the Word have one suppositum. The Father and the Word are distinct subjects. Effecting a union to the Word can be predicated under both descriptions while the reflexive term returns to the same subject only in the first case. -/
theorem a_reflexive_term_picks_out_the_person_to_whom_the_assumption_is_made {Description Person : Type}
    (natureInWord word father : Description)
    (subjectOf : Description → Person)
    (effectsTo : Description → Person → Prop)
    (toSelf : Description → Prop)
    (oneSubject : subjectOf natureInWord = subjectOf word)
    (differentPersons : subjectOf father ≠ subjectOf word)
    (efficacy : effectsTo natureInWord (subjectOf word))
    (fatherActs : effectsTo father (subjectOf word))
    (uniqueTerm : ∀ d p, effectsTo d p → p = subjectOf word)
    (reflexive : ∀ d, toSelf d ↔ effectsTo d (subjectOf d)) :
    toSelf natureInWord ∧ effectsTo father (subjectOf word) ∧ ¬ toSelf father := by
  have self := (reflexive natureInWord).2 (oneSubject.symm ▸ efficacy)
  exact ⟨self,fatherActs,fun h => differentPersons (uniqueTerm _ _ ((reflexive father).1 h))⟩

/-- III.3.2 s.c., Fulgentius De fide II.14 and Lombard III.5. The words on the nature always begotten are explained by Aquinas as reception by eternal generation. Distinguish the personal subject of generation from the common essence. The Father and the Son share one nature, while the Son receives it from the Father. -/
theorem receiving_the_one_nature_by_generation_does_not_make_one_divine_essence_generate_another {Nature Person : Type}
    (father son : Person)
    (natureOf : Person → Nature)
    (begotten : Person → Prop)
    (generates : Nature → Nature → Prop)
    (receivesFrom : Person → Person → Nature → Prop)
    (generativeRelation : begotten son)
    (commonNature : natureOf father = natureOf son)
    (noSelf : ∀ n, ¬ generates n n)
    (reception : receivesFrom son father (natureOf son)) :
    receivesFrom son father (natureOf son) ∧ begotten son ∧ ¬ generates (natureOf father) (natureOf son) := by
  have distinction := Lombard.the_common_essence_is_not_begotten_even_though_its_possessor_is_begotten father son natureOf begotten generates generativeRelation commonNature noSelf
  exact ⟨reception,distinction⟩

/-- III.3.2 arg. 2 and ad 2, with Lombard III.5.1. Goodness and wisdom belong to the common nature in itself. The nature as possessed by the Word is united to flesh in him. The Father shares the common goodness and is not personally the subject of that union. -/
theorem a_common_divine_perfection_and_incarnation_in_one_hypostasis_have_different_scopes {Nature Person : Type}
    (father word : Person)
    (divinity : Nature)
    (bears unitedHere : Person → Nature → Prop)
    (good : Person → Prop)
    (common : ∀ p, bears p divinity)
    (inWord : unitedHere word divinity)
    (personalTerm : ∀ p, unitedHere p divinity → p = word)
    (distinct : father ≠ word)
    (essentialGood : ∀ p, bears p divinity → good p) :
    (good father ∧ good word) ∧ (∃ p, bears p divinity ∧ unitedHere p divinity) ∧ ¬ (∀ p, bears p divinity → unitedHere p divinity) := by
  have scopes := Lombard.the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis father word divinity bears unitedHere common inWord personalTerm distinct
  exact ⟨⟨essentialGood _ (common _),essentialGood _ (common _)⟩,scopes⟩

/-- III.3.2 co., with Damascene De fide orthodoxa III.6 and Lombard III.5 c.2. Conversion is excluded by retained distinct natures. The additional language of the divine nature incarnate is explained by the union in the person and cannot establish conversion of divinity into flesh. -/
theorem the_flesh_is_really_united_while_the_source_of_its_assumption_retains_its_nature {Nature Person : Type}
    (divine human : Nature)
    (word : Person)
    (united : Person → Nature → Nature → Prop)
    (calledIncarnate : Person → Nature → Prop)
    (union : united word divine human)
    (distinct : divine ≠ human)
    (damascene : ∀ p n, united p n human → calledIncarnate p n) :
    calledIncarnate word divine ∧ united word divine human ∧ ¬ (∀ p x y, united p x y → x = y) := by
  have distinctInUnion := Lombard.union_of_natures_in_one_person_does_not_require_conversion_of_either_nature divine human word united union distinct
  exact ⟨damascene _ _ union,distinctInUnion⟩

/-- III.3.2 arg. 3 and ad 3. The objection distinguishes what acts from that by which it acts. Aquinas applies divine simplicity and operation according to being to identify their referents in God. The two ways of speaking about an operation remain available. -/
theorem an_action_may_be_attributed_to_the_principle_by_which_the_one_agent_acts {Operation Term : Type}
    (actingSubject principle : Term)
    (assumption : Operation)
    (performs byWhich : Term → Operation → Prop)
    (simplicity : actingSubject = principle)
    (agentActs : performs actingSubject assumption)
    (operativePower : byWhich principle assumption) :
    (performs principle assumption ∧ byWhich actingSubject assumption) ∧ ¬ (∀ t op, byWhich t op → ¬ performs t op) := by
  subst principle
  exact ⟨⟨agentActs,operativePower⟩,fun rule => rule _ _ operativePower agentActs⟩

end Aquinas.TheDivineNatureConsideredInTheWord
