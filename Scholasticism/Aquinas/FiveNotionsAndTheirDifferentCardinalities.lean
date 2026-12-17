import Scholasticism.Aquinas.TheOneSubjectAndItsSeveralNotions

namespace Aquinas.Prima

/-- ST I. 32.3, arg. 1 A restriction to positive relations. -/
theorem if_every_notion_were_a_relation_the_four_relations_would_exhaust_the_notions
    (Kind : Type)
    (paternity filiation spiration procession : Kind)
    (notion relation : Kind → Prop)
    (restriction : ∀ n, notion n → relation n)
    (four : ∀ n, relation n → n = paternity ∨ n = filiation ∨ n = spiration ∨ n = procession)
    : ∀ n, notion n → n ≠ paternity → n ≠ filiation → n ≠ spiration → n = procession := by
  intro n h np nf ns
  rcases four _ (restriction _ h) with e|e|e|e
  · exact (np e).elim
  · exact (nf e).elim
  · exact (ns e).elim
  · exact e

/-- ST I. 32.3, arg. 2 What fivefold would require. -/
theorem transferring_every_explanatory_count_to_the_bearer_would_make_the_divine_subject_fivefold
    (persons notions : Nat)
    (allCountsTransfer : Prop)
    (oneCount : allCountsTransfer → persons = notions)
    (people : persons = 3)
    (accounts : notions = 5)
    : persons ≠ notions ∧ ¬ allCountsTransfer := by
  have n : persons ≠ notions := by omega
  exact ⟨n,fun t => n (oneCount t)⟩

/-- ST I. 32.3, arg. 3 Real differences or conceptual differences. -/
theorem the_dilemma_from_three_properties_of_the_father_needs_a_substitution_rule_for_their_formal_accounts
    (Kind Person : Type)
    (paternity spiration : Kind)
    (father : Person)
    (bearer : Kind → Person)
    (account : Kind → Kind)
    (common : bearer paternity = father ∧ bearer spiration = father)
    (separateGrounds : account paternity ≠ account spiration)
    : bearer paternity = bearer spiration ∧ ¬ (∀ p q, bearer p = bearer q → account p = account q) := by
  have h := common.1.trans common.2.symm
  exact ⟨h,fun t => separateGrounds (t _ _ h)⟩

/-- ST I. 32.3, s. c. 1 The first contrary proposes more than five. -/
theorem a_sixth_notion_would_follow_if_every_negative_endpoint_had_the_status_of_innascibility
    (Kind : Type)
    (unoriginated noSuccessor : Kind)
    (negativeEndpoint accepted : Kind → Prop)
    (endpoints : negativeEndpoint unoriginated ∧ negativeEndpoint noSuccessor)
    (expansion : ∀ n, negativeEndpoint n → accepted n)
    (different : unoriginated ≠ noSuccessor)
    : accepted unoriginated ∧ accepted noSuccessor ∧ unoriginated ≠ noSuccessor := ⟨expansion _ endpoints.1,expansion _ endpoints.2,different⟩

/-- ST I. 32.3, s. c. 2 The second proposed additional notion. -/
theorem a_notion_shared_by_son_and_spirit_would_follow_if_a_common_source_gave_one_specific_mode_of_origin
    (Person Kind : Type)
    (father son spirit : Person)
    (source : Person → Person)
    (mode : Person → Kind)
    (bothFrom : source son = father ∧ source spirit = father)
    (commonMode : ∀ p q, source p = source q → mode p = mode q)
    : source son = source spirit ∧ mode son = mode spirit := by
  have h := bothFrom.1.trans bothFrom.2.symm
  exact ⟨h,commonMode _ _ h⟩

inductive PersonalNotion32 where
  | unoriginated | fatherhood | sonship | commonSpiration | procession
  deriving DecidableEq

def personalNotions32 : List PersonalNotion32 :=
  [.unoriginated, .fatherhood, .sonship, .commonSpiration, .procession]

def constitutesPerson32 : PersonalNotion32 → Bool
  | .fatherhood | .sonship | .procession => true
  | .unoriginated | .commonSpiration => false

/-- ST I.32.3, co. The three restrictions of a repetition-free list of five. -/
theorem the_five_notions_give_four_positive_relations_four_proper_properties_and_three_constitutive_properties :
    personalNotions32.Nodup ∧
    (∀ n : PersonalNotion32, n ∈ personalNotions32) ∧
    personalNotions32.length = 5 ∧
    (personalNotions32.filter (· != .unoriginated)).length = 4 ∧
    (personalNotions32.filter (· != .commonSpiration)).length = 4 ∧
    (personalNotions32.filter constitutesPerson32).length = 3 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide⟩
  intro n
  cases n <;> decide

/-- ST I. 32.3, co. Why one relation is excluded from the list of properties. -/
theorem two_actual_bearers_of_common_spiration_exclude_it_from_the_proper_properties
    (Kind Person : Type)
    (father son : Person)
    (spiration paternity : Kind)
    (belongs : Kind → Person → Prop)
    (proper : Kind → Prop)
    (shared : belongs spiration father ∧ belongs spiration son)
    (distinct : father ≠ son)
    (individual : ∀ n, proper n ↔ (∀ p q, belongs n p → belongs n q → p = q))
    (paternal : ∀ p, belongs paternity p → p = father)
    : (¬ proper spiration ∧ proper paternity) ∧ spiration ≠ paternity := by
  have h := notions_shared_and_person_constituting Person Kind father son spiration paternity belongs proper shared distinct individual paternal
  exact ⟨h,fun e => h.1 (e ▸ h.2)⟩

/-- ST I. 32.3, ad 1 The negative principle of recognition. -/
theorem innascibility_counts_as_a_notion_without_being_a_fifth_positive_relation
    (Kind : Type)
    (innascibility : Kind)
    (identifies positiveRelation : Kind → Prop)
    (negativeAccount : identifies innascibility ∧ ¬ positiveRelation innascibility)
    : (∃ n, identifies n ∧ ¬ positiveRelation n) ∧ ¬ (∀ n, identifies n → positiveRelation n) := ⟨⟨innascibility,negativeAccount⟩,fun t => negativeAccount.2 (t _ negativeAccount.1)⟩

/-- ST I. 32.3, ad 2 What the accounts enumerate. -/
theorem different_constants_for_the_notion_count_and_the_person_count_exclude_transferring_fivefold_to_the_subject
    (Person Kind : Type)
    (father : Person)
    (n m : Kind)
    (ofWhom : Kind → Person)
    (grounds : n ≠ m)
    (reports : ofWhom n = father ∧ ofWhom m = father)
    : (∃ x y, x ≠ y ∧ ofWhom x = ofWhom y) ∧ ¬ (∀ x y, ofWhom x = ofWhom y → x = y) := by
  have h := reports.1.trans reports.2.symm
  exact ⟨⟨n,m,grounds,h⟩,fun t => grounds (t _ _ h)⟩

/-- ST I. 32.3, ad 3 An attribute and its formal description. -/
theorem predicating_power_of_knowledge_does_not_identify_the_formal_accounts_of_the_two_attributes
    (Kind Person : Type)
    (power knowledge : Kind)
    (reality : Kind → Person)
    (account : Kind → Kind)
    (sameBeing : reality power = reality knowledge)
    (differentAccounts : account power ≠ account knowledge)
    : power ≠ knowledge ∧ ¬ (∀ p q, reality p = reality q → account p = account q) := ⟨fun e => differentAccounts (congrArg account e),fun r => differentAccounts (r _ _ sameBeing)⟩

/-- ST I. 32.3, ad 4 Two asymmetric negations. -/
theorem absence_of_a_further_person_from_the_spirit_does_not_qualify_on_the_same_ground_as_the_fathers_innascibility
    (Kind : Type)
    (underived noFurther : Kind)
    (negative disclosesDignity qualifies : Kind → Prop)
    (first : negative underived ∧ disclosesDignity underived)
    (lastCase : negative noFurther ∧ ¬ disclosesDignity noFurther)
    (requirement : ∀ n, qualifies n → disclosesDignity n)
    : ¬ qualifies noFurther ∧ ¬ (∀ n, negative n → disclosesDignity n) ∧ underived ≠ noFurther := by
  exact ⟨fun h => lastCase.2 (requirement _ h),fun r => lastCase.2 (r _ lastCase.1),fun e => lastCase.2 (e ▸ first.2)⟩

/-- ST I. 32.3, ad 5 A shared source and a shared mode. -/
theorem one_specific_mode_of_active_spiration_does_not_make_generation_and_procession_one_specific_mode_of_reception
    (Kind Person : Type)
    (father son spirit : Person)
    (fromWhom : Person → Person)
    (receivedMode givesSpirit : Person → Kind)
    (commonSource : fromWhom son = father ∧ fromWhom spirit = father)
    (modes : receivedMode son ≠ receivedMode spirit)
    (commonAct : givesSpirit father = givesSpirit son)
    : (givesSpirit father = givesSpirit son ∧ fromWhom son = fromWhom spirit) ∧ ¬ (∀ p q, fromWhom p = fromWhom q → receivedMode p = receivedMode q) := by
  have h := commonSource.1.trans commonSource.2.symm
  exact ⟨⟨commonAct,h⟩,fun r => modes (r _ _ h)⟩

end Aquinas.Prima
