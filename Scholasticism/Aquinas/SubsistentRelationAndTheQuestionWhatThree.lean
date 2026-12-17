import Scholasticism.Lombard.TrinitarianWitnessArguments
import Scholasticism.Aquinas.DivinePredicationAndTheVocabularyOfPerson

namespace Aquinas.Prima

/-- ST I. 29.4, arg. 1 Augustine on the person of the Father. -/
theorem augustines_absolute_use_of_person_carries_a_common_predicate_without_carrying_fatherhood_to_the_son
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (personal : Kind → Prop)
    (paternal : Person → Prop)
    (unity : nature father = nature son)
    (fatherPerson : personal (nature father))
    (fatherhood : paternal father)
    (distinct : ¬ paternal son)
    : (personal (nature father) ∧ personal (nature son)) ∧ ¬ (∀ p, personal (nature p) → paternal p) := by
  have h := Lombard.the_essential_reading_of_person_does_not_distinguish_the_father_from_the_son father son nature personal paternal unity fatherPerson fatherhood distinct
  exact ⟨⟨fatherPerson,h.1⟩,h.2.2⟩

/-- ST I. 29.4, arg. 2 The textual premise about the three witnesses. -/
theorem a_heavenly_witness_text_can_preserve_distinct_witnesses_while_speaking_of_one_godhead
    (Person Kind : Type)
    (father word spirit : Person)
    (testifies nature : Person → Kind)
    (godhead : Kind)
    (divine : Person → Prop)
    (distinct : father ≠ word)
    (testimony : testifies father = testifies word ∧ testifies word = testifies spirit)
    (persons : divine father ∧ divine word ∧ divine spirit)
    (unity : ∀ p, divine p → nature p = godhead)
    : (nature father = nature spirit ∧ testifies father = testifies spirit) ∧ ¬ (∀ a b, testifies a = testifies b → a = b) := by
  have h := Lombard.the_three_heavenly_witnesses_support_essential_unity_on_lombards_stated_reading father word spirit testifies nature godhead divine distinct testimony persons unity
  exact ⟨⟨h.1.1.trans h.1.2,h.2.1⟩,fun f => distinct (f _ _ testimony.1)⟩

/-- ST I. 29.4, arg. 2 The semantic premise in the objection. -/
theorem answering_what_three_implies_essential_signification_only_if_the_question_itself_asks_after_essence
    (Kind : Type)
    (whatThree persons essence : Kind)
    (asks : Kind → Kind)
    (adequate signifies : Kind → Kind → Prop)
    (scope : asks whatThree = essence)
    (response : adequate persons whatThree)
    (ruleMeaning : ∀ w q, adequate w q → signifies w (asks q))
    : signifies persons essence ∧ ¬ (∃ w, adequate w whatThree ∧ ¬ signifies w essence) := by
  have h := Lombard.the_schools_argument_from_what_the_three_are_requires_its_semantic_premise_about_an_adequate_answer whatThree persons essence asks adequate signifies scope response ruleMeaning
  exact ⟨h.1,fun ⟨w,a,n⟩ => h.2 w n a⟩

/-- ST I. 29.4, arg. 3 The Aristotelian appeal to a definition. -/
theorem using_the_common_definition_as_exhaustive_for_a_divine_person_would_preclude_a_specific_relational_condition
    (Kind : Type)
    (relation substance : Kind)
    (inGeneral inSpecial : Kind → Prop)
    (common : inGeneral substance ∧ ¬ inGeneral relation)
    (covered : ∀ f, inSpecial f → inGeneral f)
    : ¬ inSpecial relation := fun h => common.2 (covered _ h)

/-- ST I. 29.4, arg. 4 Human, angelic and divine persons. -/
theorem an_extra_relational_condition_would_yield_equivocation_if_every_difference_of_specific_conditions_destroyed_common_meaning
    (Kind : Type)
    (divine human angel : Kind)
    (distinguishedByOrigin : Kind → Prop)
    (equivocal : Kind → Kind → Prop)
    (difference : distinguishedByOrigin divine ∧ ¬ distinguishedByOrigin human ∧ ¬ distinguishedByOrigin angel)
    (ruleOfDifference : ∀ p q, distinguishedByOrigin p → ¬ distinguishedByOrigin q → equivocal p q)
    : equivocal divine human ∧ equivocal divine angel := ⟨ruleOfDifference _ _ difference.1 difference.2.1,ruleOfDifference _ _ difference.1 difference.2.2⟩

/-- ST I. 29.4, s. c. Boethius’s test for an essential name. -/
theorem the_relational_names_distinguish_the_persons_in_a_way_that_common_predicates_cannot
    (Person Kind : Type)
    (father son : Person)
    (fatherName : Kind)
    (applies : Kind → Person → Prop)
    (essential personalTitle relative : Kind → Prop)
    (paternity : applies fatherName father ∧ ¬ applies fatherName son)
    (common : ∀ n, essential n → applies n father → applies n son)
    (personal : personalTitle fatherName)
    (modes : ∀ n, personalTitle n → essential n ∨ relative n)
    : ¬ essential fatherName ∧ relative fatherName := by
  have n : ¬ essential fatherName := fun e => paternity.2 (common _ e paternity.1)
  exact ⟨n,(modes _ personal).resolve_left n⟩

/-- ST I. 29.4, co. Why a merely conventional plural is inadequate. -/
theorem a_plural_confession_could_not_distinguish_three_if_its_whole_content_were_just_the_one_essence
    (Person Kind : Type)
    (father son : Person)
    (nature countedAs : Person → Kind)
    (persons : father ≠ son)
    (common : nature father = nature son)
    (essentialOnly : ∀ p, countedAs p = nature p)
    : countedAs father = countedAs son ∧ ¬ (∀ p q, countedAs p = countedAs q → p = q) := by
  have e := (essentialOnly father).trans (common.trans (essentialOnly son).symm)
  exact ⟨e,fun r => persons (r _ _ e)⟩

/-- ST I. 29.4, co. The more and less common accounts. -/
theorem the_specific_account_of_a_human_can_contain_a_condition_the_generic_account_of_an_animal_leaves_open
    (Kind : Type)
    (horse : Kind)
    (animal human rational : Kind → Prop)
    (species : ∀ x, human x → animal x ∧ rational x)
    (horseCase : animal horse ∧ ¬ rational horse)
    : (∀ x, human x → rational x) ∧ ¬ human horse ∧ ¬ (∀ x, animal x → rational x) := ⟨fun x h => (species x h).2,fun h => horseCase.2 (species _ h).2,fun r => horseCase.2 (r _ horseCase.1)⟩

/-- ST I. 29.4, co. A subsisting relation as hypostasis. -/
theorem a_divine_person_has_a_constitutive_relation_of_origin_that_shares_the_being_of_its_subsistent_bearer
    (Person Kind : Type)
    (father : Person)
    (personal subsists : Person → Prop)
    (constitutes : Kind → Person → Prop)
    (relational : Kind → Prop)
    (relationBeing : Kind → Kind)
    (bearerBeing : Person → Kind)
    (person : personal father)
    (independence : ∀ p, personal p → subsists p)
    (individuates : ∀ p, personal p → (∃ r, constitutes r p))
    (origin : ∀ r p, constitutes r p → relational r)
    (simplicity : ∀ r p, constitutes r p → relationBeing r = bearerBeing p)
    : subsists father ∧ (∃ r, relational r ∧ constitutes r father ∧ relationBeing r = bearerBeing father) := by
  have h := divine_person_signifies_subsisting_relation Person Kind personal subsists constitutes relational independence individuates origin father person
  obtain ⟨r,rr,c⟩ := h.2
  exact ⟨h.1,⟨r,rr,c,simplicity _ _ c⟩⟩

/-- ST I. 29.4, co. The two orders of signification. -/
theorem the_two_orders_of_direct_and_indirect_signification_can_pick_out_one_subsisting_subject
    (Kind : Type)
    (relativeRoute essentialRoute : Kind)
    (referent formalFocus : Kind → Kind)
    (pointsToOpposite : Kind → Prop)
    (subject : referent relativeRoute = referent essentialRoute)
    (relational : pointsToOpposite (formalFocus relativeRoute))
    (essential : ¬ pointsToOpposite (formalFocus essentialRoute))
    : (referent relativeRoute = referent essentialRoute ∧ formalFocus relativeRoute ≠ formalFocus essentialRoute) ∧ relativeRoute ≠ essentialRoute := by
  have h := one_reality_under_absolute_and_relative_accounts Kind Kind Kind essentialRoute relativeRoute referent formalFocus pointsToOpposite subject relational essential
  exact ⟨h,fun same => h.2 (congrArg formalFocus same)⟩

/-- ST I. 29.4, ad 1 Predication of the subject itself. -/
theorem a_name_spoken_of_the_subject_can_have_its_personal_ground_in_an_opposed_relation
    (Person Kind : Type)
    (father son : Person)
    (paternity : Kind)
    (being : Person → Kind)
    (signifies : Kind → Kind)
    (borneBy : Kind → Person → Prop)
    (namedInItself : Person → Prop)
    (personal : namedInItself father)
    (ground : borneBy paternity father)
    (simple : ∀ r p, borneBy r p → signifies r = being p)
    (onlyFather : ∀ p, borneBy paternity p → p = father)
    (distinct : son ≠ father)
    : namedInItself father ∧ (signifies paternity = being father ∧ ¬ borneBy paternity son) := ⟨personal,Lombard.intrinsic_relation_determines_its_personal_bearer father son paternity being signifies borneBy ground simple onlyFather distinct⟩

/-- ST I. 29.4, ad 2 A fish as answer to a what-question. -/
theorem the_question_what_swims_in_the_sea_can_be_answered_by_identifying_a_subject
    (Kind : Type)
    (fishReply seaQuestion : Kind)
    (adequate : Kind → Kind → Prop)
    (identifiesSwimmer suppliesDefinition : Kind → Prop)
    (exampleFish : adequate fishReply seaQuestion ∧ identifiesSwimmer fishReply)
    (noDefinition : ¬ suppliesDefinition fishReply)
    : (∃ w, adequate w seaQuestion ∧ identifiesSwimmer w) ∧ ¬ (∀ w q, adequate w q → suppliesDefinition w) := ⟨⟨fishReply,exampleFish⟩,fun h => noDefinition (h _ _ exampleFish.1)⟩

/-- ST I. 29.4, ad 3 What individual adds in this nature. -/
theorem an_incommunicable_subject_in_the_divine_nature_requires_a_personal_difference_unexplained_by_a_common_nature
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (originDifference : Person → Person → Prop)
    (incommunicable : father ≠ son)
    (oneNature : nature father = nature son)
    (individuation : ∀ x y, x ≠ y → nature x = nature y → originDifference x y)
    : originDifference father son ∧ ¬ (∀ x y, originDifference x y → nature x ≠ nature y) := by
  have h := individuation _ _ incommunicable oneNature
  exact ⟨h,fun r => r _ _ h oneNature⟩

/-- ST I. 29.4, ad 4 What the animal example can establish. -/
theorem horse_and_ass_supply_a_counterexample_to_inferring_equivocation_from_every_difference_in_specific_accounts
    (Kind : Type)
    (horse ass : Kind)
    (specificAccount genericAccount : Kind → Kind)
    (species : specificAccount horse ≠ specificAccount ass)
    (genus : genericAccount horse = genericAccount ass)
    : (∃ x y, specificAccount x ≠ specificAccount y ∧ genericAccount x = genericAccount y) ∧ ¬ (∀ x y, specificAccount x ≠ specificAccount y → genericAccount x ≠ genericAccount y) := ⟨⟨horse,ass,species,genus⟩,fun r => r _ _ species genus⟩

end Aquinas.Prima
