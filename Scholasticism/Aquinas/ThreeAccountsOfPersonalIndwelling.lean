import Scholasticism.Aquinas.TheDignityOfTheGiverAndTheRecipient

namespace Aquinas.Prima

inductive SenseOfIn42 where
  | partInWhole
  | wholeInParts
  | speciesInGenus
  | genusInDefinition
  | formInMatter
  | eventInMover
  | thingInEnd
  | bodyInPlace
  deriving DecidableEq

/-- ST I. 42.5, arg. 1 The eight senses of being in. -/
theorem excluding_each_of_the_eight_physical_senses_entails_absence_only_under_the_exhaustion_premise
    (Person : Type)
    (father son : Person)
    (holdsIn : SenseOfIn42 → Person → Person → Prop)
    (indwells : Person → Person → Prop)
    (rangeRule : ∀ x y, indwells x y → (∃ m, holdsIn m x y))
    (excluded : ¬ holdsIn .partInWhole father son ∧ ¬ holdsIn .wholeInParts father son ∧ ¬ holdsIn .speciesInGenus father son ∧ ¬ holdsIn .genusInDefinition father son ∧ ¬ holdsIn .formInMatter father son ∧ ¬ holdsIn .eventInMover father son ∧ ¬ holdsIn .thingInEnd father son ∧ ¬ holdsIn .bodyInPlace father son)
    : ¬ indwells father son := by
  intro h
  obtain ⟨m,hit⟩ := rangeRule _ _ h
  rcases excluded with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  cases m <;> contradiction

/-- ST I. 42.5, arg. 2 The origins of the ruler in Micah. -/
theorem an_egress_from_of_old_would_exclude_abiding_in_the_source_if_egress_meant_departure
    (Person : Type)
    (son father : Person)
    (comesFrom departsFrom remainsIn : Person → Person → Prop)
    (text : comesFrom son father)
    (reading : ∀ x y, comesFrom x y → departsFrom x y)
    (departure : ∀ x y, departsFrom x y → ¬ remainsIn x y)
    : departsFrom son father ∧ ¬ remainsIn son father := by
  have d := reading _ _ text
  exact ⟨d,departure _ _ d⟩

/-- ST I. 42.5, arg. 3 What kind of opposition excludes presence. -/
theorem treating_relative_opposition_as_excluding_all_forms_of_presence_would_exclude_mutual_presence
    (Person : Type)
    (father son : Person)
    (opposed contrary within : Person → Person → Prop)
    (relations : opposed father son ∧ opposed son father)
    (interchange : ∀ x y, opposed x y → contrary x y)
    (incompatible : ∀ x y, contrary x y → ¬ within x y)
    : ¬ within father son ∧ ¬ within son father := ⟨incompatible _ _ (interchange _ _ relations.1),incompatible _ _ (interchange _ _ relations.2)⟩

/-- ST I. 42.5, s. c. Two directions in John. -/
theorem the_two_clauses_of_john_exclude_either_unilateral_reading_of_divine_indwelling
    (Person : Type)
    (father son : Person)
    (within fromPerson : Person → Person → Prop)
    (john : within son father ∧ within father son)
    (origin : fromPerson son father)
    (underived : ¬ fromPerson father son)
    : (within son father ∧ fromPerson son father) ∧ ¬ (∀ x y, within x y → fromPerson x y) := ⟨⟨john.1,origin⟩,fun h => underived (h _ _ john.2)⟩

/-- ST I. 42.5, co. Presence through the one essence. -/
theorem the_unchanged_communication_of_one_subsisting_nature_entails_both_directions_of_essential_presence
    (Person Kind : Type)
    (father son : Person)
    (essence : Person → Kind)
    (presentIn : Kind → Person → Prop)
    (within : Person → Person → Prop)
    (birth : essence son = essence father)
    (retained : presentIn (essence father) father)
    (received : presentIn (essence son) son)
    (subsistence : ∀ p q, presentIn (essence p) q → within p q)
    (distinct : father ≠ son)
    : (within son father ∧ within father son) ∧ ¬ (∀ p q, essence p = essence q → p = q) := by
  have forward : presentIn (essence son) father := birth.symm ▸ retained
  have backward : presentIn (essence father) son := birth ▸ received
  have distinction := Lombard.divine_nature_does_not_count_persons_as_individual_natures father son essence distinct birth.symm
  exact ⟨⟨subsistence _ _ forward,subsistence _ _ backward⟩,distinction⟩

/-- ST I. 42.5, co. Presence in the account of a relative. -/
theorem opposed_relations_of_birth_entail_mutual_reference_without_reversing_the_direction_of_birth
    (Person : Type)
    (father son : Person)
    (bornOf refersTo : Person → Person → Prop)
    (birth : bornOf son father)
    (orientation : ¬ bornOf father son)
    (paternal : ∀ child source, bornOf child source → refersTo source child)
    (filial : ∀ child source, bornOf child source → refersTo child source)
    : (refersTo father son ∧ refersTo son father) ∧ ¬ (∀ p q, refersTo p q → bornOf p q) := ⟨⟨paternal _ _ birth,filial _ _ birth⟩,fun law => orientation (law _ _ (paternal _ _ birth))⟩

/-- ST I. 42.5, co. Presence through interior origin. -/
theorem an_interior_word_abides_in_its_speaker_and_contains_what_the_speaker_expresses_of_himself
    (Person : Type)
    (source product : Person)
    (proceeds expresses contains within : Person → Person → Prop)
    (origin : proceeds product source)
    (immanence : ∀ p a, proceeds p a → within p a)
    (content : expresses product source)
    (intentional : ∀ p a, expresses p a → contains p a)
    (objectIn : ∀ p a, contains p a → within a p)
    : (within product source ∧ within source product) ∧ contains product source := by
  have c := intentional _ _ content
  exact ⟨⟨immanence _ _ origin,objectIn _ _ c⟩,c⟩

/-- ST I. 42.5, ad 1 The limit of the originating principle. -/
theorem the_nearest_created_analogy_preserves_reference_to_an_origin_but_fails_the_test_of_one_numerical_essence
    (Person Kind : Type)
    (mover effect father son : Person)
    (origin : Person → Person → Prop)
    (essence : Person → Kind)
    (pairs : origin effect mover ∧ origin son father)
    (finite : essence effect ≠ essence mover)
    (divine : essence son = essence father)
    : (∃ x y, origin x y ∧ essence x = essence y) ∧ (∃ x y, origin x y ∧ essence x ≠ essence y) ∧ ¬ (∀ x y, origin x y → essence x ≠ essence y) := ⟨⟨son,father,pairs.2,divine⟩,⟨effect,mover,pairs.1,finite⟩,fun universal => universal _ _ pairs.2 divine⟩

/-- ST I. 42.5, ad 2 The word from the heart. -/
theorem the_words_interior_egress_distinguishes_the_related_persons_without_separating_their_natures
    (Person Kind : Type)
    (father son : Person)
    (nature expressed : Person → Kind)
    (origin : Person → Person → Prop)
    (birth : origin son father)
    (noSelf : ∀ p, ¬ origin p p)
    (meaning : expressed son = nature father)
    (perfect : nature son = expressed son)
    : (son ≠ father ∧ nature son = nature father) ∧ ¬ (∀ p q, origin p q → nature p ≠ nature q) := by
  have h := the_words_perfect_intelligible_origin_excludes_difference_of_nature_without_erasing_the_relation_of_origin Person Kind father son nature expressed origin birth meaning perfect
  exact ⟨⟨fun e => noSelf _ (e ▸ birth),h.1.2⟩,h.2⟩

/-- ST I. 42.5, ad 3 Opposition in relation. -/
theorem personal_opposition_can_entail_reference_to_the_other_term_while_leaving_one_essence
    (Person Kind : Type)
    (father son : Person)
    (bornOf refersTo opposed : Person → Person → Prop)
    (essence : Person → Kind)
    (birth : bornOf son father)
    (orientation : ¬ bornOf father son)
    (paternal : ∀ c f, bornOf c f → refersTo f c)
    (filial : ∀ c f, bornOf c f → refersTo c f)
    (relational : opposed father son)
    (unity : essence father = essence son)
    : (refersTo father son ∧ refersTo son father) ∧ ¬ (∀ p q, opposed p q → ¬ refersTo p q) ∧ ¬ (∀ p q, opposed p q → essence p ≠ essence q) := by
  have h := opposed_relations_of_birth_entail_mutual_reference_without_reversing_the_direction_of_birth Person father son bornOf refersTo birth orientation paternal filial
  exact ⟨h.1,fun law => law _ _ relational h.1.1,fun law => law _ _ relational unity⟩

end Aquinas.Prima
