import Scholasticism.Aquinas.CountingSubsistentRelationsWithoutDividingTheDivinity

namespace Aquinas.Prima

/-- ST I. 30.2, arg. 1 The step from four relations to four persons. -/
theorem four_relations_would_require_four_personal_bearers_on_an_injective_assignment
    (Kind Person : Type)
    (paternity filiation spiration procession : Kind)
    (bearer : Kind → Person)
    (personal : Person → Prop)
    (four : (paternity ≠ filiation ∧ paternity ≠ spiration ∧ paternity ≠ procession) ∧ (filiation ≠ spiration ∧ filiation ≠ procession ∧ spiration ≠ procession))
    (assignment : ∀ r, personal (bearer r))
    (injectivity : ∀ r s, bearer r = bearer s → r = s)
    : (personal (bearer paternity) ∧ personal (bearer filiation) ∧ personal (bearer spiration) ∧ personal (bearer procession)) ∧ ((bearer paternity ≠ bearer filiation ∧ bearer paternity ≠ bearer spiration ∧ bearer paternity ≠ bearer procession) ∧ (bearer filiation ≠ bearer spiration ∧ bearer filiation ≠ bearer procession ∧ bearer spiration ≠ bearer procession)) := by
  have transfer (r s : Kind) (d : r ≠ s) : bearer r ≠ bearer s := fun h => d (injectivity r s h)
  exact ⟨⟨assignment _,assignment _,assignment _,assignment _⟩,⟨transfer _ _ four.1.1,transfer _ _ four.1.2.1,transfer _ _ four.1.2.2⟩,transfer _ _ four.2.1,transfer _ _ four.2.2.1,transfer _ _ four.2.2.2⟩

/-- ST I. 30.2, arg. 2 Is the Word an additional person besides the Son. -/
theorem a_person_for_each_distinct_description_of_origin_would_split_word_from_son
    (Kind Person : Type)
    (intellect natureMode : Kind)
    (termOf : Kind → Person)
    (differentDescriptions : intellect ≠ natureMode)
    (indexByMode : ∀ a c, termOf a = termOf c → a = c)
    : termOf intellect ≠ termOf natureMode := fun e => differentDescriptions (indexByMode _ _ e)

/-- ST I. 30.2, arg. 3 The inference from divine excellence. -/
theorem passing_every_finite_bound_on_personal_modes_requires_an_unbounded_rule_from_excellence_to_number
    (Kind : Type)
    (atGrade : Nat → Kind)
    (personalMode : Kind → Prop)
    (rank : Kind → Nat)
    (transfer : ∀ n, personalMode (atGrade n) ∧ n ≤ rank (atGrade n))
    : ¬ (∃ ceiling, ∀ x, personalMode x → rank x ≤ ceiling) := by
  rintro ⟨bound,h⟩
  have atNext := transfer (bound+1)
  have limited := h _ atNext.1
  omega

/-- ST I. 30.2, arg. 4 Does infinite goodness propagate a further person. -/
theorem the_proposed_regress_requires_fresh_personal_productions_after_every_recipient_of_goodness
    (Kind : Type)
    (atStep : Nat → Kind)
    (rank : Kind → Nat)
    (endless : Nat → Prop)
    (start : endless 1)
    (nextStep : ∀ n, endless n → endless (n+1))
    (fresh : ∀ n, endless n → n ≤ rank (atStep n))
    : ¬ (∃ bound, ∀ p, rank p ≤ bound) := by
  rintro ⟨bound,h⟩
  exact a_repeated_successor_rule_is_the_premise_needed_to_turn_two_processions_into_an_unbounded_series endless bound start nextStep (fun n e => Nat.le_trans (fresh n e) (h _))

/-- ST I. 30.2, arg. 5 A finite count and the immeasurability of its subjects. -/
theorem a_determinate_count_of_the_persons_would_violate_immensity_if_counting_measured_each_persons_magnitude
    (Kind : Type)
    (father : Kind)
    (counted finiteMagnitude : Kind → Prop)
    (definiteCount : Prop)
    (witness : counted father ∧ ¬ finiteMagnitude father)
    (measure : definiteCount → (∀ p, counted p → finiteMagnitude p))
    : ¬ definiteCount := fun d => witness.2 (measure d _ witness.1)

/-- ST I. 30.2, s. c. The three witnesses in the received Latin. -/
theorem the_three_heavenly_witnesses_give_an_exact_personal_count_only_on_an_exhaustive_reading
    (Kind : Type)
    (father word spirit : Kind)
    (witness personal : Kind → Prop)
    (list : ∀ x, witness x ↔ x = father ∨ x = word ∨ x = spirit)
    (exhaustive : ∀ x, personal x → witness x)
    (persons : personal father ∧ personal word ∧ personal spirit)
    (distinction : father ≠ word ∧ father ≠ spirit ∧ word ≠ spirit)
    : (personal father ∧ personal word ∧ personal spirit ∧ father ≠ word ∧ father ≠ spirit ∧ word ≠ spirit) ∧ ¬ (∃ x, personal x ∧ x ≠ father ∧ x ≠ word ∧ x ≠ spirit) := by
  refine ⟨⟨persons.1,persons.2.1,persons.2.2,distinction⟩,?_⟩
  rintro ⟨x,p,nf,nw,ns⟩
  exact ((list x).mp (exhaustive x p)).elim nf (fun h => h.elim nw ns)


/-- ST I. 30.2, co. The step fixing the direction of the second origin. -/
theorem the_order_word_before_love_excludes_passive_procession_as_the_relation_of_father_or_son
    (Person Kind : Type)
    (father son : Person)
    (wordOrigin loveOrigin : Kind)
    (precedes : Kind → Kind → Prop)
    (passive active : Person → Prop)
    (priority : precedes wordOrigin loveOrigin)
    (asymmetry : ∀ p q, precedes p q → ¬ precedes q p)
    (reversal : passive father ∨ passive son → precedes loveOrigin wordOrigin)
    (candidates : (passive father ∨ active father) ∧ (passive son ∨ active son))
    : (¬ passive father ∧ ¬ passive son) ∧ (active father ∧ active son) := by
  have r := asymmetry _ _ priority
  have nf : ¬ passive father := fun h => r (reversal (Or.inl h))
  have ns : ¬ passive son := fun h => r (reversal (Or.inr h))
  exact ⟨⟨nf,ns⟩,candidates.1.resolve_left nf,candidates.2.resolve_left ns⟩

/-- ST I. 30.2, co. Counting the bearers after their roles are known. -/
theorem the_exhaustion_by_four_relations_with_common_spiration_leaves_no_fourth_person
    (Kind : Type)
    (father son spirit : Kind)
    (personal paternal filial active passive : Kind → Prop)
    (coverage : ∀ p, personal p → paternal p ∨ filial p ∨ active p ∨ passive p)
    (first : ∀ p, paternal p → p = father)
    (second : ∀ p, filial p → p = son)
    (common : ∀ p, active p → p = father ∨ p = son)
    (finalRole : ∀ p, passive p → p = spirit)
    (actual : personal father ∧ personal son ∧ personal spirit)
    (distinct : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    : (∀ p, personal p ↔ p = father ∨ p = son ∨ p = spirit) ∧ (father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) := by
  have h := three_persons_from_the_opposed_origins Kind father son spirit personal paternal filial active passive coverage first second common finalRole actual distinct
  refine ⟨?_,h.2.1⟩
  intro p
  refine ⟨h.2.2 p,?_⟩
  rintro (rfl|rfl|rfl)
  · exact h.1.1
  · exact h.1.2.1
  · exact h.1.2.2

/-- ST I. 30.2, ad 1 A relation shared by Father and Son. -/
theorem common_spiration_differs_from_the_two_private_properties_without_constituting_a_fourth_person
    (Person Kind : Type)
    (father son : Person)
    (spiration paternity filiation : Kind)
    (bears : Person → Kind → Prop)
    (constitutive : Kind → Prop)
    (fatherSpirates : bears father spiration)
    (sonSpirates : bears son spiration)
    (noPaternity : ¬ bears son paternity)
    (noFiliation : ¬ bears father filiation)
    (persons : father ≠ son)
    (privateProperty : ∀ r p q, constitutive r → bears p r → bears q r → p = q)
    : (spiration ≠ paternity ∧ spiration ≠ filiation) ∧ ¬ constitutive spiration := ⟨Lombard.common_spiration_excludes_two_private_notions father son spiration paternity filiation bears fatherSpirates sonSpirates noPaternity noFiliation,fun h => persons (privateProperty _ _ _ h fatherSpirates sonSpirates)⟩

/-- ST I. 30.2, ad 2 Why Word names the Son and Love another person. -/
theorem the_origin_of_the_word_counts_as_generation_while_loves_mode_does_not
    (Kind : Type)
    (word love : Kind)
    (livingFrom likeness sameNature asInclination generated : Kind → Prop)
    (life : livingFrom word)
    (expression : likeness word)
    (nature : sameNature word)
    (sufficient : ∀ x, livingFrom x → likeness x → sameNature x → generated x)
    (loving : asInclination love)
    (modes : ∀ x, asInclination x → ¬ likeness x)
    (necessary : ∀ x, generated x → likeness x)
    : (generated word ∧ ¬ generated love) ∧ word ≠ love := by
  have g := the_word_proceeds_by_generation Kind word livingFrom likeness sameNature generated life expression nature sufficient
  have n := procession_of_love_is_not_generation Kind love likeness asInclination generated loving modes necessary
  exact ⟨⟨g,n⟩,fun h => n (h ▸ g)⟩

/-- ST I. 30.2, ad 3 Humans, angels and the simple divine operation. -/
theorem angelic_simplicity_blocks_a_uniform_increase_in_distinct_internal_powers_with_perfection
    (Kind : Type)
    (angel human imagination sensation : Kind)
    (morePerfect hasPower : Kind → Kind → Prop)
    (hierarchy : morePerfect angel human)
    (humanPowers : hasPower human imagination ∧ hasPower human sensation)
    (angelic : ¬ hasPower angel imagination ∧ ¬ hasPower angel sensation)
    : (∃ p, hasPower human p ∧ ¬ hasPower angel p) ∧ ¬ (∀ a b p, morePerfect a b → hasPower b p → hasPower a p) := ⟨⟨imagination,humanPowers.1,angelic.1⟩,fun h => angelic.2 (h _ _ _ hierarchy humanPowers.2)⟩

/-- ST I. 30.2, ad 4 Goodness received and goodness communicated. -/
theorem one_goodness_can_be_communicated_and_received_without_assigning_to_every_recipient_the_role_of_origin
    (Person Kind : Type)
    (father spirit : Person)
    (goodness : Person → Kind)
    (proceedsAsLove originates : Person → Prop)
    (common : goodness father = goodness spirit)
    (orderOfGiving : originates father ∧ proceedsAsLove spirit)
    (opposition : ∀ p, proceedsAsLove p → ¬ originates p)
    : ¬ originates spirit ∧ ¬ (∀ p q, goodness p = goodness q → originates p → originates q) := by
  have n := opposition _ orderOfGiving.2
  exact ⟨n,fun r => n (r _ _ common orderOfGiving.1)⟩

/-- ST I. 30.2, ad 5 Counting units and measuring greatness. -/
theorem enumeration_of_persons_can_coexist_with_equal_divine_magnitude_in_each
    (Person Kind : Type)
    (father son : Person)
    (position : Person → Nat)
    (greatness : Person → Kind)
    (numerical : position father ≠ position son)
    (equality : greatness father = greatness son)
    : (∃ p q, position p ≠ position q ∧ greatness p = greatness q) ∧ ¬ (∀ p q, position p ≠ position q → greatness p ≠ greatness q) := ⟨⟨father,son,numerical,equality⟩,fun r => r _ _ numerical equality⟩

end Aquinas.Prima
