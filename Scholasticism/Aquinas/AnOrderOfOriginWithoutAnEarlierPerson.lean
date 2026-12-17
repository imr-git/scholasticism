import Scholasticism.Aquinas.CoevalOriginsAndTheLimitsOfCreatedComparisons

namespace Aquinas.Prima

/-- ST I. 42.3, arg. 1 General notion and particular notion. -/
theorem denying_that_natural_order_is_any_of_the_three_proposed_kinds_of_divine_reality_would_exclude_it
    (Kind : Type)
    (naturalOrder : Kind)
    (divine essence person particularNotion : Kind → Prop)
    (exhaustive : ∀ k, divine k → essence k ∨ person k ∨ particularNotion k)
    (exclusions : ¬ essence naturalOrder ∧ ¬ person naturalOrder ∧ ¬ particularNotion naturalOrder)
    : ¬ divine naturalOrder := fun h => (exhaustive _ h).elim exclusions.1 (fun d => d.elim exclusions.2.1 exclusions.2.2)

/-- ST I. 42.3, arg. 2 Does order require precedence. -/
theorem the_creeds_exclusion_of_before_and_after_would_rule_out_every_order_if_order_implied_a_prior_person
    (Person : Type)
    (ordered prior : Person → Person → Prop)
    (major : ∀ p q, ordered p q → prior p q ∨ prior q p)
    (creed : ∀ p q, ¬ prior p q)
    : ¬ (∃ p q, ordered p q) := by
  rintro ⟨p,q,h⟩
  exact (major _ _ h).elim (creed _ _) (creed _ _)

/-- ST I. 42.3, arg. 3 What the genitive modifies. -/
theorem an_undivided_nature_cannot_itself_provide_two_distinct_terms_to_be_ordered
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (ordered : Kind → Kind → Prop)
    (one : nature father = nature son)
    (distinction : ∀ a b, ordered a b → a ≠ b)
    : ¬ ordered (nature father) (nature son) ∧ ¬ ordered (nature son) (nature father) := ⟨fun h => distinction _ _ h one,fun h => distinction _ _ h one.symm⟩

/-- ST I. 42.3, arg. 4 Two names of one reality. -/
theorem interchangeability_under_every_description_would_make_order_of_nature_and_order_of_essence_equally_admissible
    (Kind : Type)
    (natureName essenceName : Kind)
    (referent : Kind → Kind)
    (fitsOrder : Kind → Prop)
    (same : referent natureName = referent essenceName)
    (substitution : ∀ x y, referent x = referent y → fitsOrder x → fitsOrder y)
    (rejected : ¬ fitsOrder essenceName)
    : ¬ fitsOrder natureName := fun h => rejected (substitution _ _ same h)

/-- ST I. 42.3, s. c. Order sufficient to avoid confusion. -/
theorem unconfused_personal_plurality_demands_an_order_if_an_unordered_plurality_would_be_confused
    (Person : Type)
    (father son : Person)
    (confused ordered : Person → Person → Prop)
    (persons : father ≠ son)
    (creed : ¬ confused father son)
    (rule : ∀ a b, a ≠ b → ¬ ordered a b → confused a b)
    : father ≠ son ∧ ordered father son := by
  classical
  exact ⟨persons,Classical.byContradiction (fun no => creed (rule _ _ persons no))⟩

/-- ST I. 42.3, co. The order relevant to the procession. -/
theorem an_asymmetric_order_of_reception_in_one_nature_does_not_order_the_persons_by_degrees_of_perfection
    (Person Kind : Type)
    (father son : Person)
    (receivesFrom : Person → Person → Prop)
    (degree : Person → Kind)
    (origin : receivesFrom son father)
    (underived : ¬ receivesFrom father son)
    (shared : degree son = degree father)
    : (∃ a b, receivesFrom a b ∧ ¬ receivesFrom b a) ∧ ¬ (∀ a b, receivesFrom a b → degree a ≠ degree b) := Lombard.asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin father son receivesFrom degree origin underived shared

/-- ST I. 42.3, ad 1 Signifying origin in common. -/
theorem the_general_account_of_origin_can_apply_to_both_birth_and_procession_without_becoming_a_third_private_property
    (Kind : Type)
    (birth procession : Kind)
    (naturalOrigin : Kind → Prop)
    (instances : naturalOrigin birth ∧ naturalOrigin procession)
    (distinct : birth ≠ procession)
    : (∃ x y, naturalOrigin x ∧ naturalOrigin y ∧ x ≠ y) ∧ ¬ (∀ x, naturalOrigin x → x = birth) := ⟨⟨birth,procession,instances.1,instances.2,distinct⟩,fun all => distinct (all _ instances.2).symm⟩

/-- ST I. 42.3, ad 2 The subject of a relation and the relation itself. -/
theorem coeval_created_causes_can_be_prior_as_things_even_when_their_two_relative_descriptions_are_mutually_dependent
    (Kind : Type)
    (cause effect causeTitle effectTitle : Kind)
    (asThingPrior coeval needsInDefinition beforeInThought : Kind → Kind → Prop)
    (things : asThingPrior cause effect ∧ coeval cause effect)
    (relatives : needsInDefinition causeTitle effectTitle ∧ needsInDefinition effectTitle causeTitle)
    (asymmetry : ∀ x y, beforeInThought x y → ¬ beforeInThought y x)
    : (asThingPrior cause effect ∧ coeval cause effect) ∧ ¬ (∀ x y, needsInDefinition x y → beforeInThought y x) := by
  refine ⟨things,?_⟩
  intro law
  exact asymmetry _ _ (law _ _ relatives.1) (law _ _ relatives.2)

/-- ST I. 42.3, ad 2 The two possible grounds of precedence. -/
theorem neither_one_common_nature_nor_the_mutual_definitions_of_the_subsisting_relatives_supply_a_prior_divine_person
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (usesInAccount prior : Person → Person → Prop)
    (one : nature father = nature son)
    (relative : usesInAccount father son ∧ usesInAccount son father)
    (grounds : ∀ p q, prior p q → nature p ≠ nature q ∨ ¬ usesInAccount p q ∨ ¬ usesInAccount q p)
    : ¬ prior father son ∧ ¬ prior son father := by
  constructor
  · intro h
    exact (grounds _ _ h).elim (fun d => d one) (fun j => j.elim (fun n => n relative.1) (fun n => n relative.2))
  · intro h
    exact (grounds _ _ h).elim (fun d => d one.symm) (fun j => j.elim (fun n => n relative.2) (fun n => n relative.1))

/-- ST I. 42.3, ad 3 An order among persons. -/
theorem ordering_the_personal_terms_of_natural_origin_does_not_order_the_identical_nature_of_those_terms
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (fromPerson personOrder : Person → Person → Prop)
    (natureOrder : Kind → Kind → Prop)
    (birth : fromPerson son father)
    (orderRule : ∀ p q, fromPerson p q → personOrder q p)
    (shared : nature son = nature father)
    (strict : ∀ k, ¬ natureOrder k k)
    : personOrder father son ∧ ¬ natureOrder (nature father) (nature son) := ⟨orderRule _ _ birth,fun h => strict _ (shared ▸ h)⟩

/-- ST I. 42.3, ad 4 What the name nature contributes. -/
theorem the_notation_of_a_principle_explains_a_preference_between_coreferential_names
    (Kind : Type)
    (natureWord essenceWord : Kind)
    (refers : Kind → Kind)
    (suggestsPrinciple explainsOrigin : Kind → Prop)
    (same : refers natureWord = refers essenceWord)
    (senses : suggestsPrinciple natureWord ∧ ¬ suggestsPrinciple essenceWord)
    (criterion : ∀ w, explainsOrigin w ↔ suggestsPrinciple w)
    : (explainsOrigin natureWord ∧ ¬ explainsOrigin essenceWord) ∧ ¬ (∀ x y, refers x = refers y → explainsOrigin x → explainsOrigin y) := by
  have good := (criterion _).2 senses.1
  have limit := fun h => senses.2 ((criterion _).1 h)
  exact ⟨⟨good,limit⟩,fun interchange => limit (interchange _ _ same good)⟩

end Aquinas.Prima
