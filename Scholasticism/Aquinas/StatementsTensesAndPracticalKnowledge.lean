import Scholasticism.Aquinas.ThePresenceOfContingentEvents

namespace Aquinas.Prima

/-- ST I. 14.14, arg. 1 Composition in knowing a proposition. -/
theorem a_compositional_requirement_on_the_knower_would_exclude_divine_knowledge_of_statements
    (Kind : Type)
    (god : Kind)
    (knowsStatements formsCompositions : Kind → Prop)
    (humanRouteGeneralized : ∀ x, knowsStatements x → formsCompositions x)
    (simplicity : ¬ formsCompositions god)
    : ¬ knowsStatements god := fun h => simplicity (humanRouteGeneralized _ h)

/-- ST I. 14.14, arg. 2 What sort of likeness is required?. -/
theorem the_objection_requires_a_representing_form_to_reproduce_the_composition_of_a_statement
    (Kind : Type)
    (god : Kind)
    (knowsStatements hasRepresentingForm hasCompositeForm : Kind → Prop)
    (representation : ∀ x, knowsStatements x → hasRepresentingForm x)
    (copyRule : ∀ x, hasRepresentingForm x → hasCompositeForm x)
    (simple : ¬ hasCompositeForm god)
    : ¬ knowsStatements god := fun h => simple (copyRule _ (representation _ h))

/-- ST I. 14.14, s. c. Thought and what is thought. -/
theorem the_psalmists_claim_about_human_thoughts_reaches_the_propositional_contents_they_include
    (Person Kind : Type)
    (thought : Person)
    (propositionContent : Kind)
    (isHumanThought knownThought : Person → Prop)
    (contains : Person → Kind → Prop)
    (knownContent : Kind → Prop)
    (instanceThought : isHumanThought thought ∧ contains thought propositionContent)
    (psalm : ∀ t, isHumanThought t → knownThought t)
    (content : ∀ t p, knownThought t → contains t p → knownContent p)
    : knownContent propositionContent := content _ _ (psalm _ instanceThought.1) instanceThought.2

/-- ST I. 14.14, co. From the power to formulate to its contents. -/
theorem knowledge_of_created_powers_reaches_a_statement_even_before_a_human_has_formed_it
    (Person Kind : Type)
    (p : Kind)
    (possibleStatement : Kind → Prop)
    (canForm : Person → Kind → Prop)
    (inPower known uttered : Kind → Prop)
    (formability : ∀ q, possibleStatement q → (∃ x, canForm x q))
    (capacity : ∀ x q, canForm x q → inPower q)
    (rangeRule : ∀ q, inPower q → known q)
    (unspoken : possibleStatement p ∧ ¬ uttered p)
    : known p ∧ ¬ uttered p := ⟨knowledge_of_all_formable_propositions Kind Person possibleStatement canForm inPower known formability capacity rangeRule p unspoken.1,unspoken.2⟩

/-- ST I. 14.14, co. How a human knows what belongs to a human. -/
theorem the_need_to_recombine_separately_grasped_concepts_belongs_to_a_limited_representation
    (Person Kind : Type)
    (human god : Person)
    (fact : Kind)
    (sufficientFor knowsImmediately : Person → Kind → Prop)
    (limited : ¬ sufficientFor human fact)
    (adequate : sufficientFor god fact)
    (access : ∀ x p, sufficientFor x p → knowsImmediately x p)
    : knowsImmediately god fact ∧ ¬ sufficientFor human fact := ⟨access _ _ adequate,limited⟩

/-- ST I. 14.14, ad 1 The hidden condition in the objection. -/
theorem knowledge_of_composed_content_is_excluded_only_if_it_must_have_a_composed_mode
    (Kind : Type)
    (propositionContent : Kind)
    (known knownCompositionally : Kind → Prop)
    (caseKnown : known propositionContent)
    (pure : ¬ knownCompositionally propositionContent)
    : ¬ (∀ p, known p → knownCompositionally p) := fun h => pure (h _ caseKnown)

/-- ST I. 14.14, ad 2 A likeness of what the proposition signifies. -/
theorem representation_of_the_reality_signified_can_reach_a_statement_without_copying_its_syntax
    (Person Kind : Type)
    (statement : Kind)
    (fact : Person)
    (signifies : Kind → Person → Prop)
    (represented : Person → Prop)
    (knownContent : Kind → Prop)
    (reference : signifies statement fact)
    (likeness : represented fact)
    (adequacy : ∀ p x, signifies p x → represented x → knownContent p)
    : ∃ x, signifies statement x ∧ represented x ∧ knownContent statement := ⟨fact,reference,likeness,adequacy _ _ reference likeness⟩

/-- ST I. 14.15, arg. 1 Does every relation to a creature vary with it?. -/
theorem the_objection_applies_the_rule_for_temporal_relative_titles_to_divine_knowledge
    (Kind : Type)
    (knowledge : Kind)
    (refersToChangingObject changesInItself : Kind → Prop)
    (relation : refersToChangingObject knowledge)
    (generalization : ∀ x, refersToChangingObject x → changesInItself x)
    : ∃ x, refersToChangingObject x ∧ changesInItself x := ⟨knowledge,relation,generalization _ relation⟩

/-- ST I. 14.15, arg. 2 Production and the extension of knowledge. -/
theorem the_inference_from_unproduced_possibles_to_new_knowledge_requires_ignorance_of_the_unproduced
    (Kind : Type)
    (candidate : Kind)
    (producible produced knowable known : Kind → Prop)
    (unmade : producible candidate ∧ ¬ produced candidate)
    (capacity : ∀ x, producible x → knowable x)
    (restriction : ∀ x, known x → produced x)
    : ∃ x, knowable x ∧ ¬ known x := ⟨candidate,capacity _ unmade.1,fun h => unmade.2 (restriction _ h)⟩

/-- ST I. 14.15, arg. 3 Christ will be born. -/
theorem factivity_makes_a_future_tensed_claim_about_the_nativity_cease_to_be_currently_known_as_true
    (Kind : Type)
    (before after : Kind)
    (futureBirth knownAsFuture : Kind → Prop)
    (times : knownAsFuture before ∧ ¬ futureBirth after)
    (factive : ∀ t, knownAsFuture t → futureBirth t)
    : knownAsFuture before ∧ ¬ knownAsFuture after := ⟨times.1,fun h => times.2 (factive _ h)⟩

/-- ST I. 14.15, s. c. The Father of lights. -/
theorem the_unchangeableness_of_the_giver_in_james_excludes_a_change_in_a_knowledge_identical_to_him
    (Kind : Type)
    (giver knowledge : Kind)
    (varies : Kind → Prop)
    (scripture : ¬ varies giver)
    (identification : knowledge = giver)
    : ¬ varies knowledge := immutability_of_divine_knowledge Kind knowledge giver varies identification scripture

/-- ST I. 14.15, co. Immutability through the identity established in article four. -/
theorem the_identity_of_divine_intellection_with_substance_transfers_invariability_to_knowledge
    (Kind : Type)
    (knowledge substance : Kind)
    (potentialTo : Kind → Kind → Prop)
    (varies : Kind → Prop)
    (difference : knowledge ≠ substance → potentialTo substance knowledge)
    (pure : ∀ f, ¬ potentialTo substance f)
    (immutability : ¬ varies substance)
    : knowledge = substance ∧ ¬ varies knowledge := by
  have same := the_divine_act_of_understanding_is_substance Kind knowledge substance potentialTo difference pure
  exact ⟨same,immutability_of_divine_knowledge Kind knowledge substance varies same immutability⟩

/-- ST I. 14.15, ad 1 Two grounds for different relative predications. -/
theorem change_of_an_exterior_correlative_does_not_force_change_in_an_immanent_act_or_representation
    (Person Kind : Type)
    (before after : Person)
    (exteriorRelation : Person → Prop)
    (intelligiblePresence : Person → Kind)
    (relation : ¬ exteriorRelation before ∧ exteriorRelation after)
    (stability : intelligiblePresence before = intelligiblePresence after)
    : intelligiblePresence before = intelligiblePresence after ∧ ¬ (∀ s t, intelligiblePresence s = intelligiblePresence t → (exteriorRelation s ↔ exteriorRelation t)) := ⟨stability,fun h => relation.1 ((h _ _ stability).2 relation.2)⟩

/-- ST I. 14.15, ad 2 What adding another created thing would change. -/
theorem the_unmade_possible_is_already_known_and_need_not_become_a_new_item_of_knowledge
    (Person Kind : Type)
    (possibleCase : Kind)
    (possible produced : Kind → Prop)
    (knownAt : Person → Kind → Prop)
    (capacity : possible possibleCase ∧ ¬ produced possibleCase)
    (eternity : ∀ t x, possible x → knownAt t x)
    : ¬ produced possibleCase ∧ ¬ (∃ s t, ¬ knownAt s possibleCase ∧ knownAt t possibleCase) := ⟨capacity.2,fun ⟨s,_,n,_⟩ => n (eternity _ _ capacity.1)⟩

/-- ST I. 14.15, ad 3 One event and several propositions. -/
theorem the_same_nativity_can_be_designated_by_tensed_expressions_whose_truth_conditions_differ
    (Person Kind : Type)
    (futureWords pastWords : Kind)
    (birth : Person)
    (designates : Kind → Person)
    (trueNow : Kind → Prop)
    (references : designates futureWords = birth ∧ designates pastWords = birth)
    (tenses : ¬ trueNow futureWords ∧ trueNow pastWords)
    : (futureWords ≠ pastWords ∧ designates futureWords = designates pastWords) ∧ ¬ (∀ p q, designates p = designates q → (trueNow p ↔ trueNow q)) := by
  have different : futureWords ≠ pastWords := fun h => tenses.1 (h ▸ tenses.2)
  have h := Lombard.earlier_and_later_tense_descriptions_can_designate_the_same_known_event futureWords pastWords birth designates references.1 references.2 different
  exact ⟨h,fun all => tenses.1 ((all _ _ h.2).2 tenses.2)⟩

/-- ST I. 14.15, ad 3 Socrates sits and rises. -/
theorem a_tensed_statement_changes_truth_value_while_the_truth_about_each_date_stays_fixed
    (Kind : Type)
    (sittingTime standingTime : Kind)
    (sits : Kind → Prop)
    (judgedSeatedAt : Kind → Kind → Prop)
    (change : sits sittingTime ∧ ¬ sits standingTime)
    (dated : ∀ s t, judgedSeatedAt s t ↔ sits t)
    : ∀ s, judgedSeatedAt s sittingTime ∧ ¬ judgedSeatedAt s standingTime := fun s => ⟨(dated _ _).2 change.1,fun h => change.2 ((dated _ _).1 h)⟩

/-- ST I. 14.16, arg. 1 Knowledge productive of creatures. -/
theorem the_objection_excludes_speculation_only_if_causality_applies_in_every_respect
    (Kind : Type)
    (divineKnowing : Kind)
    (causesItsObject speculative : Kind → Prop)
    (productive : causesItsObject divineKnowing)
    (exclusion : ∀ k, speculative k → ¬ causesItsObject k)
    : ¬ speculative divineKnowing := fun h => exclusion _ h productive

/-- ST I. 14.16, arg. 2 An accidental feature of our contemplation. -/
theorem the_objection_makes_abstraction_from_things_essential_to_speculation
    (Kind : Type)
    (divineKnowing : Kind)
    (speculative acquiredFromThings : Kind → Prop)
    (rule : ∀ k, speculative k → acquiredFromThings k)
    (independence : ¬ acquiredFromThings divineKnowing)
    : ¬ speculative divineKnowing := fun h => independence (rule _ h)

/-- ST I. 14.16, s. c. The worth of contemplative knowledge. -/
theorem the_dignity_of_contemplation_supplies_an_argument_for_its_divine_attribution
    (Kind : Type)
    (contemplation : Kind)
    (noblePerfection attributable possessedByGod : Kind → Prop)
    (worth : noblePerfection contemplation)
    (perfectionRule : ∀ k, noblePerfection k → attributable k)
    (divine : ∀ k, attributable k → possessedByGod k)
    : possessedByGod contemplation := divine _ (perfectionRule _ worth)

/-- ST I. 14.16, co. Three respects of speculative and practical knowledge. -/
theorem the_builders_house_can_be_speculative_by_mode_or_end_while_remaining_an_object_of_art
    (Person Kind : Type)
    (analyst builder : Person)
    (house : Kind)
    (producible : Kind → Prop)
    (studiesForTruth intendsConstruction : Person → Kind → Prop)
    (practicalByEnd : Person → Kind → Prop)
    (objectHouse : producible house)
    (intentions : studiesForTruth analyst house ∧ ¬ intendsConstruction analyst house ∧ intendsConstruction builder house)
    (criterion : ∀ p x, practicalByEnd p x ↔ intendsConstruction p x)
    : producible house ∧ studiesForTruth analyst house ∧ ¬ practicalByEnd analyst house ∧ practicalByEnd builder house := ⟨objectHouse,intentions.1,fun h => intentions.2.1 ((criterion _ _).1 h),(criterion _ _).2 intentions.2.2⟩

/-- ST I. 14.16, co. God, possible works and actual works. -/
theorem the_unproduced_possible_and_the_unproducible_divine_self_differ_as_objects_of_speculation
    (Kind : Type)
    (god possibleWork actualWork : Kind)
    (producible produced practicalEnd purelySpeculative : Kind → Prop)
    (restriction : ∀ x, practicalEnd x ↔ produced x)
    (beyond : ∀ x, ¬ producible x → purelySpeculative x)
    (effect : ∀ x, produced x → producible x)
    (self : ¬ producible god)
    (works : (producible possibleWork ∧ ¬ produced possibleWork) ∧ produced actualWork)
    : (purelySpeculative god ∧ ¬ practicalEnd god) ∧ ¬ practicalEnd possibleWork ∧ practicalEnd actualWork := by
  obtain ⟨possibleCase,selfCase⟩ := practical_knowledge_depends_on_a_productive_end Kind producible produced practicalEnd purelySpeculative restriction beyond effect
  exact ⟨selfCase _ self,possibleCase _ works.1.1 works.1.2,(restriction _).2 works.2⟩

/-- ST I. 14.16, co. The physician’s knowledge of disease. -/
theorem practical_knowledge_of_a_disorder_can_ground_its_treatment_without_producing_it
    (Kind : Type)
    (disease : Kind)
    (treated practicallyKnown producedByHealer : Kind → Prop)
    (medicine : treated disease ∧ ¬ producedByHealer disease)
    (practice : ∀ x, treated x → practicallyKnown x)
    : practicallyKnown disease ∧ ¬ (∀ x, practicallyKnown x → producedByHealer x) := ⟨practice _ medicine.1,fun h => medicine.2 (h _ (practice _ medicine.1))⟩

/-- ST I. 14.16, ad 1 Actual works and works in the divine power. -/
theorem actual_and_virtual_causality_do_not_make_god_a_product_of_his_knowledge
    (Kind : Type)
    (god possibleWork actualWork : Kind)
    (producible produced : Kind → Prop)
    (self : ¬ producible god)
    (work : producible possibleWork ∧ ¬ produced possibleWork)
    (actual : produced actualWork)
    (prerequisite : ∀ x, produced x → producible x)
    : ¬ produced god ∧ (producible possibleWork ∧ ¬ produced possibleWork) ∧ producible actualWork := ⟨fun h => self (prerequisite _ h),work,prerequisite _ actual⟩

/-- ST I. 14.16, ad 2 What follows from the human acquisition of knowledge. -/
theorem divine_speculation_gives_a_counterexample_to_abstraction_as_a_universal_definition
    (Kind : Type)
    (selfKnowledge : Kind)
    (speculative acquiredFromThings : Kind → Prop)
    (self : speculative selfKnowledge ∧ ¬ acquiredFromThings selfKnowledge)
    : ¬ (∀ k, speculative k → acquiredFromThings k) := fun h => self.2 (h _ self.1)

/-- ST I. 14.16, ad 3 Reply to the argument for speculative nobility. -/
theorem perfect_knowledge_of_a_producible_object_includes_how_it_can_be_made
    (Kind : Type)
    (work : Kind)
    (producible perfectlyKnown speculativeAccount knowsHowToProduce : Kind → Prop)
    (caseWork : producible work ∧ perfectlyKnown work)
    (form : ∀ x, perfectlyKnown x → speculativeAccount x)
    (practice : ∀ x, perfectlyKnown x → producible x → knowsHowToProduce x)
    : speculativeAccount work ∧ knowsHowToProduce work := ⟨form _ caseWork.2,practice _ caseWork.2 caseWork.1⟩

end Aquinas.Prima
