import Scholasticism.Aquinas.TheScopeOfExemplaryAndCognitiveIdeas

namespace Aquinas.Prima

/-- ST I. 16.1, arg. 1 The stone no one sees. -/
theorem a_genuine_buried_stone_refutes_actual_observation_as_a_condition_of_genuineness
    (Kind Person : Type)
    (stone : Kind)
    (genuine : Kind → Prop)
    (sees couldSee : Person → Kind → Prop)
    (buried : genuine stone ∧ (∀ p, ¬ sees p stone))
    : ¬ (∀ x, genuine x → (∃ p, sees p x)) ∧ ((∀ p x, ¬ couldSee p x) → ¬ (∀ x, genuine x → (∃ p, couldSee p x))) := ⟨fun h => let ⟨p,v⟩ := h _ buried.1; buried.2 p v,fun absent h => let ⟨p,v⟩ := h _ buried.1; absent p _ v⟩

/-- ST I. 16.1, arg. 1 The next turn in Augustine’s dialogue. -/
theorem reasons_rejoinder_exposes_the_cost_of_identifying_every_existent_with_a_true_item
    (Kind : Type)
    (existsInWorld genuine falseInSameRespect : Kind → Prop)
    (proposal : ∀ x, existsInWorld x → genuine x)
    (exclusion : ∀ x, falseInSameRespect x → ¬ genuine x)
    : ¬ (∃ x, existsInWorld x ∧ falseInSameRespect x) := fun ⟨x,e,f⟩ => exclusion _ f (proposal _ e)

/-- ST I. 16.1, arg. 2 When different people judge opposites. -/
theorem two_conflicting_opinions_refute_the_unrestricted_truth_of_every_appearance
    (Person Kind : Type)
    (first second : Person)
    (claim denial : Kind)
    (appears : Person → Kind → Prop)
    (trueClaim : Kind → Prop)
    (reports : appears first claim ∧ appears second denial)
    (incompatible : trueClaim claim → ¬ trueClaim denial)
    : ¬ (∀ p q, appears p q → trueClaim q) := fun h => incompatible (h _ _ reports.1) (h _ _ reports.2)

/-- ST I. 16.1, arg. 3 Why the objector puts truth first in things. -/
theorem the_argument_from_causal_priority_needs_the_cause_to_bear_the_same_perfection
    (Kind : Type)
    (fact statement : Kind)
    (grounds trueItem : Kind → Kind → Prop)
    (priorAsTrue : Kind → Kind → Prop)
    (cause : grounds fact statement)
    (scopeRule : ∀ x y, grounds x y → trueItem x y)
    (stronger : ∀ x y, trueItem x y → priorAsTrue x y)
    : priorAsTrue fact statement := stronger _ _ (scopeRule _ _ cause)

/-- ST I. 16.1, s. c. Aristotle on what bears judgment. -/
theorem truth_in_the_sense_of_combining_or_separating_requires_a_subject_that_judges
    (Kind : Type)
    (externalObject : Kind)
    (judges truthOfJudgment : Kind → Prop)
    (subjectRule : ∀ x, truthOfJudgment x → judges x)
    (external : ¬ judges externalObject)
    : ¬ truthOfJudgment externalObject := fun h => external (subjectRule _ h)

/-- ST I. 16.1, co. The direction of appetite and cognition. -/
theorem a_desired_object_and_a_known_object_have_their_respective_termini_in_different_subjects
    (Kind : Type)
    (knower objectOfDesire : Kind)
    (endOfDesire endOfKnowledge : Kind)
    (goodAt trueAt : Kind → Prop)
    (desire : endOfDesire = objectOfDesire)
    (reception : endOfKnowledge = knower)
    (ends : goodAt endOfDesire ∧ trueAt endOfKnowledge)
    (distinction : knower ≠ objectOfDesire)
    : goodAt objectOfDesire ∧ trueAt knower ∧ endOfKnowledge ≠ endOfDesire := ⟨desire ▸ ends.1,reception ▸ ends.2,fun h => distinction (reception.symm.trans (h.trans desire))⟩

/-- ST I. 16.1, co. The house, the builder and the spectator. -/
theorem a_house_is_measured_by_the_builders_concept_even_when_a_spectator_also_knows_it
    (Person Kind : Type)
    (house : Person)
    (builder spectator : Kind)
    (originates conforms trueRelative observed : Person → Kind → Prop)
    (production : originates house builder)
    (measure : ∀ x i, originates x i → conforms x i → trueRelative x i)
    (attained : conforms house builder)
    (outsider : ¬ originates house spectator)
    (seen : observed house spectator)
    : trueRelative house builder ∧ observed house spectator ∧ ¬ originates house spectator := by
  have h := truth_of_a_work_through_its_principal_intellect Person Kind house builder spectator originates conforms trueRelative production measure attained outsider
  exact ⟨h.1,seen,h.2⟩

/-- ST I. 16.1, co. Augustine on the Word that shows its principle. -/
theorem manifesting_a_principle_and_exactly_resembling_it_have_distinguishable_conditions
    (Kind : Type)
    (word copyItem firstPrinciple : Kind)
    (resemblesExactly resembles showsAsItIs : Kind → Kind → Prop)
    (likeness : resemblesExactly word firstPrinciple)
    (disclosure : ∀ x y, resemblesExactly x y → showsAsItIs x y)
    (finite : resembles copyItem firstPrinciple ∧ ¬ resemblesExactly copyItem firstPrinciple)
    : showsAsItIs word firstPrinciple ∧ ¬ (∀ x, resembles x firstPrinciple → resemblesExactly x firstPrinciple) := ⟨disclosure _ _ likeness,fun h => finite.2 (h _ finite.1)⟩

/-- ST I. 16.1, co. Hilary on genuine wheat, fire, water and the Son. -/
theorem hilarys_natural_title_for_the_son_preserves_the_force_of_calling_him_true_god
    (Person : Type)
    (moses word : Person)
    (titled natural bestowed bornOfDivineNature genuinelyGod : Person → Prop)
    (names : titled moses ∧ titled word)
    (office : bestowed moses)
    (conferred : ∀ x, bestowed x → ¬ natural x)
    (generation : bornOfDivineNature word)
    (native : ∀ x, bornOfDivineNature x → natural x)
    (genuine : ∀ x, titled x → natural x → genuinelyGod x)
    : genuinelyGod word ∧ ¬ natural moses := by
  have h := the_conferred_title_of_moses_and_the_words_natural_title_have_different_grounds Person moses word titled natural bestowed bornOfDivineNature names office conferred generation native
  exact ⟨genuine _ h.2.1.1 h.2.1.2.1,h.1.2⟩

/-- ST I. 16.1, co. What the formulations have in common. -/
theorem conformity_to_a_measure_unites_distinct_accounts_of_rectitude_determinate_being_and_cognition
    (Kind : Type)
    (artifact judgment : Kind)
    (received required : Kind → Kind)
    (trueAsWork trueAsJudgment : Kind → Prop)
    (proper : received artifact = required artifact)
    (accuracy : received judgment = required judgment)
    (production : ∀ x, received x = required x → x = artifact → trueAsWork x)
    (knowledge : ∀ x, received x = required x → x = judgment → trueAsJudgment x)
    : trueAsWork artifact ∧ trueAsJudgment judgment := ⟨production _ proper rfl,knowledge _ accuracy rfl⟩

/-- ST I. 16.1, ad 1 Excluding an accidental relation from the definition. -/
theorem changing_a_human_observation_does_not_change_what_makes_an_unseen_stone_genuine
    (Kind : Type)
    (seenState unseenState : Kind)
    (naturalForm : Kind → Kind)
    (genuine observed : Kind → Prop)
    (fixed : naturalForm seenState = naturalForm unseenState)
    (criterion : ∀ x y, naturalForm x = naturalForm y → (genuine x ↔ genuine y))
    (observers : observed seenState ∧ ¬ observed unseenState)
    (stone : genuine seenState)
    : genuine unseenState ∧ ¬ (∀ x, genuine x → observed x) := by
  have hidden := (criterion _ _ fixed).1 stone
  exact ⟨hidden,fun h => observers.2 (h _ hidden)⟩

/-- ST I. 16.1, ad 2 An originating intellect supplies a common measure. -/
theorem one_divine_measure_can_decide_between_conflicting_human_estimates
    (Kind : Type)
    (firstEstimate secondEstimate divineMeasure : Kind)
    (disagreement : firstEstimate ≠ secondEstimate)
    : ¬ (firstEstimate = divineMeasure ∧ secondEstimate = divineMeasure) := fun h => disagreement (h.1.trans h.2.symm)

/-- ST I. 16.1, ad 3 Medicine, health and the being of the thing. -/
theorem a_medicines_causal_power_does_not_require_it_to_possess_health_as_an_animal_does
    (Kind : Type)
    (medicine animal fact judgment : Kind)
    (producesHealth groundsJudgment : Kind → Kind → Prop)
    (healthy subjectOfTrueJudgment : Kind → Prop)
    (therapy : producesHealth medicine animal ∧ healthy animal ∧ ¬ healthy medicine)
    (account : groundsJudgment fact judgment ∧ subjectOfTrueJudgment judgment ∧ ¬ subjectOfTrueJudgment fact)
    : ¬ (∀ x y, producesHealth x y → healthy y → healthy x) ∧ ¬ (∀ x y, groundsJudgment x y → subjectOfTrueJudgment y → subjectOfTrueJudgment x) := ⟨fun h => therapy.2.2 (h _ _ therapy.1 therapy.2.1),fun h => account.2.2 (h _ _ account.1 account.2.1)⟩

/-- ST I. 16.2, arg. 1 A proper sensible and a quiddity. -/
theorem proper_sensation_and_simple_apprehension_supply_counterexamples_under_the_broader_use_of_true
    (Kind : Type)
    (seeing apprehending : Kind)
    (properLikeness accurate combines : Kind → Prop)
    (objects : properLikeness seeing ∧ properLikeness apprehending)
    (simple : ¬ combines seeing ∧ ¬ combines apprehending)
    (broad : ∀ x, properLikeness x → accurate x)
    : (accurate seeing ∧ ¬ combines seeing) ∧ accurate apprehending ∧ ¬ combines apprehending := ⟨⟨broad _ objects.1,simple.1⟩,broad _ objects.2,simple.2⟩

/-- ST I. 16.2, arg. 2 What can agree with a thing?. -/
theorem bare_correspondence_can_hold_before_any_predication_is_made
    (Kind : Type)
    (simpleAct : Kind)
    (represented actual : Kind → Kind)
    (combines broadlyTrue : Kind → Prop)
    (agreement : represented simpleAct = actual simpleAct)
    (bare : ¬ combines simpleAct)
    (proposed : ∀ x, represented x = actual x → broadlyTrue x)
    : ¬ (∀ x, broadlyTrue x → combines x) := fun h => bare (h _ (proposed _ agreement))

/-- ST I. 16.2, arg. 2 Isaac’s two questions. -/
theorem isaacs_distinction_between_what_is_so_and_how_an_assertion_is_confirmed_leaves_room_for_unexamined_truth
    (Kind : Type)
    (claim : Kind)
    (represented actual : Kind → Kind)
    (senseGround intellectualGround confirmed : Kind → Prop)
    (accuracy : represented claim = actual claim)
    (noProof : ¬ senseGround claim ∧ ¬ intellectualGround claim)
    (examination : ∀ x, confirmed x ↔ senseGround x ∨ intellectualGround x)
    : represented claim = actual claim ∧ ¬ confirmed claim := ⟨accuracy,fun h => ((examination _).1 h).elim noProof.1 noProof.2⟩

/-- ST I. 16.2, s. c. The scope of the contrary authority. -/
theorem a_simple_apprehension_lacks_truth_in_the_specific_sense_requiring_a_composite_judgment
    (Kind : Type)
    (insight : Kind)
    (exactLikeness combines assertsTruth : Kind → Prop)
    (simple : exactLikeness insight ∧ ¬ combines insight)
    (restricted : ∀ x, assertsTruth x → combines x)
    : exactLikeness insight ∧ ¬ assertsTruth insight := ⟨simple.1,fun h => simple.2 (restricted _ h)⟩

/-- ST I. 16.2, co. Possessing a likeness and knowing its agreement. -/
theorem the_eye_can_receive_a_likeness_while_the_intellect_can_recognize_its_own_conformity
    (Kind : Type)
    (judger eye : Kind)
    (composes compares recognizes hasLikeness : Kind → Prop)
    (affirmation : composes judger)
    (comparison : ∀ x, composes x → compares x)
    (recognition : ∀ x, recognizes x ↔ compares x)
    (sensory : ¬ compares eye)
    (formReceived : hasLikeness eye)
    : recognizes judger ∧ hasLikeness eye ∧ ¬ recognizes eye := by
  have h := judgment_can_recognize_its_conformity Kind judger eye composes compares recognizes affirmation comparison recognition sensory
  exact ⟨h.1,formReceived,h.2⟩

/-- ST I. 16.2, co. How a sentence applies or removes a form. -/
theorem true_affirmation_and_true_denial_require_opposite_conditions_on_the_same_predicate
    (Person Kind : Type)
    (subject : Person)
    (feature : Kind)
    (holds correctAffirmation correctDenial : Person → Kind → Prop)
    (affirmation : ∀ x f, correctAffirmation x f ↔ holds x f)
    (denial : ∀ x f, correctDenial x f ↔ ¬ holds x f)
    : ¬ (correctAffirmation subject feature ∧ correctDenial subject feature) := fun h => (denial _ _).1 h.2 ((affirmation _ _).1 h.1)

end Aquinas.Prima
