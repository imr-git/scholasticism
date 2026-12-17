import Scholasticism.Aquinas.TheCommonSourceOfLightAndTheChoiceOfAListener

namespace Aquinas.Prima

/-- ST I. 108.1, arg. 1 The one ruler in Aristotle. -/
theorem the_best_order_under_one_ruler_does_not_require_every_city_to_observe_the_same_law
    (City Person Law : Type)
    (first second : City)
    (prince : Person)
    (ruler : City → Person)
    (statute : City → Law)
    (government : ruler first = prince ∧ ruler second = prince)
    (different : statute first ≠ statute second)
    : ruler first = ruler second ∧ first ≠ second ∧ ¬ (∀ a b, ruler a = ruler b → statute a = statute b) := by
  have same := government.1.trans government.2.symm
  exact ⟨same,fun e => different (congrArg statute e),fun all => different (all _ _ same)⟩

/-- ST I. 108.1, arg. 2 Order, knowledge and activity. -/
theorem sharing_the_object_of_knowledge_and_the_rule_of_action_does_not_settle_how_different_knowers_receive_that_rule
    (Intellect End Mode : Type)
    (higher lower : Intellect)
    (object rule : Intellect → End)
    (manner : Intellect → Mode)
    (common : object higher = object lower ∧ rule higher = rule lower)
    (grades : manner higher ≠ manner lower)
    : (object higher = object lower ∧ rule higher = rule lower) ∧ ¬ (∀ a b, object a = object b → rule a = rule b → manner a = manner b) := by
  exact ⟨common,fun all => grades (all _ _ common.1 common.2)⟩

/-- ST I. 108.1, arg. 3 Transfer between classes of rational beings. -/
theorem one_human_way_of_understanding_does_not_fix_the_number_of_modes_proper_to_angelic_intellects
    (Subject Mode : Type)
    (first second : Subject)
    (human angel : Subject → Prop)
    (method : Subject → Mode)
    (humanKind : ∀ a b, human a → human b → method a = method b)
    (spirits : angel first ∧ angel second)
    (individual : method first ≠ method second)
    : (∀ a b, human a → human b → method a = method b) ∧ ¬ (∀ a b, angel a → angel b → method a = method b) := by
  exact ⟨humanKind,fun all => individual (all _ _ spirits.1 spirits.2)⟩

/-- ST I. 108.1, s. c. The three ranks of arrangements. -/
theorem three_distinct_angelic_arrangements_can_each_be_inhabited_while_every_angel_remains_under_one_divine_ruler
    (Angel Grade : Type)
    (upper middle lower : Angel)
    (rank : Angel → Grade)
    (separate : rank upper ≠ rank middle ∧ rank upper ≠ rank lower ∧ rank middle ≠ rank lower)
    : (upper ≠ middle ∧ upper ≠ lower ∧ middle ≠ lower) ∧ ¬ (∃ g, ∀ a, rank a = g) := by
  refine ⟨⟨fun e => separate.1 (congrArg rank e),fun e => separate.2.1 (congrArg rank e),fun e => separate.2.2 (congrArg rank e)⟩,?_⟩
  intro ⟨g,h⟩
  exact separate.1 ((h upper).trans (h middle).symm)

/-- ST I. 108.1, co. One ruler, two kinds of subject. -/
theorem human_symbolic_reception_and_angelic_intellectual_reception_can_belong_to_one_government_without_being_the_same_mode
    (People Principle : Type)
    (humans angels : People)
    (god : Principle)
    (ruler mode : People → Principle)
    (humanRuler : ruler humans = god)
    (angelRuler : ruler angels = god)
    (distinction : mode humans ≠ mode angels)
    : (ruler humans = ruler angels ∧ humans ≠ angels) ∧ ¬ (∀ a b, ruler a = ruler b → mode a = mode b) := by
  have h := one_prince_can_govern_by_more_than_one_mode People Principle humans angels ruler mode god humanRuler angelRuler distinction
  exact ⟨h,fun all => distinction (all _ _ h.1)⟩

/-- ST I. 108.1, co. Why Augustine counts two cities. -/
theorem augustines_two_cities_group_angels_and_humans_by_their_end_so_that_difference_of_nature_does_not_double_the_number_of_cities
    (Being Kind City : Type)
    (faithfulHuman faithfulAngel fallen : Being)
    (nature : Being → Kind)
    (city : Being → City)
    (adheres : Being → Prop)
    (natureKinds : nature faithfulHuman ≠ nature faithfulAngel ∧ nature fallen = nature faithfulAngel)
    (loves : adheres faithfulHuman ∧ adheres faithfulAngel ∧ ¬ adheres fallen)
    (allegiance : ∀ a b, city a = city b ↔ (adheres a ↔ adheres b))
    : (city faithfulHuman = city faithfulAngel ∧ nature faithfulHuman ≠ nature faithfulAngel) ∧ (nature fallen = nature faithfulAngel ∧ city fallen ≠ city faithfulAngel) := by
  refine ⟨⟨(allegiance _ _).mpr ⟨fun _ => loves.2.1,fun _ => loves.1⟩,natureKinds.1⟩,natureKinds.2,?_⟩
  intro h
  exact loves.2.2 (((allegiance _ _).mp h).mpr loves.2.1)

/-- ST I. 108.1, co. Three considerations of one effect. -/
theorem three_orders_of_explanation_can_concern_a_single_effect_through_the_first_cause_a_common_created_cause_and_the_particular_agent
    (Cause Effect : Type)
    (first common proper : Cause)
    (event : Effect)
    (accountsFor : Cause → Effect → Prop)
    (causes : accountsFor first event ∧ accountsFor common event ∧ accountsFor proper event)
    (levels : first ≠ common ∧ first ≠ proper ∧ common ≠ proper)
    : (∃ e, accountsFor first e ∧ accountsFor common e ∧ accountsFor proper e) ∧ ¬ (∀ a b e, accountsFor a e → accountsFor b e → a = b) := by
  exact ⟨⟨event,causes⟩,fun all => levels.1 (all _ _ _ causes.1 causes.2.1)⟩

/-- ST I. 108.1, co. The contested supercelestial hierarchy. -/
theorem an_order_of_personal_origin_is_compatible_with_equality_of_nature_and_the_absence_of_hierarchical_illumination_among_the_divine_persons
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (fromPerson birthOrder : Person → Person → Prop)
    (priority : Kind → Kind → Prop)
    (needsLight : Person → Prop)
    (origin : fromPerson son father)
    (orders : ∀ a b, fromPerson a b → birthOrder b a)
    (common : nature son = nature father)
    (strict : ∀ k, ¬ priority k k)
    (perfection : ¬ needsLight son)
    : (birthOrder father son ∧ ¬ priority (nature father) (nature son)) ∧ ¬ (∀ a b, birthOrder a b → needsLight b) := by
  have h := ordering_the_personal_terms_of_natural_origin_does_not_order_the_identical_nature_of_those_terms Person Kind father son nature fromPerson birthOrder priority origin orders common strict
  exact ⟨h,fun all => perfection (all _ _ h.1)⟩

/-- ST I. 108.1, ad 1 Unity on the side of the prince. -/
theorem one_commander_can_account_for_the_best_unity_of_an_army_without_erasing_the_distinct_assignments_of_its_officers
    (Officer Task : Type)
    (first second : Officer)
    (commander : Officer → Officer)
    (task : Officer → Task)
    (unity : commander first = commander second)
    (works : task first ≠ task second)
    : (commander first = commander second ∧ first ≠ second) ∧ ¬ (∀ x y, commander x = commander y → task x = task y) := by
  exact ⟨⟨unity,fun e => works (congrArg task e)⟩,fun all => works (all _ _ unity)⟩

/-- ST I. 108.1, ad 2 One known object and many effects. -/
theorem the_common_vision_of_god_and_unequal_knowledge_of_his_works_support_different_classes_of_knowers
    (Angel Object : Type)
    (higher lower : Angel)
    (god work : Object)
    (sees : Angel → Object → Prop)
    (vision : ∀ a, sees a god)
    (detail : sees higher work ∧ ¬ sees lower work)
    : (sees higher god ∧ sees lower god) ∧ work ≠ god ∧ higher ≠ lower := by
  exact ⟨⟨vision _,vision _⟩,fun e => detail.2 (e ▸ vision lower),fun e => detail.2 (e ▸ detail.1)⟩

/-- ST I. 108.1, ad 3 The reach of the human analogy. -/
theorem a_common_species_can_explain_uniform_connatural_reception_among_humans_without_requiring_it_of_angels
    (Knower Kind Mode : Type)
    (first second : Knower)
    (species : Knower → Kind)
    (reception : Knower → Mode)
    (natural : ∀ a b, species a = species b → reception a = reception b)
    (varied : reception first ≠ reception second)
    : species first ≠ species second ∧ ¬ (∀ a b, reception a = reception b) := by
  exact ⟨fun e => varied (natural _ _ e),fun all => varied (all _ _)⟩

end Aquinas.Prima
