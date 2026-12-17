import Scholasticism.Aquinas.BeingAndGoodness
import Scholasticism.Aquinas.TheBuriedStoneAndTheTruthOfJudgment

namespace Aquinas.Prima

/-- ST I. 16.3, arg. 1 Where is each predicate found?. -/
theorem separate_primary_subjects_exclude_convertibility_if_the_primary_subject_exhausts_each_predicate
    (Kind : Type)
    (externalObject : Kind)
    (being trueItem inThought : Kind → Prop)
    (actual : being externalObject ∧ ¬ inThought externalObject)
    (restriction : ∀ x, trueItem x → inThought x)
    : ¬ (∀ x, being x ↔ trueItem x) := fun h => actual.2 (restriction _ ((h _).1 actual.1))

/-- ST I. 16.3, arg. 2 Can there be truth about what is not?. -/
theorem a_correct_negative_claim_has_a_nonexistent_subject_under_its_intended_description
    (Kind : Type)
    (missing : Kind)
    (realized correctlyDenied mentionedInTruth : Kind → Prop)
    (absent : ¬ realized missing)
    (denial : ∀ d, ¬ realized d → correctlyDenied d)
    (reference : ∀ d, correctlyDenied d → mentionedInTruth d)
    : mentionedInTruth missing ∧ ¬ (∀ d, mentionedInTruth d → realized d) := by
  have h := reference _ (denial _ absent)
  exact ⟨h,fun rule => absent (rule _ h)⟩

/-- ST I. 16.3, arg. 3 What must be grasped in order to grasp being?. -/
theorem an_alleged_priority_of_the_true_blocks_convertibility_only_with_an_extra_priority_rule
    (Kind : Type)
    (truth being : Kind)
    (presupposes prior convertible : Kind → Kind → Prop)
    (reading : presupposes being truth)
    (ordering : ∀ x y, presupposes x y → prior y x)
    (exclusion : ∀ x y, prior x y → ¬ convertible x y)
    : ¬ convertible truth being := exclusion _ _ (ordering _ _ reading)

/-- ST I. 16.3, s. c. Aristotle on the cause of derivative truths. -/
theorem aristotles_comparison_preserves_the_order_of_being_in_the_order_of_truth
    (Kind : Type)
    (cause effect : Kind)
    (priorBeing priorTruth : Kind → Kind → Prop)
    (order : priorBeing cause effect)
    (correspondence : ∀ x y, priorBeing x y ↔ priorTruth x y)
    : priorTruth cause effect ∧ ¬ (priorBeing cause effect ∧ ¬ priorTruth cause effect) := by
  have h := (correspondence _ _).1 order
  exact ⟨h,fun d => d.2 h⟩

/-- ST I. 16.3, co. One extension and three accounts. -/
theorem being_goodness_and_truth_can_apply_to_the_same_subject_through_different_relations
    (Kind : Type)
    (being knowable trueItem good perfect actual : Kind → Prop)
    (intelligibility : ∀ x, being x ↔ knowable x)
    (truth : ∀ x, trueItem x ↔ knowable x)
    (augustine : ∀ x, being x → good x)
    (desire : ∀ x, good x → perfect x)
    (act : ∀ x, perfect x → actual x)
    (existence : ∀ x, actual x → being x)
    : ∀ x, (being x ↔ trueItem x) ∧ (being x ↔ good x) := fun x => ⟨truth_and_being_are_convertible Kind being knowable trueItem intelligibility truth x,BeingAndGoodness.augustines_qualified_testimony_supplies_one_direction_of_convertibility being good perfect actual augustine desire act existence x⟩

/-- ST I. 16.3, co. In what sense can the soul be all things?. -/
theorem the_soul_can_receive_a_stones_form_without_containing_the_material_stone
    (Person Kind : Type)
    (soul stone : Person)
    (formOf : Person → Kind)
    (knows containsObject : Person → Person → Prop)
    (receivesForm : Person → Kind → Prop)
    (caseKnown : knows soul stone ∧ ¬ containsObject soul stone)
    (reception : ∀ p x, knows p x → receivesForm p (formOf x))
    : receivesForm soul (formOf stone) ∧ ¬ (∀ p x, knows p x → containsObject p x) := ⟨reception _ _ caseKnown.1,fun h => caseKnown.2 (h _ _ caseKnown.1)⟩

/-- ST I. 16.3, ad 1 A thing and what manifests it. -/
theorem manifesting_a_thing_and_being_the_thing_manifested_do_not_require_identity_of_bearers
    (Person Kind : Type)
    (stone : Person)
    (judgment : Kind)
    (being trueAsThing : Person → Prop)
    (manifests : Kind → Person → Prop)
    (correct : Kind → Prop)
    (existsStone : being stone)
    (convertible : ∀ x, being x ↔ trueAsThing x)
    (report : manifests judgment stone)
    (accuracy : ∀ j x, manifests j x → trueAsThing x → correct j)
    : trueAsThing stone ∧ manifests judgment stone ∧ correct judgment := by
  have h := (convertible _).1 existsStone
  exact ⟨h,report,accuracy _ _ report h⟩

/-- ST I. 16.3, ad 2 A true negation without a corresponding external thing. -/
theorem no_natural_number_precedes_zero_by_one_yet_that_denial_is_a_determinate_truth
    (n : Nat)
    : n + 1 ≠ 0 := Nat.succ_ne_zero n

/-- ST I. 16.3, ad 3 An implication of knowing and a further thought. -/
theorem knowing_a_being_need_not_include_considering_its_intelligibility_as_an_object
    (Kind : Type)
    (objectKnown : Kind)
    (graspsBeing intelligible considersTruth : Kind → Prop)
    (first : graspsBeing objectKnown ∧ ¬ considersTruth objectKnown)
    (follows : ∀ x, graspsBeing x → intelligible x)
    (concept : ∀ x, considersTruth x → graspsBeing x)
    : intelligible objectKnown ∧ (∀ x, considersTruth x → graspsBeing x) ∧ ¬ (∀ x, graspsBeing x → considersTruth x) := ⟨follows _ first.1,concept,fun h => first.2 (h _ first.1)⟩

/-- ST I. 16.4, arg. 1 Is goodness more universal?. -/
theorem truth_as_the_good_of_the_intellect_is_particular_within_the_order_of_desirability
    (Kind : Type)
    (intellectualGood generalGood : Kind)
    (fallsUnder priorInDesire : Kind → Kind → Prop)
    (species : fallsUnder intellectualGood generalGood)
    (universality : ∀ x y, fallsUnder x y → priorInDesire y x)
    : priorInDesire generalGood intellectualGood := universality _ _ species

/-- ST I. 16.4, arg. 2 A thing and an act of judgment. -/
theorem priority_of_existence_would_control_priority_of_account_only_if_the_two_orders_agreed
    (Kind : Type)
    (externalGood judgmentOfTruth : Kind)
    (priorInBeing priorInAccount : Kind → Kind → Prop)
    (external : priorInBeing externalGood judgmentOfTruth)
    (transfer : ∀ x y, priorInBeing x y → priorInAccount x y)
    : priorInAccount externalGood judgmentOfTruth := transfer _ _ external

/-- ST I. 16.4, arg. 3 Truth as a virtue. -/
theorem the_goodness_of_a_moral_virtue_establishes_the_goodness_of_truthfulness
    (Kind : Type)
    (truthfulness : Kind)
    (virtuousQuality goodQuality : Kind → Prop)
    (virtue : virtuousQuality truthfulness)
    (definitionOfVirtue : ∀ q, virtuousQuality q → goodQuality q)
    : goodQuality truthfulness := definitionOfVirtue _ virtue

/-- ST I. 16.4, s. c. The mathematician’s abstraction. -/
theorem a_mathematical_equality_can_be_proved_without_a_premise_about_what_anyone_seeks
    (x y : Nat)
    (desired : Nat → Prop)
    : x + y = y + x ∧ (desired (x + y) ↔ desired (y + x)) := by
  have h := Nat.add_comm x y
  exact ⟨h,h ▸ Iff.rfl⟩

/-- ST I. 16.4, co. Why truth is nearer to being. -/
theorem the_account_of_good_adds_perfection_to_the_being_already_considered_as_true
    (Kind : Type)
    (being truth good perfection : Kind)
    (directlyRegards requires : Kind → Kind → Prop)
    (truthCondition : directlyRegards truth being)
    (goodCondition : requires good perfection)
    (perfectionFirst : requires perfection being)
    (difference : ¬ requires truth perfection)
    : directlyRegards truth being ∧ (∃ c, requires good c ∧ requires c being ∧ ¬ requires truth c) := ⟨truthCondition,⟨perfection,goodCondition,perfectionFirst,difference⟩⟩

/-- ST I. 16.4, co. Why knowing precedes desiring. -/
theorem the_priority_of_cognition_to_appetite_orders_their_respective_objects
    (Kind : Type)
    (truth good cognition appetite : Kind)
    (correlates prior : Kind → Kind → Prop)
    (known : correlates truth cognition)
    (desired : correlates good appetite)
    (dependence : prior cognition appetite)
    (order : ∀ a c x y, correlates a x → correlates c y → prior x y → prior a c)
    : prior truth good := priority_of_truth_relative_to_appetite Kind truth good cognition appetite correlates prior known desired dependence order

/-- ST I. 16.4, ad 1 Seeking understanding and understanding the will. -/
theorem the_relative_orders_of_desirable_and_intelligible_objects_can_be_reversed
    (Kind : Type)
    (truth good : Kind)
    (priorAsDesirable priorAsIntelligible : Kind → Kind → Prop)
    (desire : priorAsDesirable good truth)
    (thought : priorAsIntelligible truth good)
    (asymmetric : ∀ x y, priorAsIntelligible x y → ¬ priorAsIntelligible y x)
    : priorAsDesirable good truth ∧ ¬ (∀ x y, priorAsDesirable x y → priorAsIntelligible x y) := ⟨desire,fun h => asymmetric _ _ thought (h _ _ desire)⟩

/-- ST I. 16.4, ad 2 Three stages in the order of concepts. -/
theorem direct_apprehension_reflection_on_knowledge_and_reflection_on_desire_have_ordered_positions
    (beingStage truthStage goodStage : Nat)
    (knowledge : beingStage < truthStage)
    (desire : truthStage < goodStage)
    : beingStage < goodStage ∧ ¬ goodStage < truthStage := ⟨Nat.lt_trans knowledge desire,Nat.lt_asymm desire⟩

/-- ST I. 16.4, ad 3 Three particular measures. -/
theorem distinguishing_truthfulness_truth_of_life_and_justice_prevents_a_moral_definition_from_swallowing_every_truth
    (Kind : Type)
    (speech life payment equality : Kind)
    (showsSelf fulfillsCalling paysDue trueInOwnOrder : Kind → Prop)
    (cases : showsSelf speech ∧ fulfillsCalling life ∧ paysDue payment)
    (math : trueInOwnOrder equality ∧ ¬ showsSelf equality)
    (selfRule : ∀ x, showsSelf x → trueInOwnOrder x)
    (lifeRule : ∀ x, fulfillsCalling x → trueInOwnOrder x)
    (lawRule : ∀ x, paysDue x → trueInOwnOrder x)
    : trueInOwnOrder speech ∧ trueInOwnOrder life ∧ trueInOwnOrder payment ∧ ¬ (∀ x, trueInOwnOrder x → showsSelf x) := ⟨selfRule _ cases.1,lifeRule _ cases.2.1,lawRule _ cases.2.2,fun h => math.2 (h _ math.1)⟩

end Aquinas.Prima
