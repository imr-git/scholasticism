import Scholasticism.Aquinas.MoralDelightValue
import Scholasticism.Aquinas.MoralAttainment
import Scholasticism.Aquinas.MoralConditions
import Scholasticism.Aquinas.PerceivingTheGoodAlreadyPossessed

namespace Aquinas.EnjoyingTheEndAndJudgingTheWill

/-- I-II.34.3 arg. 1, co., ad 1. Learning can be pleasant, while an
exercise of knowledge already attained supplies a different witness. -/
theorem joy_in_learning_and_joy_in_contemplating_a_known_truth_need_not_be_the_same_kind_of_change
    {A : Type} (pupil thinker : A) (contemplates known pleasant learns : A → Prop)
    (lesson : learns pupil ∧ pleasant pupil) (vision : contemplates thinker)
    (possession : known thinker) (joy : ∀ a, contemplates a → pleasant a)
    (novelty : ∀ a, learns a → ¬ known a) :
    (∃ a, learns a ∧ pleasant a) ∧ (∃ a, pleasant a ∧ ¬ learns a) ∧
      ¬ (∀ a, pleasant a → learns a) := by
  have counter := MoralDelightValue.delight_in_attained_knowledge_is_no_generation
    contemplates known pleasant learns thinker vision possession joy novelty
  exact ⟨⟨pupil,lesson⟩,⟨thinker,joy thinker vision,fun h => novelty thinker h possession⟩,counter⟩

/-- I-II.34.3 s.c., co. The beatified person's fulfillment includes
delight. The ultimate thing attained and the act by which it is
attained differ in their relation to creation. -/
theorem the_psalms_joy_in_beholding_god_can_belong_to_created_fulfillment
    {G P : Type} (god object attainment : G) (person : P)
    (created inheres : G → Prop) (happy possesses rests delights : P → Prop)
    (target : object = god) (uncreated : ¬ created god) (acquired : inheres attainment)
    (creaturely : ∀ g, inheres g → created g) (blessed : happy person)
    (vision : ∀ p, happy p → possesses p) (repose : ∀ p, possesses p → rests p)
    (joy : ∀ p, rests p → delights p) :
    (¬ created object ∧ created attainment ∧ object ≠ attainment) ∧ (happy person ∧ delights person) := by
  have ends := MoralAttainment.uncreated_object_created_attainment created inheres god object attainment
    target uncreated acquired creaturely
  have pleased := MoralConditions.delight_accompanies_happiness happy possesses rests delights
    person vision repose joy blessed
  exact ⟨ends,blessed,pleased⟩

/-- I-II.34.3 co., ad 2. A delight that belongs to the perfect
exercise of virtue need not be a second, independently added good. -/
theorem a_delight_that_accompanies_the_exercise_of_virtue_need_not_be_an_external_addition :
    ∃ (enjoyed virtuous independent : Bool → Prop),
      (∃ a, enjoyed a ∧ virtuous a ∧ ¬ independent a) ∧
      (∃ a, enjoyed a ∧ ¬ virtuous a) ∧ ¬ (∀ a, enjoyed a → independent a) := by
  refine ⟨fun _ => True,fun a => a = true,fun a => a = false,
    ⟨true,trivial,rfl,by decide⟩,⟨false,trivial,by decide⟩,?_⟩
  exact fun all => (by decide : true ≠ false) (all true trivial)

/-- I-II.34.3 arg. 3, ad 3. What distinguishes one particular
enjoyment is perfect rest in the best object. A shared genus alone
cannot distribute that qualification to every instance. -/
theorem perfect_rest_in_the_best_can_distinguish_one_delight_within_a_genus_containing_bad_pleasures
    {A : Type} (final lesser : A) (delight restInBest highest good : A → Prop)
    (summit : delight final ∧ restInBest final) (fault : delight lesser ∧ ¬ good lesser)
    (measure : ∀ a, restInBest a → highest a) (worthy : ∀ a, highest a → good a) :
    (∃ a, delight a ∧ highest a) ∧ ¬ (∀ a, delight a → highest a) ∧
      ¬ (∀ a, delight a → good a) := by
  exact ⟨⟨final,summit.1,measure final summit.2⟩,
    fun law => fault.2 (worthy lesser (law lesser fault.1)),fun law => fault.2 (law lesser fault.1)⟩

/-- I-II.34.4 s.c., co. One sensible pleasure can occur in people of
contrary character while their wills adhere to different ends.
Outward agreement alone leaves the end undetermined. -/
theorem two_people_at_the_same_meal_can_be_distinguished_by_the_end_in_which_the_will_rests
    {P : Type} (first second : P) (likesFood right seeksFitting : P → Prop)
    (taste : likesFood first ∧ likesFood second) (choice : seeksFitting first ∧ ¬ seeksFitting second)
    (criterion : ∀ p, right p ↔ seeksFitting p) :
    (right first ∧ ¬ right second) ∧ ¬ (∀ p, likesFood p → right p) := by
  have moral := And.intro ((criterion first).2 choice.1) (fun h => choice.2 ((criterion second).1 h))
  have common := MoralDelightValue.sensible_pleasure_does_not_discriminate_virtue
    likesFood right first second taste moral
  exact ⟨moral,common.2.2⟩

/-- I-II.34.4 arg. 1 and ad 1. Earlier in coming-to-be and prior as
the intended end can order the very same two items in reverse. -/
theorem earlier_in_pursuit_and_prior_as_an_end_can_order_desire_and_delight_in_reverse :
    ∃ (earlier governs : Bool → Bool → Prop), earlier false true ∧ governs true false ∧
      ¬ earlier true false ∧ ¬ governs false true := by
  exact ⟨fun x y => x = false ∧ y = true,fun x y => x = true ∧ y = false,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun h => (by decide : true ≠ false) h.1,
    fun h => (by decide : false ≠ true) h.1⟩

/-- I-II.34.4 arg. 2 and ad 2. A single rule of appraisal can yield
different judgments precisely because the persons rest in different objects. -/
theorem one_uniform_rule_of_rest_can_classify_two_wills_differently
    {P G : Type} (first second : P) (endOf : P → G) (trueGood : G → Prop)
    (goodWill : P → Prop) (ruleOfRest : ∀ p, goodWill p ↔ trueGood (endOf p))
    (worthy : trueGood (endOf first)) (misplaced : ¬ trueGood (endOf second)) :
    (goodWill first ∧ ¬ goodWill second) ∧ endOf first ≠ endOf second := by
  exact ⟨⟨(ruleOfRest first).2 worthy,fun h => misplaced ((ruleOfRest second).1 h)⟩,
    fun eq => misplaced (eq ▸ worthy)⟩

/-- I-II.34.4 arg. 3 and ad 3. Production of a pleasure by an act
and the dependence of the act's perfection on a fitting pleasure
have different middle terms. -/
theorem an_act_can_produce_its_delight_while_its_full_goodness_requires_a_fitting_delight
    {A : Type} (act joy : A) (produces completes : A → A → Prop)
    (fitting fullyGood : A → Prop) (operation : produces act joy) (repose : completes joy act)
    (asym : ∀ a b, produces a b → ¬ produces b a)
    (finality : ∀ p a, completes p a → fullyGood a → fitting p) :
    (act ≠ joy ∧ ¬ produces joy act) ∧ (¬ fitting joy → ¬ fullyGood act) := by
  have relations := PerceivingTheGoodAlreadyPossessed.an_operation_can_cause_delight_and_be_perfected_by_it_without_identity_or_reversed_causation
    act joy produces completes operation repose asym
  exact ⟨⟨relations.1,relations.2.2⟩,fun absent full => absent (finality joy act relations.2.1 full)⟩

/-- I-II.34.4 s.c. A statesman judging works by reference to an end
and using pleasures as a practical test need not take pleasure as the
ultimate end of politics. This is also the distinction in the Scriptum. -/
theorem consideration_of_pleasure_by_the_political_philosopher_leaves_open_its_status_as_the_ultimate_end :
    ∃ (standard ultimate : Bool → Prop), standard false ∧ ¬ ultimate false ∧ ultimate true ∧
      ¬ (∀ x, standard x → ultimate x) := by
  exact ⟨fun x => x = false,fun x => x = true,rfl,by decide,rfl,
    fun law => (by decide : false ≠ true) (law false rfl)⟩

/-- I-II.34.3 arg. 2, ad 2. A maximum restricted to human goods
need not be supreme without qualification. The exclusion of an
improvement to the absolute maximum uses the larger range. -/
theorem a_maximum_among_human_goods_and_the_absolute_maximum_impose_different_bounds
    {G : Type} (human : G → Prop) (better : G → G → Prop) (attainment divine : G)
    (relative : ∀ g, human g → ¬ better g attainment) (higher : better divine attainment)
    (absolute : ∀ g, ¬ better g divine) :
    ¬ human divine ∧ ¬ (∀ g, ¬ better g attainment) ∧
      (∀ candidate, ¬ better candidate divine) :=
  ⟨fun h => relative divine h higher, fun law => law divine higher, absolute⟩

/-- I-II.34.3 co. The ranking of fulfillments depends on their
objects when possession is already perfect. A superior human fulfillment
would then need a good surpassing the supreme good. The transfer of
ranks is explicit and does not apply to an imperfect enjoyment. -/
theorem no_human_fulfillment_can_surpass_perfect_fruition_under_a_rank_order_inherited_from_its_object
    {G A : Type} (god : G) (fruition : A) (objectOf : A → G)
    (human perfect pleasure : A → Prop) (surpasses : A → A → Prop) (betterGood : G → G → Prop)
    (attained : human fruition ∧ perfect fruition ∧ objectOf fruition = god)
    (delight : ∀ a, perfect a → objectOf a = god → pleasure a)
    (transfer : ∀ a b, human a → perfect b → surpasses a b → betterGood (objectOf a) (objectOf b))
    (supremacy : ∀ g, ¬ betterGood g god) :
    ∃ a, human a ∧ pleasure a ∧ (∀ b, human b → ¬ surpasses b a) := by
  refine ⟨fruition,attained.1,delight fruition attained.2.1 attained.2.2,?_⟩
  intro b eligible higher
  have comparison := transfer b fruition eligible attained.2.1 higher
  rw [attained.2.2] at comparison
  exact supremacy (objectOf b) comparison

end Aquinas.EnjoyingTheEndAndJudgingTheWill
