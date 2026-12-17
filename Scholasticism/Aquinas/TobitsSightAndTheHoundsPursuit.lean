import Scholasticism.Aquinas.MoralDelight
import Scholasticism.Aquinas.VitalPowers

namespace Aquinas.TobitsSightAndTheHoundsPursuit

/-- I-II.31.6 arg. 1, ad 1. Tobit's loss of a joy proper to sight does
not remove pleasure in every other good. This is a logical counterexample,
not a further claim about the biblical speaker's feelings. -/
theorem the_loss_of_light_need_not_remove_the_good_received_through_touch :
    ∃ seesLight enjoysSeeing enjoysFood : Bool → Prop,
      (∀ t, enjoysSeeing t ↔ seesLight t) ∧ enjoysSeeing true ∧
      ¬ seesLight false ∧ ¬ enjoysSeeing false ∧ enjoysFood false :=
  ⟨fun t => t = true, fun t => t = true, fun _ => True, fun _ => Iff.rfl,
    rfl, by decide, by decide, trivial⟩

/-- I-II.31.6 s.c., co., ad 2. The general comparison of sight
and touch is indexed by the reason why a sense is prized. Reversing a
strict preference forces a change in that reason. -/
theorem a_reversal_between_the_order_of_knowledge_and_that_of_conservation_excludes_one_ranking
    {P R : Type} (wins : R → P → P → Prop) (sight touch : P) (knowledge preservation : R)
    (distinctions : wins knowledge sight touch) (conservation : wins preservation touch sight)
    (asym : ∀ r p q, wins r p q → ¬ wins r q p) :
    knowledge ≠ preservation ∧ ¬ ∃ order : P → P → Prop, ∀ r p q, wins r p q ↔ order p q := by
  have different := Aquinas.MoralDelight.sight_and_touch_under_distinct_aspects
    wins sight touch knowledge preservation distinctions conservation asym
  refine ⟨different, ?_⟩
  rintro ⟨order,h⟩
  have reversed := (h knowledge touch sight).mpr ((h preservation touch sight).mp conservation)
  exact asym knowledge sight touch distinctions reversed

/-- I-II.31.6 co. In the example of the hound, a scent attracts through
the anticipated meal. Its power as a sign does not require that it be
what the animal seeks to enjoy as its end. -/
theorem the_scent_of_the_hare_can_attract_the_hound_only_for_the_food_it_signifies :
    ∃ (pursuesScent expectsFood : Bool → Prop) (savourForItsOwnSake : Prop),
      (∀ t, pursuesScent t ↔ expectsFood t) ∧ pursuesScent true ∧
      ¬ pursuesScent false ∧ ¬ savourForItsOwnSake :=
  ⟨fun t => t = true, fun t => t = true, False, fun _ => Iff.rfl,
    rfl, by decide, id⟩

/-- I-II.31.6 arg. 3, ad 3. The image seen can initiate attraction and
pleasure can explain the pursuit as an end. Final causality here is not
a requirement that the eventual enjoyment have already occurred. -/
theorem seeing_the_beloved_can_begin_a_pursuit_whose_end_is_still_unattained
    {A : Type} (sight pursuit pleasure : A) (before initial final : A → A → Prop)
    (first : before sight pursuit) (stillToCome : before pursuit pleasure)
    (image : initial sight pursuit) (endOf : final pleasure pursuit)
    (trans : ∀ x y z, before x y → before y z → before x z) (irrefl : ∀ x, ¬ before x x) :
    initial sight pursuit ∧ final pleasure pursuit ∧ sight ≠ pleasure ∧ ¬ before pleasure pursuit := by
  have earlier := trans _ _ _ first stillToCome
  exact ⟨image, endOf, fun eq => irrefl _ (eq ▸ earlier),
    fun back => irrefl _ (trans _ _ _ stillToCome back)⟩

/-- I-II.31.6 co. The hot and cold that touch perceives also affect
inanimate bodies. Being physically affected is insufficient for tactile
knowledge and hence cannot by itself explain the pleasure of touch. -/
theorem the_common_capacity_to_be_warmed_does_not_make_a_stone_capable_of_tactile_delight
    (A : Type) (stone : A) (warmed intentional senses enjoys : A → Prop)
    (hot : warmed stone) (inanimate : ¬ intentional stone)
    (reception : ∀ a, senses a → intentional a) (awareness : ∀ a, enjoys a → senses a) :
    warmed stone ∧ ¬ senses stone ∧ ¬ enjoys stone := by
  have h := Aquinas.Prima.incidental_heating_does_not_amount_to_sensing_heat
    A stone warmed intentional senses hot inanimate reception
  exact ⟨h.1, h.2, fun j => h.2 (awareness stone j)⟩

/-- I-II.31.6 co., ad 2. Two things alike in sound can differ in visible
appearance. In this case sight can disclose something hearing alone
cannot recover. The claim has no premise that sight discloses every
difference to which another sense is responsive. -/
theorem a_further_visible_difference_can_explain_choice_of_looking_for_the_sake_of_learning
    {G S V : Type} (first second : G) (heard : G → S) (seen : G → V)
    (sound : heard first = heard second) (colour : seen first ≠ seen second) :
    first ≠ second ∧ ¬ ∃ infer : S → V, ∀ x, seen x = infer (heard x) := by
  refine ⟨fun h => colour (congrArg seen h), ?_⟩
  rintro ⟨infer, h⟩
  exact colour ((h first).trans ((congrArg infer sound).trans (h second).symm))

end Aquinas.TobitsSightAndTheHoundsPursuit
