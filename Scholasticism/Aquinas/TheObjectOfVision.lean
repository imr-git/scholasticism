import Scholasticism.Aquinas.ContemplationAndItsLimits
import Scholasticism.Aquinas.HumanOrigins
import Scholasticism.Aquinas.Vision

namespace Aquinas.TheObjectOfVision

/-- I-II.3.7 arg. 1 and ad 1. Gregory's angelic feast permits joint
    contemplation of God. A companion in contemplation need not be its object. -/
theorem sharing_the_angels_feast_can_mean_contemplating_god_with_them {P G : Type}
    (human angel : P) (god : G) (sees : P → G → Prop) (withWhom : P → P → Prop)
    (company : withWhom human angel) (humanVision : sees human god) (angelVision : sees angel god) :
    ∃ g, sees human g ∧ sees angel g ∧ withWhom human angel :=
  ⟨god, humanVision, angelVision, company⟩

/-- I-II.3.7 arg. 2 and ad 2. Ministerial illumination is compatible
    with a distinct creator. The soul's origin was established in I.90.3. -/
theorem angels_can_illuminate_the_soul_without_being_its_creative_origin {E F : Type}
    (god angel : E) (soul : F) (produces creates illuminates : E → F → Prop)
    (production : ∃ x, produces x soul) (mode : ∀ x, produces x soul → creates x soul)
    (first : ∀ x y, creates x y → x = god) (ministry : illuminates angel soul) (different : angel ≠ god) :
    produces god soul ∧ illuminates angel soul ∧ ¬ produces angel soul := by
  obtain ⟨origin, only⟩ := Aquinas.Prima.the_soul_has_no_created_maker_as_intermediate_creator
    E F god soul produces creates production mode first
  exact ⟨origin, ministry, fun h => different (only _ h)⟩

/-- I-II.3.7 arg. 3 and ad 3. Attaining an angelic mode of exercise
    and taking an angel as object are distinct relational claims. -/
theorem attaining_an_angelic_mode_of_vision_can_leave_a_distinct_object {E : Type}
    (human angel god : E) (mode object : E → E) (imitation : mode human = mode angel)
    (humanVision : object human = god) (angelVision : object angel = god) (different : god ≠ angel) :
    mode human = mode angel ∧ object human = object angel ∧ object human ≠ angel :=
  ⟨imitation, humanVision.trans angelVision.symm, fun eq => different (humanVision.symm.trans eq)⟩

/-- I-II.3.7 s.c. Jeremiah 9 redirects glory to knowing the Lord.
    The identification of final glory and beatitude is an interpretive premise. -/
theorem jeremiahs_object_of_final_glory_identifies_the_end_of_blessed_knowledge {G : Type}
    (g god : G) (beatifying glory : G → Prop) (last : beatifying g)
    (bridge : ∀ x, beatifying x → glory x) (reading : ∀ x, glory x → x = god) :
    g = god := reading _ (bridge _ last)

/-- I-II.3.7 co. Being by participation implies truth by participation.
    To conclude positively also takes the adequacy of truth by essence
    for intellect. Partial angelic contemplation can still exceed science. -/
theorem truth_by_participation_excludes_the_angel_while_truth_by_essence_meets_the_criterion {G : Type}
    (angel god : G) (angelic receivedBeing receivedTruth complete essentialTruth : G → Prop)
    (creature : angelic angel) (receipt : ∀ x, angelic x → receivedBeing x)
    (convertible : ∀ x, receivedBeing x → receivedTruth x)
    (limit : ∀ x, complete x → ¬ receivedTruth x) (divine : essentialTruth god)
    (adequacy : ∀ x, essentialTruth x → complete x) :
    ¬ complete angel ∧ complete god ∧ angel ≠ god := by
  have limited := Aquinas.MoralAttainment.angelic_truth_participated
    angelic receivedBeing receivedTruth complete angel creature receipt convertible limit
  have sufficient := adequacy _ divine
  exact ⟨limited, sufficient, fun eq => limited (eq ▸ sufficient)⟩

/-- I-II.3.8 arg. 1 and ad 1. Dionysius describes the wayfarer:
    universalizing that restriction to the promised state requires an
    additional premise. The two cases can be inhabited simultaneously. -/
theorem dionysian_unknowing_on_the_way_is_compatible_with_vision_at_the_end {S : Type}
    (onWay sees : S → Prop) (now later : S) (way : onWay now)
    (dionysius : ∀ s, onWay s → ¬ sees s) (promise : sees later) :
    ¬ sees now ∧ ¬ onWay later ∧ ¬ (∀ s, ¬ sees s) :=
  ⟨dionysius _ way, fun h => dionysius _ h promise, fun all => all _ promise⟩

/-- I-II.3.8 arg. 2 and ad 2. The human, angel and God can have the
    same object. The finite created light of I.12.7 limits the manner
    of vision, while God comprehends his essence. -/
theorem a_common_object_of_vision_allows_unequal_comprehension_by_the_viewers {P G : Type}
    (human angel god : P) (essence : G) (sees : P → G → Prop) (created comprehends unlimited : P → Prop)
    (finite : ∀ p, created p → ¬ unlimited p) (adequate : ∀ p, comprehends p → unlimited p)
    (h : created human ∧ sees human essence) (a : created angel ∧ sees angel essence)
    (divine : sees god essence ∧ comprehends god) :
    (sees human essence ∧ ¬ comprehends human) ∧ (sees angel essence ∧ ¬ comprehends angel) ∧
      (sees god essence ∧ comprehends god) := by
  have bounded := Aquinas.Prima.vision_falls_short_of_comprehension P created comprehends unlimited finite adequate
  exact ⟨⟨h.2, bounded _ h.1⟩, ⟨a.2, bounded _ a.1⟩, divine⟩

/-- I-II.3.8 s.c. First John 3:2 places both likeness and seeing in
    the promised manifestation. The promise supplies existence when
    a manifestation is granted, beyond a mere necessary condition. -/
theorem the_promised_manifestation_supplies_a_witness_of_likeness_and_vision {S : Type}
    (appears likeGod seesAsHeIs : S → Prop) (future : ∃ s, appears s)
    (promise : ∀ s, appears s → likeGod s ∧ seesAsHeIs s) :
    ∃ s, likeGod s ∧ seesAsHeIs s := by
  obtain ⟨s, event⟩ := future
  exact ⟨s, promise _ event⟩

/-- I-II.3.8 co. Knowing that an eclipse has a cause can leave the
    question of its nature unresolved. Two indistinguishable observations
    with different explanations refute identification by the observation alone. -/
theorem observing_an_effect_can_leave_its_explanation_underdetermined :
    ∃ observation cause : Bool → Bool, observation false = observation true ∧ cause false ≠ cause true ∧
      ¬ (∃ decode : Bool → Bool, ∀ s, decode (observation s) = cause s) := by
  refine ⟨fun _ => true, id, rfl, by decide, ?_⟩
  rintro ⟨decode, all⟩
  have impossible : false = true := (all false).symm.trans (all true)
  exact Bool.noConfusion impossible

/-- I-II.3.8 co. Wonder from an observed created effect leaves desire
    outstanding while the first cause is known only as existing.
    Perfect satisfaction therefore requires reaching its essence. -/
theorem inquiry_from_a_created_effect_requires_vision_if_the_inquirer_is_perfectly_happy {P : Type}
    (p : P) (knowsEffect knowsCause seesEssence seeksEssence satisfied : P → Prop)
    (observes : knowsEffect p) (inference : ∀ x, knowsEffect x → knowsCause x)
    (wonder : ∀ x, knowsCause x → ¬ seesEssence x → seeksEssence x)
    (rest : ∀ x, satisfied x → ¬ seeksEssence x) :
    (¬ seesEssence p → seeksEssence p ∧ ¬ satisfied p) ∧ (satisfied p → seesEssence p) := by
  have existsCause := inference _ observes
  exact ⟨fun h => ⟨wonder _ existsCause h, fun full => rest _ full (wonder _ existsCause h)⟩,
    Aquinas.MoralAttainment.first_cause_must_be_known_in_essence knowsCause seesEssence seeksEssence
      satisfied p existsCause wonder rest⟩

/-- I-II.3.8 co. and I.12.1. Necessity given happiness does not
    confer natural power. The possibility argument uses a further
    fulfillment premise, and still does not assert that everyone has attained. -/
theorem the_possibility_argument_requires_a_bridge_from_natural_desire_to_attainability {P : Type}
    (rational wonders wants canAttain : P → Prop) (observer : ∃ x, rational x ∧ wonders x)
    (wonder : ∀ x, wonders x → wants x) (fulfillment : ∀ x, rational x → wants x → canAttain x) :
    ∃ x, rational x ∧ canAttain x :=
  Aquinas.Prima.desire_to_know_the_first_cause P rational wonders wants canAttain observer wonder fulfillment

/-- I-II.3.7 co. A contemplation may outrank natural science among
    participations. A still higher object prevents treating that relative
    precedence as the final excellence of the intellect. -/
theorem the_relative_excellence_of_angelic_contemplation_leaves_a_higher_object {G : Type}
    (science angel divine : G) (higher : G → G → Prop)
    (intermediate : higher angel science) (first : higher divine angel)
    (trans : ∀ x y z, higher x y → higher y z → higher x z) :
    higher divine science ∧ ¬ (∀ x, ¬ higher x angel) :=
  ⟨trans _ _ _ first intermediate, fun top => top divine first⟩

end Aquinas.TheObjectOfVision
