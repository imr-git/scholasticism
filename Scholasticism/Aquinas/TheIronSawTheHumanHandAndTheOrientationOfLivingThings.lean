import Scholasticism.Aquinas.ThePotencyOfTheEarthAndTheCausalOrderOfTheFirstHumanBody

namespace Aquinas.Prima

/-- ST I. 91.3, arg. 1 Two animal comparisons. -/
theorem a_dog_that_smells_better_and_a_bird_that_moves_faster_do_not_single_out_one_animal_as_best_in_both
    (Animal : Type)
    (human dog bird : Animal)
    (smell speed : Animal → Nat)
    (nose : smell human < smell dog)
    (flight : speed human < speed bird)
    : (¬ (∀ x, smell x ≤ smell human) ∧ ¬ (∀ x, speed x ≤ speed human)) ∧ human ≠ dog ∧ human ≠ bird := by
  exact ⟨⟨fun law => (Nat.not_le_of_lt nose) (law _),fun law => (Nat.not_le_of_lt flight) (law _)⟩,fun eq => (Nat.lt_irrefl _) (eq ▸ nose),fun eq => (Nat.lt_irrefl _) (eq ▸ flight)⟩

/-- ST I. 91.3, arg. 2 What counts as lacking a means. -/
theorem the_lack_of_an_inborn_covering_counts_as_incapacity_for_protection_only_if_artificial_provision_is_also_excluded
    (Thing : Type)
    (covering : Thing)
    (inborn canMake canObtain : Thing → Prop)
    (bare : ¬ inborn covering)
    (craft : canMake covering)
    (access : ∀ t, canMake t → canObtain t)
    : (canObtain covering ∧ ¬ inborn covering) ∧ ¬ (∀ t, canObtain t → inborn t) := by
  have h := access _ craft
  exact ⟨⟨h,bare⟩,fun all => bare (all _ h)⟩

/-- ST I. 91.3, arg. 3 The shape of a plant. -/
theorem agreement_with_the_outline_of_a_plant_need_not_amount_to_agreement_in_functional_orientation
    (Organism : Type)
    (plant human : Organism)
    (appearsUpright feedsAbove : Organism → Prop)
    (outlines : appearsUpright plant ∧ appearsUpright human)
    (orientation : ¬ feedsAbove plant ∧ feedsAbove human)
    : (appearsUpright plant ∧ appearsUpright human) ∧ ¬ (∀ x y, appearsUpright x → appearsUpright y → (feedsAbove x ↔ feedsAbove y)) := by
  exact ⟨outlines,fun law => orientation.1 ((law _ _ outlines.1 outlines.2).mpr orientation.2)⟩

/-- ST I. 91.3, s. c. The range of upright in Ecclesiastes. -/
theorem the_context_of_ecclesiastes_qualifies_uprightness_without_deciding_posture_from_the_word_alone
    (Person : Type)
    (actor : Person)
    (erect right actsBadly : Person → Prop)
    (upright : erect actor)
    (fault : actsBadly actor)
    (contrast : ∀ x, actsBadly x → ¬ right x)
    : (erect actor ∧ ¬ right actor) ∧ ¬ (∀ x, erect x → right x) := by
  have no := contrast _ fault
  exact ⟨⟨upright,no⟩,fun all => no (all _ upright)⟩

/-- ST I. 91.3, co. The choice of material for a saw. -/
theorem a_more_beautiful_glass_saw_can_be_worse_than_an_iron_saw_for_cutting
    (Material : Type)
    (iron glass : Material)
    (beauty cutting : Material → Nat)
    (appearance : beauty iron < beauty glass)
    (use : cutting glass < cutting iron)
    : iron ≠ glass ∧ ¬ (∀ x y, beauty x < beauty y → cutting x ≤ cutting y) := by
  refine ⟨fun eq => (Nat.lt_irrefl _) (eq ▸ appearance),?_⟩
  intro law
  have contrary := law _ _ appearance
  omega

/-- ST I. 91.3, co. The proximate end of the body. -/
theorem fitness_for_the_operations_of_a_rational_soul_does_not_require_maximizing_every_operation_of_a_bodily_organ
    (Animal End : Type)
    (human bird : Animal)
    (rational : End)
    (proximateEnd : Animal → End)
    (fitted : Animal → End → Prop)
    (wise : Animal → Prop)
    (speed : Animal → Nat)
    (art : wise human)
    (purpose : proximateEnd human = rational)
    (design : ∀ b, wise b → fitted b (proximateEnd b))
    (flight : speed human < speed bird)
    : fitted human rational ∧ ¬ (∀ x, speed x ≤ speed human) := by
  have good := the_best_arrangement_is_relative_to_form_and_operation Animal End human rational proximateEnd fitted wise art purpose design
  exact ⟨good,fun all => (Nat.not_le_of_lt flight) (all _)⟩

/-- ST I. 91.3, ad 1 Touch, smell and the proposed physiology. -/
theorem a_material_condition_required_for_one_sensory_function_can_less_well_serve_another
    (Body : Type)
    (human : Body)
    (substantialBrain supportsInnerSense coolsHeart moist retainsSharpSmell : Body → Prop)
    (brain : substantialBrain human)
    (function : ∀ b, substantialBrain b → supportsInnerSense b ∧ coolsHeart b ∧ moist b)
    (moisture : ∀ b, moist b → ¬ retainsSharpSmell b)
    : (supportsInnerSense human ∧ coolsHeart human ∧ ¬ retainsSharpSmell human) ∧ ¬ (∀ b, supportsInnerSense b → retainsSharpSmell b) := by
  obtain ⟨sense,cools,wet⟩ := function _ brain
  have no := moisture _ wet
  exact ⟨⟨sense,cools,no⟩,fun all => no (all _ sense)⟩

/-- ST I. 91.3, ad 2 The hand as an instrument of instruments. -/
theorem the_hands_capacity_to_prepare_further_tools_can_extend_past_any_fixed_inventory_of_inborn_protection
    (upper : Nat)
    (canMake inborn : Nat → Prop)
    (skill : ∀ n, canMake n)
    (limit : ∀ n, inborn n → n ≤ upper)
    : (∃ n, canMake n ∧ ¬ inborn n) ∧ ¬ (∀ n, canMake n → inborn n) ∧ canMake (upper + 1) := by
  have h := a_hand_able_to_make_instruments_for_further_ends_need_not_come_equipped_with_one_inborn_instrument_for_every_end upper canMake inborn skill limit
  exact ⟨h.1,h.2,skill _⟩

/-- ST I. 91.3, ad 3 The first two reasons for erect posture. -/
theorem seeing_what_is_above_and_below_and_supporting_internal_sensation_are_two_distinct_purposes_assigned_to_an_erect_head
    (Object : Type)
    (sky food : Object)
    (visible solelyForFood : Object → Prop)
    (elevatedBrain innerExercise : Prop)
    (vision : visible sky ∧ visible food)
    (speculative : ¬ solelyForFood sky)
    (posture : elevatedBrain)
    (physiology : elevatedBrain → innerExercise)
    : (visible sky ∧ visible food ∧ innerExercise) ∧ ¬ (∀ x, visible x → solelyForFood x) := by
  exact ⟨⟨vision.1,vision.2,physiology posture⟩,fun every => speculative (every _ vision.1)⟩

/-- ST I. 91.3, ad 3 The third and fourth reasons for erect posture. -/
theorem the_use_of_forelimbs_for_walking_and_of_the_mouth_for_grasping_food_has_different_consequences_for_manual_work_and_speech
    (Posture : Type)
    (prone : Posture)
    (walksOnHands freeHands feedsByMouth thickLips speech : Posture → Prop)
    (walking : walksOnHands prone)
    (occupies : ∀ p, walksOnHands p → ¬ freeHands p)
    (feeding : ∀ p, walksOnHands p → feedsByMouth p)
    (mouth : ∀ p, feedsByMouth p → thickLips p)
    (utterance : ∀ p, thickLips p → ¬ speech p)
    : (¬ freeHands prone ∧ ¬ speech prone) ∧ feedsByMouth prone := by
  have feeds := feeding _ walking
  exact ⟨⟨occupies _ walking,utterance _ (mouth _ feeds)⟩,feeds⟩

/-- ST I. 91.3, ad 3 Roots, mouth and the functional upper end. -/
theorem shared_vertical_outline_conceals_the_opposed_location_of_the_nutritive_ends_of_trees_and_humans
    (Organism Position : Type)
    (tree human beast : Organism)
    (root head side : Position)
    (intake : Organism → Position)
    (vertical : Organism → Prop)
    (shapes : vertical tree ∧ vertical human)
    (feeding : intake tree = root ∧ intake human = head ∧ intake beast = side)
    (directions : root ≠ head ∧ root ≠ side ∧ head ≠ side)
    : (intake tree ≠ intake human ∧ intake tree ≠ intake beast ∧ intake human ≠ intake beast) ∧ ¬ (∀ x y, vertical x → vertical y → intake x = intake y) := by
  obtain ⟨t,h,b⟩ := feeding
  have first : intake tree ≠ intake human := fun eq => directions.1 (t.symm.trans (eq.trans h))
  exact ⟨⟨first,fun eq => directions.2.1 (t.symm.trans (eq.trans b)),fun eq => directions.2.2 (h.symm.trans (eq.trans b))⟩,fun every => first (every _ _ shapes.1 shapes.2)⟩

end Aquinas.Prima
