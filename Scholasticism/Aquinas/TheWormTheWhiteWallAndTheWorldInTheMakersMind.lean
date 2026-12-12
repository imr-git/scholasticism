import Scholasticism.Aquinas.TheEqualEggsTheMirrorAndTheLivingImage

namespace Aquinas.Prima

/-- ST I. 93.2, arg. 1 Dionysius on an effect’s capacity. -/
theorem a_likeness_received_according_to_capacity_does_not_give_every_effect_the_same_grade_of_resemblance
    (Effect : Type)
    (mind stone : Effect)
    (likeness intellectual properImage : Effect → Prop)
    (broad : likeness mind ∧ likeness stone)
    (kinds : intellectual mind ∧ ¬ intellectual stone)
    (proper : ∀ x, properImage x → intellectual x)
    : (likeness stone ∧ ¬ properImage stone) ∧ ¬ (∀ x, likeness x → properImage x) := by
  have no := fun h => kinds.2 (proper _ h)
  exact ⟨⟨broad.2,no⟩,fun every => no (every _ broad.2)⟩

/-- ST I. 93.2, arg. 2 The comparison with a solar ray. -/
theorem having_the_strongest_resemblance_in_causal_reach_does_not_imply_having_the_strongest_resemblance_in_intellectual_nature
    (Thing : Type)
    (ray mind : Thing)
    (reach understanding : Thing → Nat)
    (diffusion : reach mind < reach ray)
    (nature : understanding ray < understanding mind)
    : ¬ (∀ x y, reach x < reach y → understanding x ≤ understanding y) := by
  intro each
  have reverse := each _ _ diffusion
  omega

/-- ST I. 93.2, arg. 3 The good and the very good. -/
theorem the_goodness_of_the_created_whole_need_not_be_a_maximum_of_each_perfection_found_in_its_parts
    (Subject : Type)
    (cosmos human : Subject)
    (rangeOfGoods closeness : Subject → Nat)
    (whole : rangeOfGoods human < rangeOfGoods cosmos)
    (focus : closeness cosmos < closeness human)
    : ¬ (∀ x y, rangeOfGoods x < rangeOfGoods y → closeness x ≤ closeness y) := by
  intro rule
  have off := rule _ _ whole
  omega

/-- ST I. 93.2, arg. 4 The place of the pattern in Boethius. -/
theorem the_world_fashioned_after_a_pattern_in_the_divine_mind_need_not_itself_be_a_mind
    (Work Pattern : Type)
    (world : Work)
    (model : Pattern)
    (conceived : Pattern → Prop)
    (realizes : Work → Pattern → Prop)
    (thinks : Work → Prop)
    (verse : conceived model ∧ realizes world model)
    (limit : ¬ thinks world)
    : (∃ p, conceived p ∧ realizes world p) ∧ ¬ (∀ w p, conceived p → realizes w p → thinks w) := by
  exact ⟨⟨model,verse⟩,fun all => limit (all _ _ verse.1 verse.2)⟩

/-- ST I. 93.2, s. c. Augustine’s comparison in Genesis. -/
theorem augustines_reason_for_setting_humans_above_beasts_requires_a_mind_and_excludes_a_merely_living_subject_from_the_intellectual_image
    (Being : Type)
    (animal : Being)
    (alive perceives understands image : Being → Prop)
    (life : alive animal)
    (sensation : perceives animal)
    (limit : ¬ understands animal)
    (criterion : ∀ x, image x → understands x)
    : (alive animal ∧ perceives animal ∧ ¬ image animal) ∧ ¬ (∀ x, perceives x → image x) := by
  have result := being_and_life_alone_do_not_constitute_the_divine_image Being animal alive understands image life limit criterion
  exact ⟨⟨result.1,sensation,result.2⟩,fun all => result.2 (all _ sensation)⟩

/-- ST I. 93.2, co. Which likeness makes an image. -/
theorem a_derivative_white_patch_and_a_bronze_portrait_distinguish_a_shared_accident_from_a_representative_figure
    (Thing : Type)
    (patch portrait original : Thing)
    (color specific figure derived image : Thing → Thing → Prop)
    (paint : color patch original ∧ derived patch original ∧ ¬ specific patch original ∧ ¬ figure patch original)
    (statue : figure portrait original ∧ derived portrait original)
    (rule : ∀ x y, image x y ↔ derived x y ∧ (specific x y ∨ figure x y))
    : (¬ image patch original ∧ image portrait original) ∧ patch ≠ portrait ∧ ¬ (∀ x y, color x y → derived x y → image x y) := by
  have h := color_copied_onto_a_wall_fails_the_specific_likeness_required_for_a_portrait Thing patch portrait original color specific figure derived image paint statue rule
  exact ⟨h.1,fun eq => h.1.1 (eq.symm ▸ h.1.2),h.2⟩

/-- ST I. 93.2, co. The classification by being, living and understanding. -/
theorem three_nested_grades_of_resemblance_leave_intellectual_life_as_a_stricter_condition_than_being_or_living
    (Being : Type)
    (stone plant mind : Being)
    (existsInWorld lives understands : Being → Prop)
    (inc : ∀ x, understands x → lives x)
    (second : ∀ x, lives x → existsInWorld x)
    (stoneCase : existsInWorld stone ∧ ¬ lives stone)
    (plantCase : lives plant ∧ ¬ understands plant)
    (mindCase : understands mind)
    : (existsInWorld mind ∧ lives mind ∧ understands mind) ∧ ¬ (∀ x, existsInWorld x → lives x) ∧ ¬ (∀ x, lives x → understands x) := by
  have vital := inc _ mindCase
  exact ⟨⟨second _ vital,vital,mindCase⟩,fun all => stoneCase.2 (all _ stoneCase.1),fun all => plantCase.2 (all _ plantCase.1)⟩

/-- ST I. 93.2, co. Cajetan tests the inference against an ox and a stone. -/
theorem a_likeness_derived_from_god_is_a_broader_condition_than_the_proper_image_which_requires_intellectual_nature
    (Being : Type)
    (stone human : Being)
    (derives thinks broad narrow : Being → Prop)
    (subjects : derives stone ∧ derives human)
    (ranks : ¬ thinks stone ∧ thinks human)
    (first : ∀ x, broad x ↔ derives x)
    (next : ∀ x, narrow x ↔ derives x ∧ thinks x)
    : (broad stone ∧ ¬ narrow stone) ∧ narrow human ∧ (∀ x, narrow x → broad x) ∧ ¬ (∀ x, broad x → narrow x) := by
  have b := (first _).mpr subjects.1
  have no : ¬ narrow stone := fun h => ranks.1 ((next _).mp h).2
  exact ⟨⟨b,no⟩,(next _).mpr ⟨subjects.2,ranks.2⟩,fun x h => (first _).mpr ((next _).mp h).1,fun every => no (every _ b)⟩

/-- ST I. 93.2, ad 1 What an effect can receive. -/
theorem affirming_the_likeness_available_to_an_effect_does_not_make_the_limit_of_its_capacity_disappear
    (received capacity threshold : Nat)
    (fullReception : received = capacity)
    (limited : capacity < threshold)
    : received < threshold ∧ ¬ threshold ≤ received := by omega

/-- ST I. 93.2, ad 2 The sun and the divine goodness. -/
theorem equalizing_the_range_of_a_causal_comparison_does_not_identify_the_faculty_that_produces_the_effect
    (Agent Recipient : Type)
    (sun knowing : Agent)
    (recipient : Recipient)
    (benefits : Agent → Recipient → Prop)
    (understands : Agent → Prop)
    (cause : benefits sun recipient ∧ benefits knowing recipient)
    (difference : ¬ understands sun ∧ understands knowing)
    : (benefits sun recipient ∧ benefits knowing recipient) ∧ ¬ (∀ x y r, benefits x r → benefits y r → (understands x ↔ understands y)) := by
  exact ⟨cause,fun every => difference.1 ((every _ _ _ cause.1 cause.2).mpr difference.2)⟩

/-- ST I. 93.2, ad 3 Two answers about the whole. -/
theorem an_image_located_in_one_part_of_the_universe_can_be_attributed_to_the_whole_under_that_qualification
    (Part : Type)
    (human stone : Part)
    (inWorld image : Part → Prop)
    (intellectual : inWorld human ∧ image human)
    (other : inWorld stone ∧ ¬ image stone)
    : (∃ p, inWorld p ∧ image p) ∧ (∃ p, inWorld p ∧ ¬ image p) ∧ ¬ (∀ p, inWorld p → image p) := by
  exact ⟨⟨human,intellectual⟩,⟨stone,other⟩,fun every => other.2 (every _ other.1)⟩

/-- ST I. 93.2, ad 4 The world as made and the mind as image. -/
theorem every_creature_may_follow_an_exemplar_in_the_makers_mind_while_only_some_share_the_relevant_intellectual_perfection
    (Being Pattern : Type)
    (rock human : Being)
    (plan : Being → Pattern)
    (realizes : Being → Pattern → Prop)
    (thinks proper : Being → Prop)
    (works : ∀ x, realizes x (plan x))
    (cases1 : ¬ thinks rock ∧ thinks human)
    (scope : ∀ x, proper x ↔ thinks x)
    : (realizes rock (plan rock) ∧ ¬ proper rock) ∧ (realizes human (plan human) ∧ proper human) ∧ ¬ (∀ x, realizes x (plan x) → proper x) := by
  have no := fun p => cases1.1 ((scope _).mp p)
  exact ⟨⟨works _,no⟩,⟨works _,(scope _).mpr cases1.2⟩,fun all => no (all _ (works _))⟩

end Aquinas.Prima
