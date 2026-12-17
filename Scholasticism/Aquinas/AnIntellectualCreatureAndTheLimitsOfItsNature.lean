import Scholasticism.Lombard.FirstCreationArguments
import Scholasticism.Lombard.PresenceAndForesightArguments
import Scholasticism.Aquinas.OppositionPrivationAndTheLimitsOfAFirstEvil

namespace Aquinas.Prima

/-- ST I. 50.1, arg. 1 Damascene compares the angel in two directions. -/
theorem a_relative_use_of_material_can_exclude_absolute_incorporeality_only_if_it_detects_a_bodily_constituent
    (Kind : Type)
    (angel god human : Kind)
    (materialCompared immaterialCompared : Kind → Kind → Prop)
    (bodilyPart : Kind → Prop)
    (report : materialCompared angel god ∧ immaterialCompared angel human)
    (literal : ∀ x y, materialCompared x y → bodilyPart x)
    : (bodilyPart angel ∧ immaterialCompared angel human) ∧ ¬ (∀ x y, immaterialCompared x y → ¬ bodilyPart x) := by
  have part := literal _ _ report.1
  exact ⟨⟨part,report.2⟩,fun all => all _ _ report.2 part⟩

/-- ST I. 50.1, arg. 2 Motion in Aristotle and perpetual activity in Damascene. -/
theorem the_inference_from_a_perpetually_active_intelligence_to_a_body_requires_univocal_motion
    (Kind : Type)
    (angel : Kind)
    (alwaysActive physicalMotion body : Kind → Prop)
    (damascene : alwaysActive angel)
    (reading : ∀ x, alwaysActive x → physicalMotion x)
    (physics : ∀ x, physicalMotion x → body x)
    : physicalMotion angel ∧ body angel := by
  have move := reading _ damascene
  exact ⟨move,physics _ move⟩

/-- ST I. 50.1, arg. 3 What the psalm establishes and what the syllogism adds. -/
theorem the_created_angels_are_limited_in_nature_and_the_bodily_conclusion_needs_a_further_identification_of_limits
    (Kind : Type)
    (angel : Kind)
    (addressed created bounded spatiallyEnclosed body : Kind → Prop)
    (psalm : addressed angel)
    (command : ∀ x, addressed x → created x)
    (ambrose : ∀ x, created x → bounded x)
    (dimensional : ∀ x, spatiallyEnclosed x → body x)
    : (created angel ∧ bounded angel) ∧ ((∀ x, bounded x → spatiallyEnclosed x) → body angel) := by
  have c := command _ psalm
  have h := ambrose _ c
  exact ⟨⟨c,h⟩,fun transfer => dimensional _ (transfer _ h)⟩

/-- ST I. 50.1, s. c. A messenger by office and a spirit by nature. -/
theorem augustines_distinction_between_the_ministers_nature_and_office_preserves_a_spirit_before_its_commission
    (Kind : Type)
    (earlier mission : Kind)
    (spirit sent actingAsMessenger : Kind → Prop)
    (nature : spirit earlier ∧ spirit mission)
    (times : ¬ sent earlier ∧ sent mission)
    (office : ∀ t, actingAsMessenger t ↔ sent t)
    : (spirit mission ∧ actingAsMessenger mission) ∧ ((spirit earlier ∧ ¬ actingAsMessenger earlier) ∧ ¬ (∀ t, spirit t → actingAsMessenger t)) := by
  have no := fun h => times.1 ((office _).mp h)
  exact ⟨⟨nature.2,(office _).mpr times.2⟩,⟨nature.1,no⟩,fun all => no (all _ nature.1)⟩

/-- ST I. 50.1, s. c. The wind as messenger in the psalm’s natural imagery. -/
theorem appointing_winds_as_messengers_does_not_by_itself_predicate_incorporeal_nature_of_every_messenger
    (Kind : Type)
    (wind : Kind)
    (naturalWind servesAsMessenger incorporeal : Kind → Prop)
    (psalm : naturalWind wind ∧ servesAsMessenger wind)
    (interpretation : ∀ x, naturalWind x → ¬ incorporeal x)
    : (servesAsMessenger wind ∧ ¬ incorporeal wind) ∧ ¬ (∀ x, servesAsMessenger x → incorporeal x) := by
  have no := interpretation _ psalm.1
  exact ⟨⟨psalm.2,no⟩,fun all => no (all _ psalm.2)⟩

/-- ST I. 50.1, co. Why perfection of the whole calls for a created understanding. -/
theorem imitating_the_creators_intellectual_mode_of_production_requires_created_intellectual_activity_under_the_full_likeness_premise
    (Person Kind : Type)
    (god : Person)
    (mind : Kind)
    (createsThrough : Person → Kind → Prop)
    (likenessRealized : Kind → Prop)
    (creature : Person → Prop)
    (imitates : Person → Kind → Prop)
    (understands : Person → Prop)
    (source : createsThrough god mind)
    (fullLikeness : ∀ m, createsThrough god m → likenessRealized m)
    (realization : ∀ m, likenessRealized m → (∃ x, creature x ∧ imitates x m))
    (intellectual : ∀ x, imitates x mind → understands x)
    : (∃ x, creature x ∧ understands x) ∧ likenessRealized mind := by
  have real := fullLikeness _ source
  obtain ⟨x,c,i⟩ := realization _ real
  exact ⟨⟨x,c,intellectual _ i⟩,real⟩

/-- ST I. 50.1, co. The extra step from a power to a substance. -/
theorem the_existence_of_a_nonbodily_operation_and_the_existence_of_a_wholly_incorporeal_creature_require_different_premises
    (Person Kind : Type)
    (knower : Person)
    (insight : Kind)
    (exercises : Person → Kind → Prop)
    (confined bodilyAct : Kind → Prop)
    (creature separate : Person → Prop)
    (exemplar : creature knower ∧ exercises knower insight)
    (range : ¬ confined insight)
    (bodyRule : ∀ a, bodilyAct a → confined a)
    (kinds : (∃ x a, creature x ∧ (exercises x a ∧ ¬ bodilyAct a)) → (∃ y, creature y ∧ separate y))
    : (¬ bodilyAct insight ∧ (∃ x, creature x ∧ exercises x insight)) ∧ (∃ x, creature x ∧ separate x) := by
  have no := fun h => range (bodyRule _ h)
  exact ⟨⟨no,knower,exemplar⟩,kinds ⟨knower,insight,exemplar.1,exemplar.2,no⟩⟩

/-- ST I. 50.1, co. A one-person countermodel to the inference about substances. -/
theorem a_model_with_one_embodied_thinker_and_a_nonbodily_act_refutes_the_inference_from_operation_to_a_wholly_separate_subject

    : ∃ (embodied : Unit → Prop) (bodilyAct : Unit → Prop) (exercises : Unit → Unit → Prop), ((∃ p a, exercises p a ∧ ¬ bodilyAct a) ∧ (∀ p, embodied p)) ∧ ¬ (∃ p, ¬ embodied p) := by
  refine ⟨fun _ => True,fun _ => False,fun _ _ => True,⟨⟨(),(),True.intro,id⟩,fun _ => True.intro⟩,?_⟩
  rintro ⟨_,h⟩
  exact h True.intro

/-- ST I. 50.1, co. Lombard’s initial division of rational creatures. -/
theorem the_division_of_rational_creatures_distinguishes_a_wholly_spiritual_exemplar_from_a_human_with_a_spiritual_power
    (Person : Type)
    (angel human : Person)
    (rational spiritualPart whollySpiritual embodied beatitude : Person → Prop)
    (angelic : rational angel ∧ whollySpiritual angel)
    (humanity : rational human ∧ spiritualPart human ∧ embodied human)
    (purity : ∀ x, whollySpiritual x → ¬ embodied x)
    (endRule : ∀ x, rational x → beatitude x)
    : (beatitude angel ∧ beatitude human) ∧ ((whollySpiritual angel ∧ ¬ whollySpiritual human) ∧ ¬ (∀ x, rational x → whollySpiritual x)) := by
  have h := Lombard.an_angel_and_a_human_share_the_rational_end_while_only_the_human_whole_includes_a_body angel human rational spiritualPart whollySpiritual embodied beatitude angelic humanity purity endRule
  exact ⟨h.1,h.2.1,fun all => h.2.1.2 (all _ humanity.1)⟩

/-- ST I. 50.1, co. Intellect, images and the report about the Sadducees. -/
theorem the_limits_of_imagination_warrant_a_limit_on_being_only_if_its_objects_exhaust_what_can_be_known
    (Kind : Type)
    (object : Kind)
    (knowable imaginable body : Kind → Prop)
    (instanceData : knowable object ∧ ¬ body object)
    (representation : ∀ x, imaginable x → body x)
    : (knowable object ∧ ¬ imaginable object) ∧ ¬ (∀ x, knowable x → imaginable x) := by
  have no := fun h => instanceData.2 (representation _ h)
  exact ⟨⟨instanceData.1,no⟩,fun all => no (all _ instanceData.1)⟩

/-- ST I. 50.1, ad 1 Why the tepid can be called cold. -/
theorem a_middle_degree_can_be_described_from_both_extremes_without_being_either_extreme
    (cold tepid hot : Nat)
    (order : cold < tepid ∧ tepid < hot)
    : (cold < hot ∧ tepid ≠ cold) ∧ (tepid ≠ hot ∧ cold ≠ hot) := by omega

/-- ST I. 50.1, ad 2 Perpetual intellectual activity as a kind of motion. -/
theorem a_perpetually_exercised_act_of_understanding_does_not_require_alternation_between_potency_and_act
    (Kind : Type)
    (now : Kind)
    (understands : Kind → Prop)
    (beginsAfter : Kind → Kind → Prop)
    (active : ∀ t, understands t)
    (change : ∀ t u, beginsAfter u t → ¬ understands t ∧ understands u)
    : understands now ∧ ¬ (∃ t u, beginsAfter u t) := by
  exact ⟨active _,fun ⟨t,u,h⟩ => (change _ _ h).1 (active t)⟩

/-- ST I. 50.1, ad 3 Essence, presence and dimensional enclosure. -/
theorem a_created_spirit_can_be_present_for_its_mission_at_one_place_without_being_extended_through_bodily_dimensions
    (Person Kind : Type)
    (angel : Person)
    (here elsewhere : Kind)
    (present : Person → Kind → Prop)
    (extended : Person → Prop)
    (ministry : present angel here)
    (absent : ¬ present angel elsewhere)
    (spirit : ¬ extended angel)
    : ((∃ p q, present angel p ∧ ¬ present angel q) ∧ ¬ extended angel) ∧ ¬ (∀ x, (∃ p q, present x p ∧ ¬ present x q) → extended x) := by
  have h := Lombard.a_created_spirit_can_be_locally_limited_without_bodily_dimensions angel here elsewhere present extended ministry absent spirit
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 50.1, ad 3 The context of Ambrose’s words on the invisible creature. -/
theorem the_angel_can_be_limited_in_essence_without_spatial_enclosure_while_the_unrestricted_spirit_is_excluded_from_the_created_class
    (Person : Type)
    (angel spirit : Person)
    (created boundedByNature enclosedByPlace unrestrictedPower : Person → Prop)
    (creature : created angel)
    (finiteNature : ∀ x, created x → boundedByNature x)
    (invisible : ¬ enclosedByPlace angel)
    (unlimited : unrestrictedPower spirit)
    (powerLimit : ∀ x, boundedByNature x → ¬ unrestrictedPower x)
    : ((boundedByNature angel ∧ ¬ enclosedByPlace angel) ∧ ¬ created spirit) ∧ angel ≠ spirit := by
  have h := Lombard.the_invisible_creatures_limit_of_nature_does_not_require_spatial_enclosure_while_the_spirits_power_excludes_a_creaturely_nature angel spirit created boundedByNature enclosedByPlace unrestrictedPower creature finiteNature invisible unlimited powerLimit
  exact ⟨⟨h.1,h.2.2⟩,fun e => h.2.2 (e ▸ creature)⟩

end Aquinas.Prima
