import Scholasticism.Aquinas.MaterialConstitutionAndTheReceptivityOfIntellect

namespace Aquinas.Prima

/-- ST I. 75.6, arg. 1 Ecclesiastes on human beings and beasts. -/
theorem shared_bodily_generation_breath_and_death_support_a_common_fate_of_souls_only_under_an_extension_from_body_to_soul
    (Kind : Type)
    (human beast : Kind)
    (fromEarth breathes mortalSoul : Kind → Prop)
    (birth : fromEarth human ∧ fromEarth beast)
    (breath : breathes human ∧ breathes beast)
    (animal : mortalSoul beast)
    (transfer : ∀ x y, fromEarth x → fromEarth y → breathes x → breathes y → mortalSoul x → mortalSoul y)
    : mortalSoul human ∧ mortalSoul beast := by
  exact ⟨transfer _ _ birth.2 birth.1 breath.2 breath.1 animal,animal⟩

/-- ST I. 75.6, arg. 2 The two claims in Wisdom 2. -/
theorem creation_from_nothing_yields_a_future_of_nonexistence_only_if_origin_settles_the_end_and_the_possibility_is_realized
    (Kind : Type)
    (body soul : Kind)
    (fromNothing canCease willCease : Kind → Prop)
    (origin : fromNothing body ∧ fromNothing soul)
    (correspondence : ∀ x, fromNothing x → canCease x)
    (prediction : ∀ x, canCease x → willCease x)
    : (canCease body ∧ canCease soul) ∧ willCease body ∧ willCease soul := by
  have l := correspondence _ origin.1
  have r := correspondence _ origin.2
  exact ⟨⟨l,r⟩,prediction _ l,prediction _ r⟩

/-- ST I. 75.6, arg. 3 An image and an existing subject. -/
theorem postmortem_thought_would_be_impossible_if_every_proper_act_still_required_a_bodily_image
    (Kind : Type)
    (separated : Kind)
    (hasBody hasImage understands existsAt : Kind → Prop)
    (death : ¬ hasBody separated)
    (organ : ∀ t, hasImage t → hasBody t)
    (images : ∀ t, understands t → hasImage t)
    (operation : ∀ t, existsAt t → understands t)
    : ¬ understands separated ∧ ¬ existsAt separated := by
  have n := fun act => death (organ _ (images _ act))
  exact ⟨n,fun h => n (operation _ h)⟩

/-- ST I. 75.6, s. c. The two classes of living beings in Dionysius. -/
theorem dionysiuss_distribution_of_life_from_the_good_distinguishes_the_indestructible_life_of_souls_from_an_animals_share_in_life
    (Kind : Type)
    (human brute : Kind)
    (livesFromGood intellectual dies : Kind → Prop)
    (souls : livesFromGood human ∧ intellectual human)
    (life : ∀ x, intellectual x → ¬ dies x)
    (animals : livesFromGood brute ∧ dies brute)
    : ((livesFromGood human ∧ ¬ dies human) ∧ (livesFromGood brute ∧ dies brute)) ∧ ¬ (∀ x, livesFromGood x → ¬ dies x) := by
  exact ⟨⟨⟨souls.1,life _ souls.2⟩,animals⟩,fun all => all _ animals.1 animals.2⟩

/-- ST I. 75.6, co. What can perish incidentally. -/
theorem a_subsistent_principle_of_understanding_cannot_perish_merely_through_the_death_of_another_subject
    (Person Kind : Type)
    (soul : Person)
    (bodily byOrgan ownAct subsists perishesIncidentally : Person → Prop)
    (canKnow : Person → Kind → Prop)
    (range : ∀ x, canKnow soul x)
    (obstruction : ∀ p, bodily p ∨ byOrgan p → (∃ x, ¬ canKnow p x))
    (properAct : ∀ p, ¬ byOrgan p → ownAct p)
    (being : ∀ p, ownAct p → subsists p)
    (incident : ∀ p, perishesIncidentally p → ¬ subsists p)
    : (ownAct soul ∧ subsists soul) ∧ ¬ perishesIncidentally soul := by
  have h := the_way_of_operating_supports_subsistence_when_intellect_has_an_act_which_the_body_does_not_share_as_its_organ Person Kind soul bodily byOrgan ownAct subsists canKnow range obstruction properAct being
  exact ⟨h.2,fun loss => incident _ loss h.2.2⟩

/-- ST I. 75.6, co. Separation from a form. -/
theorem the_direct_corruption_of_a_subsisting_form_would_require_a_recipient_from_which_the_form_could_be_separated
    (Kind : Type)
    (soul : Kind)
    (subsistentForm corruptible losesForm material dependent : Kind → Prop)
    (subject : subsistentForm soul)
    (created : dependent soul)
    (corruption : ∀ x, corruptible x → losesForm x)
    (separation : ∀ x, losesForm x → material x)
    (simplicity : ∀ x, subsistentForm x → ¬ material x)
    : (dependent soul ∧ ¬ corruptible soul) ∧ ¬ (∀ x, dependent x → corruptible x) := by
  exact a_subsistent_angelic_form_has_no_material_subject_from_which_its_form_could_be_separated Kind soul subsistentForm corruptible losesForm material dependent subject created corruption separation simplicity

/-- ST I. 75.6, co. The account granting spiritual matter. -/
theorem one_science_can_receive_the_accounts_of_opposites_together_even_if_the_opposed_qualities_cannot_be_present_together_bodily
    (Person Kind : Type)
    (intellect : Person)
    (hot cold : Kind)
    (knows : Person → Kind → Prop)
    (expels : Kind → Kind → Prop)
    (corruptible : Person → Prop)
    (science : knows intellect hot ∧ knows intellect cold)
    (incompatible : ∀ x y, expels x y → ¬ (knows intellect x ∧ knows intellect y))
    (route : corruptible intellect → (∃ x y, knows intellect x ∧ knows intellect y ∧ expels x y))
    : ¬ expels hot cold ∧ ¬ corruptible intellect := by
  refine ⟨fun h => incompatible _ _ h science,?_⟩
  intro c
  obtain ⟨x,y,h,k,e⟩ := route c
  exact incompatible _ _ e ⟨h,k⟩

/-- ST I. 75.6, co. A sign from natural appetite. -/
theorem the_sign_from_the_desire_to_remain_depends_on_understanding_being_across_all_times_and_on_natural_desire_reaching_its_object
    (Person : Type)
    (soul : Person)
    (graspsBeing desiresBeing lives : Person → Nat → Prop)
    (range : ∀ t, graspsBeing soul t)
    (appetite : (∀ t, graspsBeing soul t) → (∀ t, desiresBeing soul t))
    (fulfillment : ∀ p, (∀ t, desiresBeing p t) → (∀ t, lives p t))
    : (∀ t, desiresBeing soul t) ∧ ¬ (∃ t, ¬ lives soul t) := by
  have wants := appetite range
  exact ⟨wants,fun ⟨t,ceases⟩ => ceases (fulfillment _ wants t)⟩

/-- ST I. 75.6, ad 1 Genesis and the closing judgment of Ecclesiastes. -/
theorem agreement_in_earthly_origin_breath_and_bodily_death_is_consistent_with_different_origins_and_destinies_for_the_souls
    (Kind : Type)
    (human brute : Kind)
    (earthlyBody breathes bodilyDeath intelligent livingSoul : Kind → Prop)
    (common : ∀ x, earthlyBody x ∧ breathes x ∧ bodilyDeath x)
    (mind : intelligent human ∧ ¬ intelligent brute)
    (continuance : ∀ x, livingSoul x ↔ intelligent x)
    : ((bodilyDeath human ∧ bodilyDeath brute) ∧ (livingSoul human ∧ ¬ livingSoul brute)) ∧ ¬ (∀ x y, breathes x → breathes y → (livingSoul x ↔ livingSoul y)) := by
  have h := (continuance _).2 mind.1
  have n := fun b => mind.2 ((continuance _).1 b)
  exact ⟨⟨⟨(common _).2.2,(common _).2.2⟩,h,n⟩,fun all => n ((all _ _ (common _).2.1 (common _).2.1).1 h)⟩

/-- ST I. 75.6, ad 1 Who speaks in the two scriptural books. -/
theorem the_speakers_explicitly_introduced_in_wisdom_are_a_model_for_aquinass_inference_about_the_voice_in_ecclesiastes
    (Kind : Type)
    (earlier closing : Kind)
    (reported adopted deniesReturn affirmsReturn : Kind → Prop)
    (text : reported earlier ∧ deniesReturn earlier)
    (judgment : adopted closing ∧ affirmsReturn closing)
    (consistency : ∀ x y, deniesReturn x → affirmsReturn y → adopted y → ¬ adopted x)
    : (reported earlier ∧ ¬ adopted earlier) ∧ adopted closing ∧ earlier ≠ closing := by
  have n := consistency _ _ text.2 judgment.2 judgment.1
  exact ⟨⟨text.1,n⟩,judgment.1,fun e => n (e ▸ judgment.1)⟩

/-- ST I. 75.6, ad 2 Active power and an intrinsic potency. -/
theorem a_creator_can_withhold_conservation_even_when_the_creature_has_no_internal_disposition_to_dissolve
    (Person Kind : Type)
    (soul : Person)
    (sustained existsAt : Person → Kind → Prop)
    (contrary materialPotency intrinsicallyCorruptible : Person → Prop)
    (conservation : ∀ t, existsAt soul t → sustained soul t)
    (matter : ¬ contrary soul ∧ ¬ materialPotency soul)
    (analysis : ∀ x, intrinsicallyCorruptible x → contrary x ∨ materialPotency x)
    : (∀ t, ¬ sustained soul t → ¬ existsAt soul t) ∧ ¬ intrinsicallyCorruptible soul := by
  exact dependence_on_continued_causation_and_the_absence_of_an_internal_principle_of_dissolution_are_compatible Person Kind soul sustained existsAt contrary materialPotency intrinsicallyCorruptible conservation matter analysis

/-- ST I. 75.6, ad 3 Operation indexed to the state of the soul. -/
theorem the_image_requirement_for_thought_in_union_is_compatible_with_a_different_mode_of_thinking_after_separation
    (Kind : Type)
    (joined separated : Kind)
    (embodied thinks usesImage : Kind → Prop)
    (first : embodied joined ∧ thinks joined)
    (images : ∀ t, embodied t → thinks t → usesImage t)
    (second : thinks separated ∧ ¬ usesImage separated)
    : ((thinks joined ∧ usesImage joined) ∧ (thinks separated ∧ ¬ usesImage separated)) ∧ ¬ (∀ t, thinks t → usesImage t) := by
  exact ⟨⟨⟨first.2,images _ first.1 first.2⟩,second⟩,fun all => second.2 (all _ second.1)⟩

end Aquinas.Prima
