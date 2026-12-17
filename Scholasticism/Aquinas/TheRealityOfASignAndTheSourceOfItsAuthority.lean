import Scholasticism.Aquinas.TheFirstOccasionAndTheImmediateSourceOfAFault

namespace Aquinas.Prima

/-- ST I. 114.4, arg. 1 The proposed argument from the strongest case. -/
theorem the_inference_from_a_lying_sign_at_the_peak_of_power_to_the_unreality_of_every_lesser_effect_requires_two_further_premises
    (Season : Type)
    (peak : Season)
    (realEffect lying : Season → Prop)
    (paul : lying peak)
    (proposedSense : ∀ t, lying t → ¬ realEffect t)
    (maximality : ∀ t, realEffect t → realEffect peak)
    : (¬ realEffect peak) ∧ (∀ t, ¬ realEffect t) := by
  have h := proposedSense _ paul
  exact ⟨h,fun t e => h (maximality _ e)⟩

/-- ST I. 114.4, arg. 2 The range of Augustine’s denial. -/
theorem exclusion_of_the_human_to_animal_conversion_only_excludes_all_real_changes_if_every_such_change_requires_that_kind_of_power
    (Change : Type)
    (alleged other : Change)
    (canEffect bodily : Change → Prop)
    (limit : ¬ canEffect alleged)
    (ordinary : bodily other ∧ canEffect other)
    : (bodily other ∧ other ≠ alleged) ∧ ¬ (∀ c, bodily c → canEffect c → canEffect alleged) := by
  exact ⟨⟨ordinary.1,fun e => limit (e ▸ ordinary.2)⟩,fun rule => limit (rule _ ordinary.1 ordinary.2)⟩

/-- ST I. 114.4, arg. 3 What must a sign show to confirm preaching?. -/
theorem the_same_visible_mark_cannot_decide_between_opposed_assertions_by_its_appearance_alone
    (Token Appearance : Type)
    (preaching imposture : Token)
    (visible : Token → Appearance)
    (reliable : Token → Prop)
    (sameMark : visible preaching = visible imposture)
    (claims : reliable preaching ∧ ¬ reliable imposture)
    : preaching ≠ imposture ∧ ¬ (∀ x y, visible x = visible y → reliable x → reliable y) := by
  exact ⟨fun e => claims.2 (e ▸ claims.1),fun rule => claims.2 (rule _ _ sameMark claims.1)⟩

/-- ST I. 114.4, s. c. The witnesses to similarities in Exodus. -/
theorem the_magicians_and_moses_can_produce_visibly_similar_results_without_it_following_that_all_saints_have_the_magicians_power
    (Agent Sign : Type)
    (magus moses israelite : Agent)
    (sign : Sign)
    (canShow : Agent → Sign → Prop)
    (faithful : Agent → Prop)
    (exodus : canShow magus sign ∧ canShow moses sign)
    (people : faithful israelite ∧ ¬ canShow israelite sign)
    : (∃ x, faithful x ∧ ¬ canShow x sign) ∧ (canShow moses sign ∧ ¬ (∀ x, faithful x → canShow x sign)) := by
  exact ⟨⟨israelite,people⟩,exodus.2,fun all => people.2 (all _ people.1)⟩

/-- ST I. 114.4, co. Job’s wind and the two ranges of wonder. -/
theorem the_storm_in_job_can_be_real_and_wonderful_to_a_human_observer_while_falling_within_created_power
    (Agent Event : Type)
    (actor : Agent)
    (storm : Event)
    (produces : Agent → Event → Prop)
    (withinCreated real proper exceedsObserver : Event → Prop)
    (narrative : produces actor storm)
    (creature : ∀ e, produces actor e → withinCreated e)
    (destruction : real storm)
    (definitionOfMiracle : ∀ e, proper e → ¬ withinCreated e)
    (observer : exceedsObserver storm)
    : (real storm ∧ exceedsObserver storm ∧ ¬ proper storm) ∧ ¬ (∀ e, real e → exceedsObserver e → proper e) := by
  have h := a_real_effect_of_a_demon_can_fall_short_of_miracle Agent Event actor storm produces withinCreated real proper narrative creature destruction definitionOfMiracle
  exact ⟨⟨h.1,observer,h.2⟩,fun all => h.2 (all _ h.1 observer)⟩

/-- ST I. 114.4, ad 1 The two readings of signs of falsehood. -/
theorem a_lying_sign_can_mislead_by_creating_a_false_appearance_or_by_inviting_an_untrue_conclusion_from_a_real_event
    (Event : Type)
    (apparition wonder : Event)
    (real deceives falseInference : Event → Prop)
    (illusion : ¬ real apparition ∧ deceives apparition)
    (occurrence : real wonder ∧ falseInference wonder)
    (inference : ∀ e, falseInference e → deceives e)
    : (deceives apparition ∧ deceives wonder ∧ apparition ≠ wonder) ∧ ¬ (∀ e, deceives e → ¬ real e) := by
  have w := inference _ occurrence.2
  exact ⟨⟨illusion.2,w,fun e => illusion.1 (e ▸ occurrence.1)⟩,fun h => h _ w occurrence.1⟩

/-- ST I. 114.4, ad 2 The limits of the physical premise. -/
theorem applying_a_natural_cause_can_produce_an_actual_change_while_an_apparent_change_beyond_its_range_requires_another_account
    (Change : Type)
    (reachable metamorphosis : Change)
    (canOccur realisedByCreature appears : Change → Prop)
    (work : realisedByCreature reachable)
    (range : ∀ x, realisedByCreature x → canOccur x)
    (report : appears metamorphosis)
    (boundary : ¬ canOccur metamorphosis)
    : (canOccur reachable ∧ reachable ≠ metamorphosis) ∧ (appears metamorphosis ∧ ¬ realisedByCreature metamorphosis) ∧ ¬ (∀ x, appears x → realisedByCreature x) := by
  have r := range _ work
  have n := fun h => boundary (range _ h)
  exact ⟨⟨r,fun e => boundary (e ▸ r)⟩,⟨report,n⟩,fun all => n (all _ report)⟩

/-- ST I. 114.4, ad 2 An inner image and an outward likeness. -/
theorem an_image_with_the_same_visible_content_can_appear_to_two_people_without_the_inner_image_itself_becoming_a_body
    (Image Viewer Shape : Type)
    (inner outer : Image)
    (first other : Viewer)
    (bearer : Image → Viewer)
    (content : Image → Shape)
    (subjects : bearer inner = first ∧ bearer outer = other)
    (persons : first ≠ other)
    (likeness : content inner = content outer)
    : (content inner = content outer ∧ inner ≠ outer) ∧ ¬ (∀ x y, content x = content y → x = y) := by
  have n : inner ≠ outer := fun e => persons (subjects.1.symm.trans ((congrArg bearer e).trans subjects.2))
  exact ⟨⟨likeness,n⟩,fun h => n (h _ _ likeness)⟩

/-- ST I. 114.4, ad 3 The aim and the title. -/
theorem the_public_command_and_the_intended_glory_supply_two_distinct_differences_between_visibly_similar_works
    (Act Appearance Title End : Type)
    (pact prayer misuse : Act)
    (visible : Act → Appearance)
    (warrant : Act → Title)
    (aim : Act → End)
    (same : visible pact = visible prayer)
    (titles : warrant pact ≠ warrant prayer)
    (usurpation : warrant misuse ≠ warrant prayer)
    (goals : aim pact ≠ aim prayer)
    : (pact ≠ prayer ∧ warrant pact ≠ warrant prayer ∧ aim pact ≠ aim prayer) ∧ ¬ (∀ a b, visible a = visible b → warrant a = warrant b) := by
  have h := a_similar_visible_result_can_be_sought_by_private_pact_or_under_public_authority_without_equating_the_two_titles Act Appearance Title pact prayer misuse visible warrant same titles usurpation
  exact ⟨⟨h.1.1,titles,goals⟩,h.2⟩

end Aquinas.Prima
