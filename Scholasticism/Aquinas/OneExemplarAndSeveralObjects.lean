import Scholasticism.Aquinas.TheReachOfKnowledgeThroughACause

namespace Aquinas.Prima

/-- ST I. 12.9, arg. 1 The pupil and the color. -/
theorem inferring_a_separate_created_species_for_each_creature_requires_a_specific_account_of_assimilation
    (Kind : Type)
    (creature : Kind)
    (known assimilated properSpecies : Kind → Prop)
    (act : known creature)
    (cognition : ∀ k, known k → assimilated k)
    (eyeAnalogy : ∀ k, assimilated k → properSpecies k)
    : properSpecies creature := eyeAnalogy _ (cognition _ act)

/-- ST I. 12.9, arg. 2 Paul’s recollection. -/
theorem from_a_retained_image_after_rapture_to_an_image_during_it_requires_a_temporal_bridge
    (Kind : Type)
    (heard : Kind)
    (recalls laterImage usedDuring : Kind → Prop)
    (paul : recalls heard)
    (retention : ∀ k, recalls k → laterImage k)
    (temporalBridge : ∀ k, laterImage k → usedDuring k)
    : laterImage heard ∧ usedDuring heard := ⟨retention _ paul,temporalBridge _ (retention _ paul)⟩

/-- ST I. 12.9, s. c. One medium for the mirror and what appears in it. -/
theorem the_mirror_argument_locates_the_common_form_in_the_mirror_and_its_disclosed_contents
    (Kind : Type)
    (mirror content essence : Kind)
    (medium : Kind → Kind)
    (appearsIn : Kind → Kind → Prop)
    (object : medium mirror = essence)
    (contentFound : appearsIn content mirror)
    (common : ∀ k m, appearsIn k m → medium k = medium m)
    : medium content = essence := (common _ _ contentFound).trans object

/-- ST I. 12.9, co. The man and his image. -/
theorem a_knower_may_encounter_the_same_person_in_person_or_in_a_portrait_under_two_distinct_forms
    (Kind : Type)
    (direct portrait person : Kind)
    (intended immediateForm : Kind → Kind)
    (referent : intended direct = person ∧ intended portrait = person)
    (media : immediateForm direct ≠ immediateForm portrait)
    : intended direct = intended portrait ∧ direct ≠ portrait := ⟨referent.1.trans referent.2.symm,fun e => media (congrArg immediateForm e)⟩

/-- ST I. 12.9, ad 1 The exemplar and the intellect’s assimilation. -/
theorem union_with_the_exemplar_supplies_assimilation_to_each_content_actually_seen_there
    (Person Kind : Type)
    (essence : Kind)
    (seen : Person → Prop)
    (likenessIn medium : Person → Kind → Prop)
    (joined : Kind → Prop)
    (assimilated : Person → Prop)
    (union : joined essence)
    (exemplars : ∀ x, seen x → likenessIn x essence)
    (knownThrough : ∀ x f, likenessIn x f → joined f → medium x f)
    (participation : ∀ x, medium x essence → assimilated x)
    : ∀ x, seen x → medium x essence ∧ assimilated x := by intro x h; have m := things_seen_in_the_word_share_one_medium Person Kind essence seen medium likenessIn joined union exemplars knownThrough x h; exact ⟨m,participation _ m⟩

/-- ST I. 12.9, ad 2 Gold, a mountain and Paul’s memory. -/
theorem producing_a_later_species_from_an_earlier_act_does_not_make_the_later_species_its_original_medium
    (Kind : Type)
    (rapture memory essence createdImage : Kind)
    (sourceOf : Kind → Kind → Prop)
    (medium : Kind → Kind)
    (formation : sourceOf rapture memory)
    (original : medium rapture = essence)
    (later : medium memory = createdImage)
    (distinction : essence ≠ createdImage)
    : sourceOf rapture memory ∧ medium rapture ≠ medium memory := ⟨formation,fun e => distinction (original.symm.trans (e.trans later))⟩

/-- ST I. 12.10, arg. 1 Many things known and one thing understood. -/
theorem aristotles_one_actual_intellection_excludes_two_objects_only_if_each_requires_an_act_of_its_own
    (Kind : Type)
    (first second : Kind)
    (simultaneous : Kind → Kind → Prop)
    (distinct : first ≠ second)
    (senseOfOne : ∀ x y, simultaneous x y → x = y)
    : ¬ simultaneous first second := fun h => distinct (senseOfOne _ _ h)

/-- ST I. 12.10, arg. 2 Augustine on temporal movement of spirits. -/
theorem a_temporal_rule_for_all_angelic_intellection_would_include_what_angels_see_in_the_word
    (Kind : Type)
    (act : Kind)
    (inWord angelic temporal successive : Kind → Prop)
    (instanceGiven : inWord act ∧ angelic act)
    (extension : ∀ k, angelic k → temporal k)
    (timeOrder : ∀ k, temporal k → successive k)
    : inWord act ∧ successive act := ⟨instanceGiven.1,timeOrder _ (extension _ instanceGiven.2)⟩

/-- ST I. 12.10, s. c. The promised single view. -/
theorem augustines_single_view_excludes_the_shifting_of_attention_between_these_contents
    (Kind : Type)
    (first second : Kind)
    (withinVision : Kind → Prop)
    (singleView shifts : Kind → Kind → Prop)
    (pair : withinVision first ∧ withinVision second)
    (augustine : ∀ x y, withinVision x → withinVision y → singleView x y)
    (unity : ∀ x y, singleView x y → ¬ shifts x y)
    : singleView first second ∧ ¬ shifts first second := by have h := augustine _ _ pair.1 pair.2; exact ⟨h,unity _ _ h⟩

/-- ST I. 12.10, s. c. Augustine’s conditional and its conclusion. -/
theorem augustines_reservation_does_not_make_a_transformed_creature_equal_to_the_creator
    (Person : Type)
    (p : Person)
    (created grantedView receivedForm equalsDivine : Person → Prop)
    (subjectCreated : created p)
    (transformation : ∀ q, created q → grantedView q → receivedForm q)
    (inequality : ∀ q, receivedForm q → ¬ equalsDivine q)
    (enduring : ∀ q, created q → ¬ grantedView q → ¬ equalsDivine q)
    : ¬ equalsDivine p := by by_cases h : grantedView p; exact inequality _ (transformation _ subjectCreated h); exact enduring _ subjectCreated h

/-- ST I. 12.10, co. From one form to a common act. -/
theorem the_one_essence_from_article_nine_supplies_the_common_form_for_simultaneous_vision
    (Person Kind : Type)
    (essence : Kind)
    (seen : Person → Prop)
    (medium likenessIn : Person → Kind → Prop)
    (joined : Kind → Prop)
    (together : Person → Person → Prop)
    (union : joined essence)
    (exemplars : ∀ x, seen x → likenessIn x essence)
    (presence : ∀ x f, likenessIn x f → joined f → medium x f)
    (oneAct : ∀ f x y, medium x f → medium y f → together x y)
    : ∀ x y, seen x → seen y → together x y := objects_seen_together_in_the_word Person Kind essence seen medium together (things_seen_in_the_word_share_one_medium Person Kind essence seen medium likenessIn joined union exemplars presence) oneAct

/-- ST I. 12.10, ad 1 Animal and rational, wall and roof. -/
theorem wall_and_roof_can_be_understood_under_one_form_of_house
    (Kind : Type)
    (wall roof house : Kind)
    (underForm jointly : Kind → Kind → Prop)
    (houseForm : underForm wall house ∧ underForm roof house)
    (different : wall ≠ roof)
    (whole : ∀ f x y, underForm x f → underForm y f → jointly x y)
    : jointly wall roof ∧ ¬ (∀ x y, jointly x y → x = y) := by have h := whole _ _ _ houseForm.1 houseForm.2; exact ⟨h,fun all => different (all _ _ h)⟩

/-- ST I. 12.10, ad 2 The two modes of angelic knowledge. -/
theorem successive_natural_acts_and_joint_vision_in_the_word_can_belong_to_one_angel_under_distinct_modes
    (Kind : Type)
    (natural beatific angel : Kind)
    (subject : Kind → Kind)
    (successive : Kind → Prop)
    (oneAngel : subject natural = angel ∧ subject beatific = angel)
    (diverse : successive natural ∧ ¬ successive beatific)
    : subject natural = subject beatific ∧ natural ≠ beatific := ⟨oneAngel.1.trans oneAngel.2.symm,fun e => diverse.2 (e ▸ diverse.1)⟩

end Aquinas.Prima
