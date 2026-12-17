import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments
import Scholasticism.Aquinas.SightInTheFleshAndIntellectualElevation

namespace Aquinas.Prima

/-- ST I. 12.5, arg. 1 Can light make divine light visible?. -/
theorem the_self_luminous_object_excludes_only_a_light_needed_to_make_that_object_visible
    (Kind : Type)
    (vision : Kind)
    (needsCreatedLight needsObjectLit : Kind → Prop)
    (luminous : ¬ needsObjectLit vision)
    (transfer : ∀ v, needsCreatedLight v → needsObjectLit v)
    : ¬ needsCreatedLight vision := fun h => luminous (transfer _ h)

/-- ST I. 12.5, arg. 2 The sense of through a medium. -/
theorem an_intervening_representative_medium_would_exclude_the_immediacy_of_essential_vision
    (Kind : Type)
    (act : Kind)
    (throughLight throughRepresentation immediate : Kind → Prop)
    (light : throughLight act)
    (intervenes : ∀ k, throughLight k → throughRepresentation k)
    (indirect : ∀ k, throughRepresentation k → ¬ immediate k)
    : ¬ immediate act := indirect _ (intervenes _ light)

/-- ST I. 12.5, arg. 3 A conjectured creature. -/
theorem a_species_for_which_the_light_was_natural_would_be_a_counterexample_to_the_universal_need_for_a_superadded_light
    (Person : Type)
    (created naturallyHasLight needsSuperaddition : Person → Prop)
    (possibilityCase : ∃ p, created p ∧ naturallyHasLight p)
    (naturalSuffices : ∀ p, naturallyHasLight p → ¬ needsSuperaddition p)
    : ¬ (∀ p, created p → needsSuperaddition p) := by obtain ⟨p,c,n⟩ := possibilityCase; exact fun all => naturalSuffices _ n (all _ c)

/-- ST I. 12.5, s. c. In your light we shall see light. -/
theorem the_psalm_locates_the_seers_vision_in_a_light_belonging_to_god
    (Person : Type)
    (singer : Person)
    (promisedVision seesInDivineLight : Person → Prop)
    (promise : promisedVision singer)
    (psalmReading : ∀ p, promisedVision p → seesInDivineLight p)
    : ∃ p, promisedVision p ∧ seesInDivineLight p := ⟨singer,promise,psalmReading _ promise⟩

/-- ST I. 12.5, co. From an elevated act to a real disposition. -/
theorem the_disposition_for_a_supernatural_act_yields_a_participated_light_and_likeness_in_the_blessed
    (Person Kind : Type)
    (created sees beyond likeGod : Person → Prop)
    (gift light : Person → Kind → Prop)
    (excess : ∀ p, created p → beyond p)
    (disposition : ∀ p, sees p → beyond p → (∃ k, gift p k))
    (illumination : ∀ p k, gift p k → light p k)
    (likeness : ∀ p k, light p k → likeGod p)
    : ∀ p, created p → sees p → (∃ k, gift p k ∧ light p k ∧ likeGod p) := by intro p c s; obtain ⟨k,g,l⟩ := vision_requires_superadded_light Person Kind created sees beyond gift light excess disposition illumination p c s; exact ⟨k,g,l,likeness _ _ l⟩

/-- ST I. 12.5, ad 1 Which capacity is strengthened?. -/
theorem the_gift_can_increase_the_seers_power_while_the_object_is_already_intelligible
    (Kind : Type)
    (gift : Kind)
    (strengthens makesObjectIntelligible : Kind → Prop)
    (recipient : strengthens gift)
    (intrinsic : ¬ makesObjectIntelligible gift)
    : (∃ k, strengthens k) ∧ ¬ (∀ k, strengthens k → makesObjectIntelligible k) := ⟨⟨gift,recipient⟩,fun all => intrinsic (all _ recipient)⟩

/-- ST I. 12.5, ad 2 The medium under which the act occurs. -/
theorem a_medium_under_which_the_intellect_sees_is_consistent_with_an_immediate_object
    (Kind : Type)
    (act : Kind)
    (underLight immediate interposedImage : Kind → Prop)
    (vision : underLight act ∧ immediate act)
    (immediacy : ∀ k, immediate k → ¬ interposedImage k)
    : (∃ k, underLight k ∧ immediate k) ∧ ¬ (∀ k, underLight k → interposedImage k) := ⟨⟨act,vision⟩,fun all => immediacy _ vision.2 (all _ vision.1)⟩

/-- ST I. 12.5, ad 3 The analogy of the disposition to fire. -/
theorem the_disposition_can_be_participated_by_a_creature_without_being_natural_to_it
    (Person : Type)
    (recipient : Person)
    (created divineByNature naturallyLuminous likeGod : Person → Prop)
    (gift : created recipient ∧ likeGod recipient)
    (disposition : ∀ p, naturallyLuminous p → divineByNature p)
    (distinction : ∀ p, created p → ¬ divineByNature p)
    : likeGod recipient ∧ ¬ naturallyLuminous recipient := ⟨gift.2,fun n => distinction _ gift.1 (disposition _ n)⟩

/-- ST I. 12.6, arg. 1 One object in John’s promise. -/
theorem uniformity_of_the_object_gives_equal_vision_only_under_an_added_rule_for_the_subject
    (Person Kind : Type)
    (first second : Person)
    (objectOf : Person → Kind)
    (degree : Person → Nat)
    (same : objectOf first = objectOf second)
    (transfer : ∀ x y, objectOf x = objectOf y → degree x = degree y)
    : degree first = degree second := transfer _ _ same

/-- ST I. 12.6, arg. 2 Augustine on understanding a single thing. -/
theorem the_augustinian_maxim_yields_uniform_clarity_if_every_intellectual_vision_of_one_thing_has_equal_depth
    (Person Kind : Type)
    (first second : Person)
    (god : Kind)
    (understands : Person → Kind → Prop)
    (clarity : Person → Nat)
    (sameObject : understands first god ∧ understands second god)
    (maxim : ∀ x y k, understands x k → understands y k → clarity x = clarity y)
    : clarity first = clarity second := maxim _ _ _ sameObject.1 sameObject.2

/-- ST I. 12.6, arg. 3 The alternative between object and faculty. -/
theorem the_objection_about_natural_angelic_superiority_requires_an_exhaustive_account_of_unequal_vision
    (unequal varyingImages unequalFaculty differentNaturalRank contraryToPromise : Prop)
    (division : unequal → varyingImages ∨ unequalFaculty)
    (sameObject : ¬ varyingImages)
    (nativeOnly : unequalFaculty → differentNaturalRank)
    (promise : differentNaturalRank → contraryToPromise)
    : unequal → contraryToPromise := fun h => (division h).elim (fun v => False.elim (sameObject v)) (fun f => promise (nativeOnly f))

/-- ST I. 12.6, s. c. Different stars in glory. -/
theorem uniform_vision_would_force_uniform_glory_on_the_joint_reading_of_john_and_paul
    (Person : Type)
    (first second : Person)
    (measureVision measureGlory : Person → Nat)
    (paul : measureGlory first ≠ measureGlory second)
    (john : ∀ x y, measureVision x = measureVision y → measureGlory x = measureGlory y)
    : measureVision first ≠ measureVision second := fun e => paul (john _ _ e)

/-- ST I. 12.6, co. Charity and the measure of vision. -/
theorem unequal_charity_yields_both_a_clearer_vision_and_a_greater_beatitude_under_the_stated_order
    (Person : Type)
    (first second : Person)
    (moreCharity moreDesire moreLight clearerVision happier : Person → Person → Prop)
    (pair : moreCharity first second)
    (love : ∀ x y, moreCharity x y → moreDesire x y)
    (readiness : ∀ x y, moreDesire x y → moreLight x y)
    (power : ∀ x y, moreLight x y → clearerVision x y)
    (finalEnd : ∀ x y, clearerVision x y → happier x y)
    : clearerVision first second ∧ happier first second := by have v := charity_and_degrees_of_vision Person moreCharity moreDesire moreLight clearerVision love readiness power first second pair; exact ⟨v,finalEnd _ _ v⟩

/-- ST I. 12.6, ad 1 What the adverb modifies. -/
theorem two_knowers_may_see_the_same_object_as_it_is_without_equal_measures_of_vision
    (Person Kind : Type)
    (first second : Person)
    (objectOf : Person → Kind)
    (degree : Person → Nat)
    (one : objectOf first = objectOf second)
    (different : degree first ≠ degree second)
    : ¬ (∀ x y, objectOf x = objectOf y → degree x = degree y) := fun all => different (all _ _ one)

/-- ST I. 12.6, ad 1 The denarius and the many mansions. -/
theorem lombards_one_denarius_distinguishes_the_common_object_from_its_clarity_for_johns_two_seers
    (Person Kind : Type)
    (first second : Person)
    (god : Kind)
    (objectOf : Person → Kind)
    (clarity : Person → Nat)
    (objectIsGod : ∀ p, objectOf p = god)
    (degrees : clarity first < clarity second)
    : objectOf first = objectOf second ∧ ¬ (∀ p q, objectOf p = objectOf q → clarity p = clarity q) := Lombard.one_denarius_and_many_mansions_are_compatible_when_the_common_reward_is_enjoyed_in_unequal_degrees first second god objectOf clarity objectIsGod degrees

/-- ST I. 12.6, ad 2 What admits degrees in understanding. -/
theorem agreement_on_the_truth_of_a_judgment_does_not_require_identical_depth_of_understanding
    (Person : Type)
    (first second : Person)
    (judgesTruly : Person → Prop)
    (depth : Person → Nat)
    (agreement : judgesTruly first ∧ judgesTruly second)
    (distinction : depth first ≠ depth second)
    : ¬ (∀ x y, judgesTruly x → judgesTruly y → depth x = depth y) := fun all => distinction (all _ _ agreement.1 agreement.2)

/-- ST I. 12.6, ad 3 Which faculty explains the difference?. -/
theorem a_difference_in_the_glorified_faculty_suffices_even_when_the_object_presented_is_identical
    (Person Kind : Type)
    (first second : Person)
    (objectOf : Person → Kind)
    (light clarity : Person → Nat)
    (commonObject : objectOf first = objectOf second)
    (participation : light first < light second)
    (perfection : ∀ x y, light x < light y → clarity x < clarity y)
    : objectOf first = objectOf second ∧ clarity first < clarity second := ⟨commonObject,perfection _ _ participation⟩

end Aquinas.Prima
