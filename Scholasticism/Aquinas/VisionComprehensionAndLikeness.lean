import Scholasticism.Aquinas.DivineUniquenessAndIndivision

namespace Aquinas.Prima

/-- ST I. 12.1, arg. 1 Chrysostom, Dionysius and John’s denial. -/
theorem reading_the_patristic_exclusions_as_covering_every_created_vision_rules_out_any_such_witness
    (Person : Type)
    (created sees comprehensive : Person → Prop)
    (exclusion : ∀ p, created p → ¬ comprehensive p)
    (broadReading : ∀ p, sees p → comprehensive p)
    : ¬ (∃ p, created p ∧ sees p) := fun ⟨p,h,v⟩ => exclusion p h (broadReading p v)

/-- ST I. 12.1, arg. 2 What sort of infinity excludes knowledge?. -/
theorem the_objection_makes_all_infinity_an_obstacle_to_knowledge_of_the_subject
    (Kind : Type)
    (god : Kind)
    (infinite knowable : Kind → Prop)
    (earlier : infinite god)
    (assumption : ∀ k, infinite k → ¬ knowable k)
    : ¬ knowable god := assumption _ earlier

/-- ST I. 12.1, arg. 3 Dionysius on what exceeds beings. -/
theorem reading_beyond_being_as_outside_the_whole_scope_of_intelligibility_yields_the_negative_conclusion
    (Kind : Type)
    (god : Kind)
    (withinScope knowable : Kind → Prop)
    (range : ∀ k, knowable k → withinScope k)
    (reading : ¬ withinScope god)
    : ¬ knowable god := fun h => reading (range _ h)

/-- ST I. 12.1, arg. 4 The proportion between knower and known. -/
theorem a_proportion_understood_as_a_fixed_ratio_would_exclude_vision_of_the_unbounded
    (Person : Type)
    (rational : Person)
    (vision relation ratio : Person → Prop)
    (knowledge : ∀ p, vision p → relation p)
    (quantitative : ∀ p, relation p → ratio p)
    (disparity : ¬ ratio rational)
    : ¬ vision rational := fun h => disparity (quantitative _ (knowledge _ h))

/-- ST I. 12.1, s. c. We shall see him as he is. -/
theorem the_johannine_promise_of_future_vision_excludes_a_universal_denial_of_created_vision
    (Person : Type)
    (beneficiary : Person)
    (created promised sees : Person → Prop)
    (epistle : created beneficiary ∧ promised beneficiary)
    (interpretation : ∀ p, promised p → sees p)
    : (∃ p, created p ∧ sees p) ∧ ¬ (∀ p, created p → ¬ sees p) := by have seen := interpretation _ epistle.2; exact ⟨⟨beneficiary,epistle.1,seen⟩,fun all => all _ epistle.1 seen⟩

/-- ST I. 12.1, co. The sun and the bat. -/
theorem maximum_intelligibility_in_itself_does_not_guarantee_accessibility_to_each_ordinary_faculty
    (Kind : Type)
    (sun : Kind)
    (intrinsicallyBright accessible : Kind → Prop)
    (light : intrinsicallyBright sun)
    (bat : ¬ accessible sun)
    : ¬ (∀ k, intrinsicallyBright k → accessible k) := fun all => bat (all sun light)

/-- ST I. 12.1, co. The argument from promised beatitude. -/
theorem the_beatitude_argument_requires_both_attainment_and_identity_of_the_ultimate_object
    (Kind : Type)
    (person god : Kind)
    (happyIn sees : Kind → Kind → Prop)
    (attains : ∃ endObject, happyIn person endObject)
    (onlyEnd : ∀ k, happyIn person k → k = god)
    (operation : ∀ k, happyIn person k → sees person k)
    : sees person god := by obtain ⟨k,h⟩ := attains; exact onlyEnd _ h ▸ operation _ h

/-- ST I. 12.1, ad 1 The object and the measure of comprehension. -/
theorem the_fathers_comprehensive_knowledge_of_the_son_sets_a_stronger_standard_than_created_vision
    (Person : Type)
    (blessed : Person)
    (sees matchesDivineKnowledge : Person → Prop)
    (vision : sees blessed)
    (limitation : ¬ matchesDivineKnowledge blessed)
    : ¬ (∀ p, sees p → matchesDivineKnowledge p) := fun all => limitation (all _ vision)

/-- ST I. 12.1, ad 2 The return to the two infinities. -/
theorem the_material_and_formal_senses_of_infinite_allow_opposite_epistemic_consequences
    (Kind : Type)
    (matter god : Kind)
    (infinite intelligible : Kind → Prop)
    (material : infinite matter ∧ ¬ intelligible matter)
    (formalCase : infinite god ∧ intelligible god)
    : (∃ k, infinite k ∧ ¬ intelligible k) ∧ ¬ (∀ k, infinite k → ¬ intelligible k) := ⟨⟨matter,material⟩,fun all => all _ formalCase.1 formalCase.2⟩

/-- ST I. 12.1, ad 3 Being beyond beings. -/
theorem surpassing_all_received_beings_is_consistent_with_self_subsistence
    (Kind : Type)
    (god : Kind)
    (subsists received real : Kind → Prop)
    (ownBeing : subsists god)
    (reality : ∀ k, subsists k → real k)
    (contrast : ∀ k, subsists k → ¬ received k)
    : real god ∧ ¬ received god := ⟨reality _ ownBeing,contrast _ ownBeing⟩

/-- ST I. 12.1, ad 4 Wider and narrower proportions. -/
theorem an_effect_can_be_related_to_its_cause_without_a_finite_quantitative_ratio
    (Kind : Type)
    (effect : Kind)
    (depends related ratio : Kind → Prop)
    (causation : depends effect)
    (proportion : ∀ k, depends k → related k)
    (disparity : ¬ ratio effect)
    : related effect ∧ ¬ (∀ k, related k → ratio k) := by have r := proportion _ causation; exact ⟨r,fun all => disparity (all _ r)⟩

/-- ST I. 12.2, arg. 1 Likeness when the Son appears. -/
theorem being_likened_and_seeing_coincide_in_john_without_yet_identifying_the_likeness_as_a_representative_medium
    (Person : Type)
    (blessed : Person)
    (likeGod sees representedMedium : Person → Prop)
    (epistle : likeGod blessed ∧ sees blessed)
    (step : ∀ p, likeGod p → sees p → representedMedium p)
    : representedMedium blessed := step _ epistle.1 epistle.2

/-- ST I. 12.2, arg. 2 Augustine on a likeness in the knower. -/
theorem extending_augustines_likeness_in_knowledge_to_every_mode_would_include_beatific_vision
    (Person : Type)
    (blessed : Person)
    (sees knows likeness : Person → Prop)
    (vision : sees blessed)
    (intellect : ∀ p, sees p → knows p)
    (extension : ∀ p, knows p → likeness p)
    : likeness blessed := extension _ (intellect _ vision)

/-- ST I. 12.2, arg. 3 The intellect and intelligible in act. -/
theorem the_analogy_with_sensation_requires_every_actualizing_form_to_be_a_created_representation
    (Person : Type)
    (subject : Person)
    (sees actualizedByForm createdMedium : Person → Prop)
    (vision : sees subject)
    (principle : ∀ p, sees p → actualizedByForm p)
    (universal : ∀ p, actualizedByForm p → createdMedium p)
    : createdMedium subject := universal _ (principle _ vision)

/-- ST I. 12.2, s. c. The two modes in First Corinthians. -/
theorem pauls_opposition_of_mirror_and_face_to_face_excludes_a_representing_likeness_on_augustines_reading
    (Kind : Type)
    (act : Kind)
    (essential mirror createdRepresentation : Kind → Prop)
    (vision : essential act)
    (paul : ∀ k, essential k → ¬ mirror k)
    (augustine : ∀ k, createdRepresentation k → mirror k)
    : ¬ createdRepresentation act := fun h => paul _ vision (augustine _ h)

/-- ST I. 12.2, co. The eye, the stone and the light of glory. -/
theorem a_light_strengthening_the_knower_and_a_species_representing_the_object_have_distinct_offices
    (Kind : Type)
    (light : Kind)
    (strengthens represents : Kind → Prop)
    (aid : strengthens light)
    (differentRole : ¬ represents light)
    : (∃ k, strengthens k) ∧ ¬ (∀ k, strengthens k → represents k) := ⟨⟨light,aid⟩,fun all => differentRole (all _ aid)⟩

/-- ST I. 12.2, co. Why an image cannot take the place of the object. -/
theorem the_lower_created_species_fails_three_tests_for_representing_the_divine_essence
    (Kind : Type)
    (image : Kind)
    (representative adequateOrder ownBeing unlimited : Kind → Prop)
    (necessary : ∀ k, representative k → adequateOrder k ∧ ownBeing k ∧ unlimited k)
    (created : ¬ adequateOrder image ∧ ¬ ownBeing image ∧ ¬ unlimited image)
    : (representative image → False) ∧ ¬ (adequateOrder image ∨ ownBeing image ∨ unlimited image) := ⟨fun h => created.1 (necessary _ h).1,fun h => h.elim created.1 (fun rest => rest.elim created.2.1 created.2.2)⟩

/-- ST I. 12.2, ad 1 What the likeness effects. -/
theorem the_likeness_promised_in_john_can_consist_in_a_gift_empowering_vision
    (Person : Type)
    (blessed : Person)
    (likeGod receivesLight equipped : Person → Prop)
    (promise : likeGod blessed)
    (interpretation : ∀ p, likeGod p → receivesLight p)
    (empowering : ∀ p, receivesLight p → equipped p)
    : receivesLight blessed ∧ equipped blessed := ⟨interpretation _ promise,empowering _ (interpretation _ promise)⟩

/-- ST I. 12.2, ad 2 The scope assigned to Augustine. -/
theorem a_likeness_required_in_pilgrimage_need_not_be_the_object_medium_in_glory
    (Kind : Type)
    (way glory : Kind)
    (hasImage : Kind → Prop)
    (pilgrimage : hasImage way)
    (consummation : ¬ hasImage glory)
    : way ≠ glory ∧ ¬ (∀ k, hasImage k) := ⟨fun e => consummation (e ▸ pilgrimage),fun all => consummation (all _)⟩

/-- ST I. 12.2, ad 3 The mode of actualization. -/
theorem the_divine_essence_can_actualize_the_intellect_without_being_a_created_form
    (Kind : Type)
    (essence : Kind)
    (actualizes created : Kind → Prop)
    (union : actualizes essence)
    (uncreated : ¬ created essence)
    : ¬ (∀ k, actualizes k → created k) := fun all => uncreated (all _ union)

end Aquinas.Prima
