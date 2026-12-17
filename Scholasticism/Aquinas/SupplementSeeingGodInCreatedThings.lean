import Scholasticism.Aquinas.SupplementPossibleAndImmediateVision

namespace Aquinas.Supplement

/-- ST Suppl. 92.2, arg. 1 Job 42.5 and the greater power of a glorified eye. -/
theorem jobs_use_of_eye_supports_an_argument_from_a_lesser_to_a_greater_power_only_on_a_bodily_reading
    (Kind : Type)
    (job glorified : Kind)
    (seesByEye : Kind → Prop)
    (power : Kind → Nat)
    (literal : seesByEye job)
    (stronger : power job < power glorified)
    (retains : ∀ x y, power x < power y → seesByEye x → seesByEye y)
    : seesByEye glorified := retains _ _ stronger literal

/-- ST Suppl. 92.2, arg. 2 Job 19.26 and the preposition. -/
theorem jobs_in_my_flesh_entails_vision_by_flesh_only_if_embodiment_identifies_the_instrument
    (Person : Type)
    (job : Person)
    (embodied sees usesEyes : Person → Prop)
    (promise : embodied job ∧ sees job)
    (instrument : ∀ p, embodied p → sees p → usesEyes p)
    : usesEyes job := instrument _ promise.1 promise.2

/-- ST Suppl. 92.2, arg. 3 The force of the passage in City of God XXII. -/
theorem augustines_proposal_about_incorporeal_objects_reaches_divine_vision_only_under_an_additional_rule_of_elevation
    (Kind : Type)
    (eye : Kind)
    (seesImmaterial elevable : Kind → Prop)
    (attribution : seesImmaterial eye)
    (capacity : ∀ k, seesImmaterial k → elevable k)
    : elevable eye := capacity _ attribution

/-- ST Suppl. 92.2, arg. 4 Conversion of a comparison. -/
theorem symmetry_of_difference_does_not_itself_supply_symmetry_of_cognitive_access
    (Kind : Type)
    (spirit body : Kind)
    (accesses : Kind → Kind → Prop)
    (knownDirection : accesses spirit body)
    (reverse : ∀ x y, accesses x y → accesses y x)
    : accesses body spirit := reverse _ _ knownDirection

/-- ST Suppl. 92.2, arg. 5 Gregory’s carnal mind and spiritual flesh. -/
theorem the_inversion_from_carnal_mind_to_spiritual_flesh_depends_on_transferring_an_operative_mode
    (carnalMind spiritualFlesh needsImages seesSpirits : Prop)
    (present : carnalMind)
    (observation : carnalMind → needsImages)
    (promise : spiritualFlesh)
    (inversion : needsImages → spiritualFlesh → seesSpirits)
    : seesSpirits := inversion (observation present) promise

/-- ST Suppl. 92.2, arg. 6 What it means for the body to be blessed. -/
theorem a_body_sharing_in_beatitude_needs_an_independent_act_of_vision_only_if_every_recipient_performs_the_beatifying_act
    (Kind : Type)
    (body soul : Kind)
    (blessed sees : Kind → Prop)
    (shared : blessed body ∧ blessed soul)
    (eachActs : ∀ k, blessed k → sees k)
    : sees body ∧ sees soul := ⟨eachActs _ shared.1,eachActs _ shared.2⟩

/-- ST Suppl. 92.2, arg. 7 God all in all. -/
theorem ontological_presence_is_sufficient_for_sensory_apprehension_only_under_a_single_rule_for_all_powers
    (Kind : Type)
    (intellect eye : Kind)
    (present apprehends : Kind → Prop)
    (allInAll : present intellect ∧ present eye)
    (unqualified : ∀ k, present k → apprehends k)
    : apprehends intellect ∧ apprehends eye := ⟨unqualified _ allInAll.1,unqualified _ allInAll.2⟩

/-- ST Suppl. 92.2, s. c. 1 Ambrose on the commentary on Luke. -/
theorem ambroses_exclusion_of_bodily_apprehension_reaches_each_bodily_sense_under_the_common_organ_condition
    (Kind : Type)
    (god : Kind)
    (organ : Kind → Prop)
    (perceives : Kind → Kind → Prop)
    (bounded : Kind → Prop)
    (transcendence : ¬ bounded god)
    (reception : ∀ k x, organ k → perceives k x → bounded x)
    : ∀ k, organ k → ¬ perceives k god := fun k h p => transcendence (reception k _ h p)

/-- ST Suppl. 92.2, s. c. 2 Jerome and the pure of heart. -/
theorem the_three_named_persons_are_all_included_in_jeromes_contrast_between_flesh_and_mind
    (Kind : Type)
    (father son spirit : Kind)
    (divine seenAsDivineByFlesh : Kind → Prop)
    (named : divine father ∧ divine son ∧ divine spirit)
    (jerome : ∀ k, divine k → ¬ seenAsDivineByFlesh k)
    : ¬ seenAsDivineByFlesh father ∧ ¬ seenAsDivineByFlesh son ∧ ¬ seenAsDivineByFlesh spirit := ⟨jerome _ named.1,jerome _ named.2.1,jerome _ named.2.2⟩

/-- ST Suppl. 92.2, s. c. 3 An incorporeal object and a corporeal organ. -/
theorem jeromes_organ_argument_is_an_instance_of_the_earlier_demonstration_of_the_range_of_bodily_sense
    (Person Kind : Type)
    (god : Person)
    (eye : Kind)
    (sensory usesOrgan : Kind → Prop)
    (perceives : Kind → Person → Prop)
    (corporeal : Person → Prop)
    (organ : ∀ k, sensory k → usesOrgan k)
    (scope : ∀ k p, usesOrgan k → perceives k p → corporeal p)
    (immaterial : ¬ corporeal god)
    (vision : sensory eye)
    : ¬ perceives eye god := Aquinas.Prima.bodily_sense_cannot_see_incorporeal_essence _ _ _ _ _ _ _ organ scope immaterial _ vision

/-- ST Suppl. 92.2, s. c. 4 Augustine on the life of angels. -/
theorem the_promised_angelic_life_inherits_augustines_restriction_on_the_bodily_mode_of_seeing
    (Kind : Type)
    (resurrected angelic : Kind)
    (seesAsBodiesAreSeen : Kind → Prop)
    (sameLife : resurrected = angelic)
    (augustine : ¬ seesAsBodiesAreSeen angelic)
    : ¬ seesAsBodiesAreSeen resurrected := fun h => augustine (sameLife ▸ h)

/-- ST Suppl. 92.2, s. c. 5 The divine image. -/
theorem locating_the_image_in_mind_excludes_flesh_as_the_power_of_essential_vision_on_the_images_criterion
    (Kind : Type)
    (flesh mind : Kind)
    (image capable : Kind → Prop)
    (distribution : image mind ∧ ¬ image flesh)
    (augustine : ∀ k, capable k → image k)
    : image mind ∧ ¬ capable flesh := ⟨distribution.1,fun h => distribution.2 (augustine _ h)⟩

/-- ST Suppl. 92.2, co. Colour, magnitude and what directly affects a sense. -/
theorem the_proper_and_common_objects_of_unchanged_bodily_sight_jointly_exclude_the_essence_as_per_se_visible
    (Kind : Type)
    (god : Kind)
    (perSe colour magnitude : Kind → Prop)
    (specification : ∀ k, perSe k → colour k ∨ magnitude k)
    (immaterial : ¬ colour god ∧ ¬ magnitude god)
    : ¬ perSe god := fun h => (specification _ h).elim immaterial.1 immaterial.2

/-- ST Suppl. 92.2, co. Perceiving life in speech and God in created things. -/
theorem immediate_recognition_accompanying_a_visible_sign_differs_from_inference_to_a_hidden_cause
    (Kind : Type)
    (speech glory : Kind)
    (visible recognized inferred : Kind → Prop)
    (examples : visible speech ∧ visible glory)
    (immediacy : ∀ k, visible k → recognized k ∧ ¬ inferred k)
    : (recognized speech ∧ ¬ inferred speech) ∧ (recognized glory ∧ ¬ inferred glory) := ⟨immediacy _ examples.1,immediacy _ examples.2⟩

/-- ST Suppl. 92.2, ad 1 Ephesians 1.18 as an interpretive parallel. -/
theorem the_eye_of_the_heart_reading_of_job_does_not_establish_bodily_vision
    (Kind : Type)
    (inJob heart body : Kind)
    (referent : inJob = heart)
    (distinction : heart ≠ body)
    : inJob ≠ body := fun h => distinction (referent.symm.trans h)

/-- ST Suppl. 92.2, ad 2 The subject of the promise. -/
theorem being_in_the_flesh_while_seeing_does_not_determine_the_bodily_eye_as_the_instrument
    (Person : Type)
    (job : Person)
    (embodied sees byEye : Person → Prop)
    (future : embodied job ∧ sees job)
    (intellectAlone : ¬ byEye job)
    : ¬ (∀ p, embodied p → sees p → byEye p) := fun h => intellectAlone (h _ future.1 future.2)

/-- ST Suppl. 92.2, ad 3 Augustine’s conditional wording. -/
theorem a_conditional_about_a_superior_power_does_not_affirm_its_sensory_antecedent

    : ∃ byEye strong : Prop, (byEye → strong) ∧ ¬ byEye := ⟨False,True,fun _ => True.intro,fun h => h⟩

/-- ST Suppl. 92.2, ad 4 Why access is asymmetric. -/
theorem intellectual_access_to_bodies_does_not_reverse_the_dependency_on_a_material_organ
    (Kind : Type)
    (mind body : Kind)
    (knows : Kind → Kind → Prop)
    (intellect : knows mind body)
    (reception : ¬ knows body mind)
    : ¬ (∀ x y, knows x y → knows y x) := fun h => reception (h _ _ intellect)

/-- ST Suppl. 92.2, ad 5 Gregory’s contrast reconsidered. -/
theorem a_sensory_origin_for_a_concept_leaves_its_intellectual_mode_distinct_from_corporeal_reception
    (Kind : Type)
    (thought essence : Kind)
    (fromSense bodilyMode seenByEye : Kind → Prop)
    (mental : fromSense thought ∧ ¬ bodilyMode thought)
    (immaterial : ¬ bodilyMode essence)
    (circuit : ∀ k, seenByEye k → bodilyMode k)
    : ¬ (∀ k, fromSense k → bodilyMode k) ∧ ¬ seenByEye essence := ⟨fun h => mental.2 (h _ mental.1),fun h => immaterial (circuit _ h)⟩

/-- ST Suppl. 92.2, ad 6 The principal act and what follows from it. -/
theorem the_bodys_participation_in_beatitude_can_follow_the_act_of_a_distinct_power
    (Kind : Type)
    (soul body : Kind)
    (seesEssence receivesGlory seesSigns : Kind → Prop)
    (principal : seesEssence soul)
    (overflow : seesEssence soul → receivesGlory body)
    (signs : seesSigns body ∧ ¬ seesEssence body)
    : (receivesGlory body ∧ seesSigns body) ∧ ¬ seesEssence body := ⟨⟨overflow principal,signs.1⟩,signs.2⟩

/-- ST Suppl. 92.2, ad 7 Presence and aptitude. -/
theorem presence_of_the_same_object_to_two_powers_can_yield_different_acts_because_their_aptitudes_differ
    (Kind : Type)
    (mind eye : Kind)
    (presence spiritual knows : Kind → Prop)
    (both : presence mind ∧ presence eye)
    (aptitude : spiritual mind ∧ ¬ spiritual eye)
    (cooperation : ∀ k, presence k → spiritual k → knows k)
    (necessity : ∀ k, knows k → spiritual k)
    : knows mind ∧ ¬ knows eye := ⟨cooperation _ both.1 aptitude.1,fun h => aptitude.2 (necessity _ h)⟩

end Aquinas.Supplement
