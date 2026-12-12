import Scholasticism.Aquinas.SupplementKindsOfIncorruptibility

import Scholasticism.Aquinas.Vision
import Scholasticism.Lombard.FirstCreationArguments

namespace Aquinas.Supplement

/-- ST Suppl. 92.1, arg. 1 John, Chrysostom and the limit of an angelic comparison. -/
theorem an_angelic_upper_bound_rules_out_human_vision_if_john_is_read_to_exclude_vision_by_every_angel
    (Kind : Type)
    (saint angel : Kind)
    (sees : Kind → Prop)
    (reading : ¬ sees angel)
    (angelicLimit : sees saint → sees angel)
    : ¬ sees saint := fun h => reading (angelicLimit h)

/-- ST Suppl. 92.1, arg. 2 Dionysius on knowing what exists. -/
theorem excluding_the_infinite_from_knowledge_follows_if_every_known_object_is_bounded_by_a_genus
    (Kind : Type)
    (god : Kind)
    (known inGenus bounded : Kind → Prop)
    (epistemic : ∀ k, known k → inGenus k)
    (generic : ∀ k, inGenus k → bounded k)
    (infinity : ¬ bounded god)
    : ¬ known god := fun h => infinity (generic _ (epistemic _ h))

/-- ST Suppl. 92.1, arg. 3 The summit of negative theology. -/
theorem an_essential_vision_would_contradict_union_as_unknown_if_the_restriction_covered_every_state
    (Kind : Type)
    (blessed : Kind)
    (sees known : Kind → Prop)
    (unknown : ¬ known blessed)
    (vision : ∀ k, sees k → known k)
    : ¬ sees blessed := fun h => unknown (vision _ h)

/-- ST Suppl. 92.1, arg. 4 The divine darkness in the letter to Gaius. -/
theorem a_conception_restricted_to_divine_effects_cannot_itself_be_direct_apprehension_of_its_cause
    (Kind : Type)
    (candidate effectOnly direct : Kind → Prop)
    (scope : ∀ k, candidate k → effectOnly k)
    (distinction : ∀ k, effectOnly k → ¬ direct k)
    : ∀ k, candidate k → ¬ direct k := fun k h => distinction _ (scope _ h)

/-- ST Suppl. 92.1, arg. 5 The comparison of earthly and heavenly capacity. -/
theorem excessive_brightness_in_both_states_excludes_vision_only_if_its_effect_is_identical_in_both
    (now thenState : Nat)
    (exceeds sees : Nat → Prop)
    (excess : exceeds now ∧ exceeds thenState)
    (alwaysDisables : ∀ n, exceeds n → ¬ sees n)
    : ¬ sees now ∧ ¬ sees thenState := ⟨alwaysDisables _ excess.1,alwaysDisables _ excess.2⟩

/-- ST Suppl. 92.1, arg. 6 Which proportion is needed?. -/
theorem no_fixed_ratio_between_finite_and_infinite_rules_out_vision_if_every_vision_requires_that_ratio
    (hasRatio sees : Prop)
    (finiteToInfinite : ¬ hasRatio)
    (parallel : sees → hasRatio)
    : ¬ sees := fun h => finiteToInfinite (parallel h)

/-- ST Suppl. 92.1, arg. 7 Sensation and created intelligibles. -/
theorem inability_to_cross_a_distance_in_nature_transfers_only_when_that_metric_orders_epistemic_aptitude
    (intellectDistance senseDistance : Nat)
    (intellectSees senseSees : Prop)
    (greater : senseDistance < intellectDistance)
    (scale : senseDistance < intellectDistance → intellectSees → senseSees)
    (senseLimit : ¬ senseSees)
    : ¬ intellectSees := fun h => senseLimit (scale greater h)

/-- ST Suppl. 92.1, arg. 8 The two candidates for an informing principle. -/
theorem eliminating_both_a_substantial_union_and_an_adequate_created_image_appears_to_exhaust_the_means_only_under_the_initial_dichotomy
    (direct substantialUnion adequateImpression effectOnly : Prop)
    (division : direct → substantialUnion ∨ adequateImpression)
    (distinction : ¬ substantialUnion)
    (impression : adequateImpression → effectOnly)
    (directness : direct → ¬ effectOnly)
    : ¬ direct := fun h => (division h).elim distinction (fun i => directness h (impression i))

/-- ST Suppl. 92.1, arg. 9 Avicenna and the altered image of white. -/
theorem an_impression_that_fails_to_preserve_specific_content_cannot_be_the_medium_of_direct_vision_under_the_objects_identity_condition
    (Kind : Type)
    (impressed adequate mediates : Kind → Prop)
    (direct : Prop)
    (candidates : direct → (∃ k, impressed k ∧ mediates k))
    (finiteImage : ∀ k, impressed k → ¬ adequate k)
    (content : ∀ k, mediates k → adequate k)
    : ¬ direct := fun h => (candidates h).elim (fun k w => finiteImage _ w.1 (content _ w.2))

/-- ST Suppl. 92.1, arg. 10 Aristotle on the immaterial intellect. -/
theorem reading_unity_between_knower_and_object_as_identity_of_substance_excludes_a_created_intellect
    (Kind : Type)
    (subject god : Kind)
    (understands : Kind → Kind → Prop)
    (different : subject ≠ god)
    (substantialReading : ∀ x y, understands x y → x = y)
    : ¬ understands subject god := fun h => different (substantialReading _ _ h)

/-- ST Suppl. 92.1, arg. 11 The limits of negative knowledge. -/
theorem a_universal_negation_of_whatness_knowledge_excludes_essential_vision
    (essentialVision knowsWhat : Prop)
    (apophatic : ¬ knowsWhat)
    (implication : essentialVision → knowsWhat)
    : ¬ essentialVision := fun h => apophatic (implication h)

/-- ST Suppl. 92.1, arg. 12 The sense of infinity. -/
theorem treating_all_infinity_as_indeterminacy_would_make_an_infinite_object_unknowable
    (Kind : Type)
    (god : Kind)
    (infinite determinate known : Kind → Prop)
    (unlimited : infinite god)
    (privative : ∀ k, infinite k → ¬ determinate k)
    (cognition : ∀ k, known k → determinate k)
    : ¬ known god := fun h => privative _ unlimited (cognition _ h)

/-- ST Suppl. 92.1, arg. 13 Augustine on the invisible nature. -/
theorem the_immutability_of_an_intrinsic_attribute_excludes_future_sight_if_invisibility_is_intrinsic_in_that_same_unrestricted_sense
    (Kind : Type)
    (future : Kind)
    (intrinsicallyInvisible sees : Kind → Prop)
    (nature : intrinsicallyInvisible future)
    (scope : ∀ k, intrinsicallyInvisible k → ¬ sees k)
    : ¬ sees future := fun h => scope _ nature h

/-- ST Suppl. 92.1, arg. 14 Being in one mode and being seen in another. -/
theorem an_inequality_of_the_knowers_mode_and_the_things_mode_excludes_vision_only_if_the_two_must_coincide
    (Kind : Type)
    (divineMode finiteMode : Kind)
    (seesAsItIs : Prop)
    (disparity : finiteMode ≠ divineMode)
    (requirement : seesAsItIs → finiteMode = divineMode)
    : ¬ seesAsItIs := fun h => disparity (requirement h)

/-- ST Suppl. 92.1, arg. 15 Psalm 35 and mediation. -/
theorem the_light_of_glory_excludes_immediacy_only_if_an_enabling_light_is_an_intervening_representation
    (light representation immediate : Prop)
    (psalm : light)
    (singleSense : light → representation)
    (excludes : representation → ¬ immediate)
    : ¬ immediate := excludes (singleSense psalm)

/-- ST Suppl. 92.1, arg. 16 Paul and the analogy with seeing a human face. -/
theorem the_face_to_face_analogy_transfers_a_created_likeness_only_if_bodily_and_divine_objects_share_the_same_means_of_presence
    (humanFace divineFace byImage direct : Prop)
    (ordinary : humanFace)
    (promised : divineFace)
    (transfer : humanFace → divineFace → byImage)
    (imageInterposes : byImage → ¬ direct)
    : ¬ direct := imageInterposes (transfer ordinary promised)

/-- ST Suppl. 92.1, s. c. 1 Paul’s mirror and face-to-face vision. -/
theorem pauls_promise_of_face_to_face_vision_implies_essential_vision_under_the_articles_reading_of_the_contrast
    (Kind : Type)
    (saint : Kind)
    (faceToFace essential : Kind → Prop)
    (paul : faceToFace saint)
    (interpretation : ∀ k, faceToFace k → essential k)
    : ∃ k, essential k := ⟨saint,interpretation _ paul⟩

/-- ST Suppl. 92.1, s. c. 2 First John 3.2. -/
theorem the_promise_of_seeing_him_as_he_is_gives_more_than_an_inference_from_an_external_effect
    (Kind : Type)
    (act : Kind)
    (asHeIs effectAlone : Kind → Prop)
    (john : asHeIs act)
    (reading : ∀ k, asHeIs k → ¬ effectAlone k)
    : asHeIs act ∧ ¬ effectAlone act := ⟨john,reading _ john⟩

/-- ST Suppl. 92.1, s. c. 3 The gloss on First Corinthians 15.24. -/
theorem the_gloss_on_delivery_of_the_kingdom_connects_purity_beatitude_and_sight_of_the_trinity
    (Kind : Type)
    (blessed : Kind)
    (receives seesTrinity pure : Kind → Prop)
    (recipient : receives blessed)
    (gloss : ∀ k, receives k → seesTrinity k)
    (qualification : ∀ k, receives k → pure k)
    : seesTrinity blessed ∧ pure blessed := ⟨gloss _ recipient,qualification _ recipient⟩

/-- ST Suppl. 92.1, s. c. 4 I will manifest myself. -/
theorem the_object_of_the_promised_self_manifestation_is_the_one_who_makes_the_promise
    (Person : Type)
    (saint christ : Person)
    (loves manifests sees : Person → Person → Prop)
    (love : loves saint christ)
    (promise : ∀ p, loves p christ → manifests christ p)
    (reading : ∀ p q, manifests p q → sees q p)
    : sees saint christ := reading _ _ (promise _ love)

/-- ST Suppl. 92.1, s. c. 5 Gregory on the glory that is seen. -/
theorem the_identity_of_divine_splendor_and_nature_defeats_the_proposed_exclusion_of_nature_from_vision
    (Kind : Type)
    (splendor nature : Kind)
    (seen : Kind → Prop)
    (identity : splendor = nature)
    (conceded : seen splendor)
    : seen nature := identity ▸ conceded

/-- ST Suppl. 92.1, s. c. 6 The petitions of Moses, the Psalm and Philip. -/
theorem a_common_desire_that_cannot_be_wholly_frustrated_has_at_least_one_fulfilled_instance
    (Person : Type)
    (saint desires sees : Person → Prop)
    (petitions : ∀ p, saint p → desires p)
    (unfrustrated : ¬ (∀ p, saint p → ¬ sees p))
    : ∃ p, saint p ∧ desires p ∧ sees p := by
  classical
  by_contra h
  exact unfrustrated (fun p hs hv => h ⟨p,hs,petitions p hs,hv⟩)

/-- ST Suppl. 92.1, co. The first source and the final object. -/
theorem the_object_perfecting_final_intellectual_activity_is_god_under_the_principle_joining_final_perfection_to_first_cause
    (Kind : Type)
    (god object : Kind)
    (perfects firstCause seen : Kind → Prop)
    (finalAct : perfects object ∧ seen object)
    (reversion : ∀ k, perfects k → firstCause k)
    (source : ∀ k, firstCause k → k = god)
    : seen god := (source _ (reversion _ finalAct.1)) ▸ finalAct.2

/-- ST Suppl. 92.1, co. The two routes by abstraction. -/
theorem removing_imaginative_individuation_does_not_identify_an_abstracted_nature_with_a_separate_nature
    (Kind : Type)
    (abstracted separated : Kind)
    (specific : Kind → Nat)
    (shared terminal : Kind → Prop)
    (result : shared abstracted ∧ terminal abstracted)
    (kinds : specific abstracted ≠ specific separated)
    : shared abstracted ∧ terminal abstracted ∧ abstracted ≠ separated := ⟨result.1,result.2,fun h => kinds (congrArg specific h)⟩

/-- ST Suppl. 92.1, co. Knowing a human simply as an animal. -/
theorem agreement_in_a_remote_genus_does_not_identify_the_specific_nature_of_the_separate_object
    (Kind : Type)
    (first second : Kind)
    (genus species : Kind → Nat)
    (generic : genus first = genus second)
    (specific : species first ≠ species second)
    : ¬ (∀ x y, genus x = genus y → species x = species y) := fun h => specific (h _ _ generic)

/-- ST Suppl. 92.1, co. Avicenna on intentions impressed by separate substances. -/
theorem a_created_impression_lacking_specific_adequacy_cannot_mediate_the_vision_of_divine_essence
    (Kind : Type)
    (image : Kind)
    (created represents finiteMode visionsThrough : Kind → Prop)
    (finite : ∀ k, created k → finiteMode k)
    (inadequacy : ∀ k, finiteMode k → ¬ represents k)
    (object : ∀ k, visionsThrough k → represents k)
    (impression : created image)
    : ¬ visionsThrough image := Aquinas.Prima.no_created_species_suffices_for_vision _ _ _ _ _ finite inadequacy object _ impression

/-- ST Suppl. 92.1, co. What is known and that by which it is known. -/
theorem the_immediate_intellectual_form_is_identified_with_the_essence_when_every_alternative_is_an_inadequate_representation
    (Kind : Type)
    (essence : Kind)
    (determines adequate : Kind → Prop)
    (exercise : ∃ k, determines k)
    (object : ∀ k, determines k → adequate k)
    (alternatives : ∀ k, k ≠ essence → ¬ adequate k)
    : determines essence := by
  classical
  obtain ⟨k,hk⟩ := exercise
  have same : k = essence := Classical.byContradiction (fun hn => alternatives _ hn (object _ hk))
  exact same ▸ hk

/-- ST Suppl. 92.1, co. The explicit reference to the Master. -/
theorem lombards_body_soul_example_refutes_an_objection_from_disparity_alone_to_beatific_union
    (Kind : Type)
    (soul body : Kind)
    (unequal united : Kind → Kind → Prop)
    (disparity : unequal soul body)
    (embodiment : united soul body)
    : ¬ (∀ x y, unequal x y → ¬ united x y) := Lombard.a_union_of_unequal_natures_defeats_inequality_as_a_bar_to_all_union _ _ _ _ disparity embodiment

/-- ST Suppl. 92.1, ad 1 Three exclusions in John 1.18. -/
theorem a_blessed_created_knower_can_see_without_the_comprehension_excluded_by_chrysostoms_reading
    (Person : Type)
    (saint : Person)
    (created comprehends unlimitedLight sees : Person → Prop)
    (finite : ∀ p, created p → ¬ unlimitedLight p)
    (measure : ∀ p, comprehends p → unlimitedLight p)
    (subject : created saint ∧ sees saint)
    : sees saint ∧ ¬ comprehends saint := ⟨subject.2,Aquinas.Prima.vision_falls_short_of_comprehension _ _ _ _ finite measure _ subject.1⟩

/-- ST Suppl. 92.1, ad 2 The object and the strength of the act. -/
theorem two_knowers_can_share_an_intelligible_object_and_differ_in_the_efficacy_of_their_knowledge
    (Person Kind : Type)
    (god blessed : Person)
    (essence : Kind)
    (objectOf : Person → Kind)
    (acuity : Person → Nat)
    (object : objectOf god = essence ∧ objectOf blessed = essence)
    (power : acuity blessed < acuity god)
    : objectOf blessed = objectOf god ∧ acuity blessed ≠ acuity god := ⟨object.2.trans object.1.symm,Nat.ne_of_lt power⟩

/-- ST Suppl. 92.1, ad 3 Dionysius on the present way. -/
theorem a_limit_on_every_created_form_in_the_present_state_does_not_extend_to_the_uncreated_form_of_future_vision
    (Kind : Type)
    (essence : Kind)
    (created adequate : Kind → Prop)
    (indirect : ∀ k, created k → ¬ adequate k)
    (direct : adequate essence)
    : ¬ created essence ∧ (∃ k, adequate k) := ⟨fun h => indirect _ h direct,⟨essence,direct⟩⟩

/-- ST Suppl. 92.1, ad 4 Light and the light impressed. -/
theorem an_impression_of_light_can_reveal_an_effect_without_identifying_the_impression_with_its_source
    (Kind : Type)
    (impression essence : Kind)
    (effect : Kind → Prop)
    (createdTrace : effect impression)
    (uncaused : ¬ effect essence)
    : impression ≠ essence := fun h => uncaused (h ▸ createdTrace)

/-- ST Suppl. 92.1, ad 5 The end of the inequality in the object of vision. -/
theorem the_essence_cannot_exceed_itself_as_the_form_of_vision_in_the_same_strict_order
    (Kind : Type)
    (essence futureForm : Kind)
    (rank : Kind → Nat)
    (formOfAct : futureForm = essence)
    : ¬ rank futureForm < rank essence := fun h => (Nat.lt_irrefl _) (formOfAct ▸ h)

/-- ST Suppl. 92.1, ad 6 Proportion and proportionality. -/
theorem equal_cognitive_measure_is_stronger_than_the_relation_needed_for_apprehension
    (power intelligibility : Nat)
    (fit sees comprehends : Prop)
    (finite : power < intelligibility)
    (aptitude : fit ∧ sees)
    (total : comprehends → power = intelligibility)
    : (fit ∧ sees) ∧ ¬ comprehends := ⟨aptitude,fun h => (Nat.ne_of_lt finite) (total h)⟩

/-- ST Suppl. 92.1, ad 7 The red of honey and of gall. -/
theorem visual_indistinguishability_of_red_objects_can_cut_across_different_tastes
    (Kind : Type)
    (honey gall : Kind)
    (red sweet : Kind → Prop)
    (appearance : red honey ∧ red gall)
    (taste : sweet honey ∧ ¬ sweet gall)
    : (∃ x y, red x ∧ red y ∧ sweet x ∧ ¬ sweet y) ∧ honey ≠ gall := ⟨⟨honey,gall,appearance.1,appearance.2,taste⟩,fun h => taste.2 (h ▸ taste.1)⟩

/-- ST Suppl. 92.1, ad 8 Unity in a cognitive act. -/
theorem a_form_common_to_one_act_of_understanding_does_not_require_identity_of_the_substantial_subjects
    (Kind : Type)
    (mind essence : Kind)
    (joinedInAct : Kind → Kind → Prop)
    (vision : joinedInAct mind essence)
    (being : mind ≠ essence)
    : ¬ (∀ x y, joinedInAct x y → x = y) := fun h => being (h _ _ vision)

/-- ST Suppl. 92.1, ad 9 Avicenna and the genus of an act. -/
theorem calling_the_act_of_speculative_knowledge_an_accident_does_not_make_its_object_or_determining_form_an_accident
    (Kind : Type)
    (act essence : Kind)
    (accidental determines : Kind → Prop)
    (createdAct : accidental act)
    (divineForm : determines essence ∧ ¬ accidental essence)
    : act ≠ essence ∧ ¬ (∀ k, determines k → accidental k) := ⟨fun h => divineForm.2 (h ▸ createdAct),fun h => divineForm.2 (h _ divineForm.1)⟩

/-- ST Suppl. 92.1, ad 10 Self-knowledge and knowledge of another. -/
theorem a_subject_remaining_identical_through_two_intelligible_contents_cannot_be_substantially_identical_with_each_content
    (Kind : Type)
    (subject first second : Kind)
    (distinctContents : first ≠ second)
    : ¬ (subject = first ∧ subject = second) := fun h => distinctContents (h.1.symm.trans h.2)

/-- ST Suppl. 92.1, ad 11 The scope of the negative authorities. -/
theorem the_ignorance_of_whatness_in_the_way_does_not_exclude_knowing_in_a_different_state

    : ∃ knows : Nat → Prop, ¬ knows 0 ∧ knows 1 := ⟨fun n => n = 1,by decide,rfl⟩

/-- ST Suppl. 92.1, ad 12 Two uses of infinite. -/
theorem infinity_by_lack_of_determination_and_infinity_by_freedom_from_material_limitation_have_different_consequences
    (Kind : Type)
    (god matter : Kind)
    (lacksCompletion lacksLimit intelligible : Kind → Prop)
    (privation : lacksCompletion matter ∧ ¬ intelligible matter)
    (pureAct : lacksLimit god ∧ intelligible god)
    : ¬ (∀ k, lacksLimit k → ¬ intelligible k) ∧ matter ≠ god := ⟨fun h => h _ pureAct.1 pureAct.2,fun e => privation.2 (e ▸ pureAct.2)⟩

/-- ST Suppl. 92.1, ad 13 Augustine on bodily sight. -/
theorem a_change_in_the_knower_can_change_sight_without_altering_the_object
    (Kind : Type)
    (now later : Nat)
    (god : Kind)
    (objectAt : Nat → Kind)
    (sees : Nat → Prop)
    (fixedObject : objectAt now = god ∧ objectAt later = god)
    (increase : ¬ sees now ∧ sees later)
    : objectAt now = objectAt later ∧ now ≠ later := ⟨fixedObject.1.trans fixedObject.2.symm,fun h => increase.1 (h ▸ increase.2)⟩

/-- ST Suppl. 92.1, ad 14 The scope of as he is. -/
theorem truth_about_the_objects_mode_does_not_equate_the_knowers_grasp_with_the_objects_knowability
    (Kind : Type)
    (apprehended actual : Kind)
    (power knowability : Nat)
    (veracity : apprehended = actual)
    (finitePower : power < knowability)
    : apprehended = actual ∧ power ≠ knowability := ⟨veracity,Nat.ne_of_lt finitePower⟩

/-- ST Suppl. 92.1, ad 15 Three functions of a medium. -/
theorem the_light_enabling_a_direct_act_can_be_present_without_a_created_image_interposed_between_knower_and_object
    (Person Kind : Type)
    (saint : Person)
    (created sees beyond : Person → Prop)
    (gift light : Person → Kind → Prop)
    (interposed : Kind → Prop)
    (excess : ∀ p, created p → beyond p)
    (disposition : ∀ p, sees p → beyond p → (∃ k, gift p k))
    (illumination : ∀ p k, gift p k → light p k)
    (actual : created saint ∧ sees saint)
    (direct : ∀ k, light saint k → ¬ interposed k)
    : ∃ k, gift saint k ∧ light saint k ∧ ¬ interposed k := by
  obtain ⟨k,g,l⟩ := Aquinas.Prima.vision_requires_superadded_light _ _ _ _ _ _ _ excess disposition illumination _ actual.1 actual.2
  exact ⟨k,g,l,direct _ l⟩

/-- ST Suppl. 92.1, ad 16 Two modes of face-to-face presence. -/
theorem directness_is_relative_to_what_can_be_joined_to_the_power_for_the_object_in_question
    (Kind : Type)
    (face god : Kind)
    (immediate byLikeness : Kind → Prop)
    (sight : immediate face ∧ byLikeness face)
    (intellect : immediate god ∧ ¬ byLikeness god)
    : (∃ k, immediate k ∧ byLikeness k) ∧ ¬ (∀ k, immediate k → byLikeness k) := ⟨⟨face,sight⟩,fun h => intellect.2 (h _ intellect.1)⟩

end Aquinas.Supplement
