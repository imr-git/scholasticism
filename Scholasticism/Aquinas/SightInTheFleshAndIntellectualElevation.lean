import Scholasticism.Aquinas.VisionComprehensionAndLikeness

namespace Aquinas.Prima

/-- ST I. 12.3, arg. 1 Job’s flesh and Job’s eye. -/
theorem the_bodily_reading_of_jobs_two_sayings_requires_both_an_organ_and_its_object
    (Kind : Type)
    (promise confession : Kind)
    (inFlesh saysEye bodily : Kind → Prop)
    (job : inFlesh promise ∧ saysEye confession)
    (firstReading : ∀ k, inFlesh k → bodily k)
    (secondReading : ∀ k, saysEye k → bodily k)
    : bodily promise ∧ bodily confession := ⟨firstReading _ job.1,secondReading _ job.2⟩

/-- ST I. 12.3, arg. 2 Beyond the eagle’s sight. -/
theorem augustines_conditional_yields_the_objection_only_if_the_new_eye_already_has_the_proposed_power
    (Kind : Type)
    (eye : Kind)
    (seesIncorporeal canBeRaised : Kind → Prop)
    (interpretation : seesIncorporeal eye)
    (elevation : ∀ f, seesIncorporeal f → canBeRaised f)
    : ∃ f, seesIncorporeal f ∧ canBeRaised f := ⟨eye,interpretation,elevation _ interpretation⟩

/-- ST I. 12.3, arg. 3 What Isaiah saw upon the throne. -/
theorem inferring_an_original_sensation_of_god_from_isaiahs_image_requires_identity_of_its_intended_object
    (Kind : Type)
    (image god : Kind)
    (signifies receivedFrom : Kind → Kind → Prop)
    (sensed : Kind → Prop)
    (prophecy : signifies image god)
    (senseOrigin : ∃ x, receivedFrom image x ∧ sensed x)
    (identity : ∀ x, receivedFrom image x → signifies image god → x = god)
    : sensed god := by obtain ⟨x,h,s⟩ := senseOrigin; exact identity _ h prophecy ▸ s

/-- ST I. 12.3, s. c. Augustine’s letter to Paulina. -/
theorem augustines_letter_to_paulina_excludes_the_bodily_mode_even_in_the_angelic_life
    (Kind : Type)
    (futureVision : Kind)
    (accordingToBody ordinaryVisibleMode : Kind → Prop)
    (letter : ¬ ordinaryVisibleMode futureVision)
    (manner : ∀ k, accordingToBody k → ordinaryVisibleMode k)
    : ¬ accordingToBody futureVision := fun h => letter (manner _ h)

/-- ST I. 12.3, co. The scope of an organic power. -/
theorem the_organ_argument_applies_to_imagination_as_well_as_to_external_sight
    (Kind Person : Type)
    (god : Kind)
    (eye imagination : Person)
    (sensitive organic : Person → Prop)
    (sees : Person → Kind → Prop)
    (bodily : Kind → Prop)
    (powers : sensitive eye ∧ sensitive imagination)
    (organs : ∀ f, sensitive f → organic f)
    (proportion : ∀ f x, organic f → sees f x → bodily x)
    (godIsSpirit : ¬ bodily god)
    : ¬ sees eye god ∧ ¬ sees imagination god := by have h := bodily_sense_cannot_see_incorporeal_essence Kind Person god sensitive organic sees bodily organs proportion godIsSpirit; exact ⟨h _ powers.1,h _ powers.2⟩

/-- ST I. 12.3, ad 1 The subject, the organ and the eye of the heart. -/
theorem job_can_speak_of_the_resurrected_knower_in_the_flesh_and_of_the_eye_of_the_heart
    (Person : Type)
    (job : Person)
    (embodied inwardVision usesEye : Person → Prop)
    (resurrection : embodied job)
    (heart : inwardVision job)
    (distinction : ∀ p, inwardVision p → ¬ usesEye p)
    : (∃ p, embodied p ∧ inwardVision p) ∧ ¬ (∀ p, embodied p → usesEye p) := ⟨⟨job,resurrection,heart⟩,fun all => distinction _ heart (all _ resurrection)⟩

/-- ST I. 12.3, ad 2 Augustine’s two proposals and Aquinas’s determination. -/
theorem seeing_a_renewed_body_can_make_its_governor_immediately_recognizable_to_another_power
    (Kind : Type)
    (body : Kind)
    (seen manifestGovernance : Kind → Prop)
    (intellectIsClear : Prop)
    (recognizesGovernor : Kind → Prop)
    (sight : seen body)
    (renewal : manifestGovernance body)
    (perfected : intellectIsClear)
    (recognition : ∀ k, seen k → manifestGovernance k → intellectIsClear → recognizesGovernor k)
    : ∃ k, seen k ∧ recognizesGovernor k := ⟨body,sight,recognition _ sight renewal perfected⟩

/-- ST I. 12.3, ad 3 The prophetic image and its referent. -/
theorem an_image_in_a_prophet_can_signify_one_other_than_the_sensible_form_it_presents
    (Kind : Type)
    (image god : Kind)
    (seenInImagination : Kind → Prop)
    (signifies : Kind → Kind → Prop)
    (vision : seenInImagination image)
    (prophecy : signifies image god)
    (distinction : image ≠ god)
    : ∃ x, seenInImagination x ∧ signifies x god ∧ x ≠ god := ⟨image,vision,prophecy,distinction⟩

/-- ST I. 12.4, arg. 1 Dionysius’s angelic mirror. -/
theorem the_mirror_argument_requires_an_angelic_self_image_to_present_its_exemplar_essentially
    (Kind : Type)
    (angel god : Kind)
    (naturallyKnows : Kind → Kind → Prop)
    (reflects : Kind → Kind → Prop)
    (self : naturallyKnows angel angel)
    (image : reflects angel god)
    (mirrorRule : ∀ x y, naturallyKnows x x → reflects x y → naturallyKnows x y)
    : naturallyKnows angel god := mirrorRule _ _ self image

/-- ST I. 12.4, arg. 2 Is a perfect angelic intellect unlimited?. -/
theorem the_angelic_perfection_objection_assumes_every_inaccessibility_would_be_a_defect_in_what_is_due
    (Kind : Type)
    (god : Kind)
    (maximal accessible : Kind → Prop)
    (privativeDefect : Prop)
    (object : maximal god)
    (explanation : ∀ k, maximal k → ¬ accessible k → privativeDefect)
    (perfect : ¬ privativeDefect)
    : accessible god := Classical.byContradiction (fun h => perfect (explanation _ object h))

/-- ST I. 12.4, arg. 3 A generalization from the eye. -/
theorem the_objection_transfers_the_limit_of_material_sense_to_every_created_faculty
    (Kind : Type)
    (intellect : Kind)
    (naturallyAccessible accessible : Kind → Prop)
    (blessed : accessible intellect)
    (generalization : ∀ f, ¬ naturallyAccessible f → ¬ accessible f)
    : naturallyAccessible intellect := Classical.byContradiction (fun h => generalization _ h blessed)

/-- ST I. 12.4, s. c. Romans and John on eternal life. -/
theorem joining_pauls_gift_with_johns_account_of_eternal_life_places_vision_under_grace
    (Person : Type)
    (sees enjoysLife receivesGrace naturalAlone : Person → Prop)
    (john : ∀ p, sees p → enjoysLife p)
    (paul : ∀ p, enjoysLife p → receivesGrace p)
    (opposition : ∀ p, sees p → receivesGrace p → ¬ naturalAlone p)
    : ∀ p, sees p → receivesGrace p ∧ ¬ naturalAlone p := fun p h => ⟨paul _ (john _ h),opposition _ h (paul _ (john _ h))⟩

/-- ST I. 12.4, co. Singulars, abstractions and subsistent being. -/
theorem naturally_distinguishing_universal_form_from_individual_matter_separates_intellect_from_sense
    (Kind : Type)
    (humanNature angel : Kind)
    (consideredUniversally existsInMatter subsistsImmaterially ownBeing : Kind → Prop)
    (human : consideredUniversally humanNature ∧ existsInMatter humanNature)
    (angelic : subsistsImmaterially angel ∧ ¬ ownBeing angel)
    (embodied : ∀ k, existsInMatter k → ¬ ownBeing k)
    : ¬ (∀ k, consideredUniversally k → ownBeing k) ∧ ¬ (∀ k, subsistsImmaterially k → ownBeing k) := ⟨fun all => embodied _ human.2 (all _ human.1),fun all => angelic.2 (all _ angelic.1)⟩

/-- ST I. 12.4, ad 1 What the mirror can disclose. -/
theorem the_angelic_mirror_is_an_instance_of_the_limit_on_essential_vision_through_a_created_species
    (Kind : Type)
    (mirror : Kind)
    (created represents finiteMode essentialThrough indicatesGod : Kind → Prop)
    (image : created mirror ∧ indicatesGod mirror)
    (determinate : ∀ f, created f → finiteMode f)
    (inadequate : ∀ f, finiteMode f → ¬ represents f)
    (medium : ∀ f, essentialThrough f → represents f)
    : indicatesGod mirror ∧ ¬ essentialThrough mirror := ⟨image.2,no_created_species_suffices_for_vision Kind created represents finiteMode essentialThrough determinate inadequate medium _ image.1⟩

/-- ST I. 12.4, ad 2 Privation and simple absence. -/
theorem the_angel_can_have_every_due_excellence_while_lacking_a_higher_one
    (Kind : Type)
    (divineExcellence : Kind)
    (due has : Kind → Prop)
    (angelicPerfection : ∀ k, due k → has k)
    (higher : ¬ has divineExcellence)
    : (∃ k, ¬ has k ∧ ¬ due k) ∧ ¬ (∃ k, due k ∧ ¬ has k) := ⟨⟨divineExcellence,higher,fun d => higher (angelicPerfection _ d)⟩,fun ⟨k,d,n⟩ => n (angelicPerfection _ d)⟩

/-- ST I. 12.4, ad 3 Abstraction and the capacity for elevation. -/
theorem abstraction_supplies_a_distinction_between_the_intellect_and_an_organic_sense_in_the_elevation_argument
    (Kind : Type)
    (eye human angel : Kind)
    (abstracts immaterial canBeElevated : Kind → Prop)
    (faculties : ¬ abstracts eye ∧ abstracts human ∧ abstracts angel)
    (signOfMode : ∀ f, abstracts f → immaterial f)
    (grace : ∀ f, immaterial f → canBeElevated f)
    : canBeElevated human ∧ canBeElevated angel ∧ ¬ (∀ f, abstracts f) := ⟨grace _ (signOfMode _ faculties.2.1),grace _ (signOfMode _ faculties.2.2),fun all => faculties.1 (all _)⟩

end Aquinas.Prima
