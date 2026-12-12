import Scholasticism.Lombard.TrinitarianWitnessArguments
import Scholasticism.Aquinas.OneExemplarAndSeveralObjects

namespace Aquinas.Prima

/-- ST I. 12.11, arg. 1 Jacob and Paul on seeing face to face. -/
theorem transferring_pauls_future_sense_of_face_to_face_to_jacob_yields_a_mortal_witness
    (Person : Type)
    (jacob : Person)
    (inLife faceToFace seesEssence : Person → Prop)
    (genesis : inLife jacob ∧ faceToFace jacob)
    (paulineReading : ∀ p, faceToFace p → seesEssence p)
    : ∃ p, inLife p ∧ seesEssence p := ⟨jacob,genesis.1,paulineReading _ genesis.2⟩

/-- ST I. 12.11, arg. 2 Mouth to mouth in Numbers. -/
theorem the_objector_reads_numbers_as_attesting_essential_vision_to_moses_before_his_death
    (Person : Type)
    (moses : Person)
    (lives openSpeech sees : Person → Prop)
    (numbers : lives moses ∧ openSpeech moses)
    (interpretation : ∀ p, openSpeech p → sees p)
    : ∃ p, lives p ∧ sees p := ⟨moses,numbers.1,interpretation _ numbers.2⟩

/-- ST I. 12.11, arg. 3 Two readers and the truth they share. -/
theorem judging_in_a_common_truth_entails_essential_sight_only_if_the_standard_itself_is_directly_seen
    (Person Kind : Type)
    (first second : Person)
    (truth : Kind)
    (judgesBy seesInItself : Person → Kind → Prop)
    (agreement : judgesBy first truth ∧ judgesBy second truth)
    (bridge : ∀ p k, judgesBy p k → seesInItself p k)
    : seesInItself first truth ∧ seesInItself second truth := ⟨bridge _ _ agreement.1,bridge _ _ agreement.2⟩

/-- ST I. 12.11, arg. 4 How is God in the soul?. -/
theorem the_presence_argument_requires_every_essential_presence_to_be_presence_as_an_intelligible_object
    (Kind : Type)
    (god : Kind)
    (reallyPresent presentAsObject intellectuallySeen : Kind → Prop)
    (indwelling : reallyPresent god)
    (inference : ∀ k, reallyPresent k → presentAsObject k)
    (augustine : ∀ k, presentAsObject k → intellectuallySeen k)
    : intellectuallySeen god := augustine _ (inference _ indwelling)

/-- ST I. 12.11, s. c. Exodus and its gloss. -/
theorem the_gloss_on_exodus_distinguishes_mortal_apparitions_from_vision_of_the_nature
    (Person : Type)
    (prophet : Person)
    (ordinary seesImage seesNature : Person → Prop)
    (appearance : ordinary prophet ∧ seesImage prophet)
    (gloss : ∀ p, ordinary p → ¬ seesNature p)
    : ∃ p, seesImage p ∧ ¬ seesNature p := ⟨prophet,appearance.2,gloss _ appearance.1⟩

/-- ST I. 12.11, co. The ordinary condition of a purely human knower. -/
theorem a_materially_derived_representation_cannot_mediate_essential_vision_in_the_ordinary_embodied_mode
    (Person Kind : Type)
    (ordinary sees : Person → Prop)
    (created determinate represents adequateMedium : Kind → Prop)
    (embodied : ∀ p, ordinary p → sees p → (∃ k, created k ∧ adequateMedium k))
    (limits : ∀ k, created k → determinate k)
    (inadequacy : ∀ k, determinate k → ¬ represents k)
    (medium : ∀ k, adequateMedium k → represents k)
    : ∀ p, ordinary p → ¬ sees p := by intro p o v; obtain ⟨k,c,m⟩ := embodied _ o v; exact no_created_species_suffices_for_vision Kind created represents determinate adequateMedium limits inadequacy medium _ c m

/-- ST I. 12.11, ad 1 Two readings of Jacob’s words. -/
theorem jacobs_words_admit_representative_prophecy_or_an_exceptional_contemplation
    (imageVision elevatedContemplation reportedFace : Prop)
    (alternatives : imageVision ∨ elevatedContemplation)
    (firstReading : imageVision → reportedFace)
    (secondReading : elevatedContemplation → reportedFace)
    : reportedFace := alternatives.elim firstReading secondReading

/-- ST I. 12.11, ad 2 Moses, Paul and suspension of the senses. -/
theorem a_rapture_while_living_preserves_the_exclusion_of_vision_in_ordinary_sensory_activity
    (Person : Type)
    (moses paul : Person)
    (living sees usesSenses : Person → Prop)
    (cases : (living moses ∧ sees moses) ∧ (living paul ∧ sees paul))
    (ordinary : ∀ p, usesSenses p → ¬ sees p)
    : (living moses ∧ ¬ usesSenses moses) ∧ (living paul ∧ ¬ usesSenses paul) := ⟨⟨cases.1.1,fun h => ordinary _ h cases.1.2⟩,⟨cases.2.1,fun h => ordinary _ h cases.2.2⟩⟩

/-- ST I. 12.11, ad 3 The sun as a source of light. -/
theorem illumination_by_a_source_does_not_require_seeing_the_source_itself
    (Person : Type)
    (observer : Person)
    (judgesUnderLight seesSource : Person → Prop)
    (daylight : judgesUnderLight observer)
    (gaze : ¬ seesSource observer)
    : ¬ (∀ p, judgesUnderLight p → seesSource p) := fun all => gaze (all _ daylight)

/-- ST I. 12.11, ad 4 The mode proper to the blessed. -/
theorem general_divine_presence_is_distinct_from_presence_as_the_immediate_object_of_vision
    (Person : Type)
    (pilgrim : Person)
    (presentByEssence presentToKnowledge seesIntellectually : Person → Prop)
    (common : presentByEssence pilgrim)
    (ordinary : ¬ presentToKnowledge pilgrim)
    (requiresObject : ∀ p, seesIntellectually p → presentToKnowledge p)
    : presentByEssence pilgrim ∧ ¬ seesIntellectually pilgrim := ⟨common,fun h => ordinary (requiresObject _ h)⟩

/-- ST I. 12.12, arg. 1 Reason and simple form. -/
theorem the_boethian_limit_on_grasping_simple_form_excludes_all_knowledge_only_under_an_extra_equivalence
    (Kind : Type)
    (god : Kind)
    (simple knowsWhat knowsNaturally : Kind → Prop)
    (simplicity : simple god)
    (boethius : ∀ k, simple k → ¬ knowsWhat k)
    (identification : ∀ k, knowsNaturally k → knowsWhat k)
    : ¬ knowsNaturally god := fun h => boethius _ simplicity (identification _ h)

/-- ST I. 12.12, arg. 2 Whose phantasm must be present?. -/
theorem the_phantasm_requirement_excludes_god_only_if_the_image_must_be_of_the_same_object
    (Kind : Type)
    (god : Kind)
    (hasOwnPhantasm naturallyKnown incorporeal : Kind → Prop)
    (divine : incorporeal god)
    (limit : ∀ k, incorporeal k → ¬ hasOwnPhantasm k)
    (requirement : ∀ k, naturallyKnown k → hasOwnPhantasm k)
    : ¬ naturallyKnown god := fun h => limit _ divine (requirement _ h)

/-- ST I. 12.12, arg. 3 The purified eye of the mind. -/
theorem the_purity_objection_needs_a_restriction_covering_every_kind_of_divine_knowledge
    (Person : Type)
    (impureKnower : Person)
    (knowsByReason knowsGod pure : Person → Prop)
    (caseGiven : ¬ pure impureKnower)
    (entailment : ∀ p, knowsByReason p → knowsGod p)
    (broadPurity : ∀ p, knowsGod p → pure p)
    : ¬ knowsByReason impureKnower := fun h => caseGiven (broadPurity _ (entailment _ h))

/-- ST I. 12.12, s. c. Romans on what may be known. -/
theorem pauls_manifestation_claim_yields_a_natural_object_of_knowledge_on_the_stated_interpretation
    (Kind : Type)
    (truth : Kind)
    (concerningGod manifest naturallyKnowable : Kind → Prop)
    (paul : concerningGod truth ∧ manifest truth)
    (reading : ∀ k, manifest k → naturallyKnowable k)
    : ∃ k, concerningGod k ∧ naturallyKnowable k := ⟨truth,paul.1,reading _ paul.2⟩

/-- ST I. 12.12, co. The reach of a proof from effects. -/
theorem the_causal_description_of_an_effect_yields_an_existent_cause_without_defining_its_essence
    (Kind : Type)
    (effect god : Kind)
    (existsNow isFirst : Kind → Prop)
    (causes : Kind → Kind → Prop)
    (comprehendsEssence : Kind → Prop)
    (observed : existsNow effect)
    (dependence : existsNow effect → (∃ c, causes c effect))
    (priority : ∀ c, causes c effect → existsNow c)
    (description : ∀ c, causes c effect → isFirst c)
    (identification : ∀ c, isFirst c → c = god)
    (limited : ¬ comprehendsEssence god)
    : existsNow god ∧ ¬ comprehendsEssence god := by obtain ⟨c,h,f⟩ := proper_cause_from_effect existsNow causes isFirst effect observed dependence priority description; exact ⟨identification _ f ▸ h,limited⟩

/-- ST I. 12.12, ad 1 Knowing whether it is. -/
theorem existential_knowledge_of_a_simple_thing_can_be_present_without_quidditative_knowledge
    (Kind : Type)
    (god : Kind)
    (knownToExist knownInEssence : Kind → Prop)
    (cause : knownToExist god)
    (limit : ¬ knownInEssence god)
    : ¬ (∀ k, knownToExist k → knownInEssence k) := fun all => limit (all _ cause)

/-- ST I. 12.12, ad 2 From the image of an effect. -/
theorem the_phantasm_of_an_effect_can_be_the_sensory_start_of_knowledge_of_its_cause
    (Kind : Type)
    (image effect god : Kind)
    (presents causedBy reaches : Kind → Kind → Prop)
    (phantasm : presents image effect)
    (relation : causedBy effect god)
    (reasoning : ∀ i e c, presents i e → causedBy e c → reaches i c)
    : reaches image god := reasoning _ _ _ phantasm relation

/-- ST I. 12.12, ad 3 Augustine corrects his prayer. -/
theorem augustines_reconsideration_supplies_a_counterexample_to_purity_as_a_condition_of_all_true_judgment
    (Person Kind : Type)
    (p : Person)
    (truth : Kind)
    (pure : Person → Prop)
    (knows : Person → Kind → Prop)
    (caseGiven : ¬ pure p ∧ knows p truth)
    : ¬ (∀ x k, knows x k → pure x) := fun all => caseGiven.1 (all _ _ caseGiven.2)

/-- ST I. 12.12, ad 3 A fixed object and two ways of knowing it. -/
theorem the_same_divine_object_can_be_known_naturally_by_an_impure_person_without_granting_that_person_essential_vision
    (Person Kind : Type)
    (inquirer : Person)
    (god natural vision : Kind)
    (knows : Person → Kind → Kind → Prop)
    (pure : Person → Prop)
    (naturalCase : knows inquirer god natural)
    (unclean : ¬ pure inquirer)
    (condition : ∀ m, knows m god vision → pure m)
    : natural ≠ vision ∧ ¬ knows inquirer god vision ∧ ¬ (∀ m s, knows m god s → pure m) := by
  have h := Lombard.the_counterexample_to_undifferentiated_knowledge_leaves_open_a_purity_condition_for_its_specified_object_and_mode inquirer god god natural vision knows pure naturalCase unclean condition
  exact ⟨fun e => h.2.2 ⟨rfl,e⟩,fun v => unclean (h.1 _ v),fun all => unclean (all _ _ naturalCase)⟩

end Aquinas.Prima
