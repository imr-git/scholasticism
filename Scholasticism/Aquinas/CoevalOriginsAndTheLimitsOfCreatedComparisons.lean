import Scholasticism.Aquinas.EqualPerfectionWithoutBodilyMeasure

namespace Aquinas.Prima

inductive OriginComparison42 where
  | pointToLine
  | sunRay
  | sealImpression
  | implantedWill
  | inherentAccident
  | abstractedForm
  | awakenedWill
  | materialStatue
  | producedMotion
  | speciesFromGenus
  | chestFromPlan
  | humanBirth
  | radiance
  | emission
  | image
  | progression
  | overflow
  | motion
  | action
  | will
  | typePattern
  deriving DecidableEq

def comparisonsInTheSumma42 : List OriginComparison42 :=
  [.pointToLine, .sunRay, .sealImpression, .implantedWill, .inherentAccident, .abstractedForm, .awakenedWill, .materialStatue, .producedMotion, .speciesFromGenus, .chestFromPlan, .humanBirth]

def comparisonsInCandidus42 : List OriginComparison42 :=
  [.radiance, .sunRay, .pointToLine, .emission, .image, .sealImpression, .progression, .overflow, .motion, .action, .will, .typePattern]

/-- ST I. 42.2, arg. 1 Two witnesses to twelve modes. -/
theorem the_two_twelve_member_lists_share_some_comparisons_but_not_the_order_or_the_closing_example_of_human_birth

    : comparisonsInTheSumma42.length = 12 ∧ comparisonsInCandidus42.length = 12 ∧ comparisonsInTheSumma42 ≠ comparisonsInCandidus42 ∧ OriginComparison42.humanBirth ∈ comparisonsInTheSumma42 ∧ ¬ (OriginComparison42.humanBirth ∈ comparisonsInCandidus42) := by decide

/-- ST I. 42.2, arg. 1 The first six comparisons. -/
theorem the_created_analogies_exhibit_failures_of_simplicity_nature_subsistence_and_consubstantial_production
    (Kind : Type)
    (point ray stamp planted accident formImage : Kind)
    (lacksSimplicity otherNature otherSubstance lacksPower lacksSubsistence complete : Kind → Prop)
    (dataA : lacksSimplicity point ∧ otherNature ray)
    (dataB : (otherSubstance stamp ∧ lacksPower stamp) ∧ otherSubstance planted)
    (dataC : lacksSubsistence accident ∧ lacksSimplicity formImage)
    (exclusion : ∀ k, lacksSimplicity k ∨ otherNature k ∨ otherSubstance k ∨ lacksPower k ∨ lacksSubsistence k → ¬ complete k)
    : (¬ complete point ∧ ¬ complete ray ∧ ¬ complete stamp) ∧ ¬ complete planted ∧ ¬ complete accident ∧ ¬ complete formImage := by
  exact ⟨⟨exclusion _ (Or.inl dataA.1),exclusion _ (Or.inr (Or.inl dataA.2)),exclusion _ (Or.inr (Or.inr (Or.inl dataB.1.1)))⟩,exclusion _ (Or.inr (Or.inr (Or.inl dataB.2))),exclusion _ (Or.inr (Or.inr (Or.inr (Or.inr dataC.1)))),exclusion _ (Or.inl dataC.2)⟩

/-- ST I. 42.2, arg. 1 The last six comparisons. -/
theorem a_time_of_awakening_or_birth_material_shaping_a_moved_effect_and_generic_predication_limit_the_remaining_comparisons
    (Kind : Type)
    (awakened statue motionCase genusCase birth : Kind)
    (delayed material madeEffect generic complete : Kind → Prop)
    (cases : delayed awakened ∧ material statue ∧ madeEffect motionCase ∧ generic genusCase ∧ delayed birth)
    (exclusions : ∀ k, delayed k ∨ material k ∨ madeEffect k ∨ generic k → ¬ complete k)
    : (¬ complete awakened ∧ ¬ complete statue ∧ ¬ complete motionCase) ∧ ¬ complete genusCase ∧ ¬ complete birth := by
  exact ⟨⟨exclusions _ (Or.inl cases.1),exclusions _ (Or.inr (Or.inl cases.2.1)),exclusions _ (Or.inr (Or.inr (Or.inl cases.2.2.1)))⟩,exclusions _ (Or.inr (Or.inr (Or.inr cases.2.2.2.1))),exclusions _ (Or.inl cases.2.2.2.2)⟩

/-- ST I. 42.2, arg. 1 The scope of the objection. -/
theorem deriving_inequality_in_one_of_two_respects_requires_covering_every_origin_by_the_defective_examples
    (Kind : Type)
    (divineOrigin : Kind)
    (classified unequalNature unequalDuration : Kind → Prop)
    (exhaustive : classified divineOrigin)
    (limits : ∀ k, classified k → unequalNature k ∨ unequalDuration k)
    : ¬ (¬ unequalNature divineOrigin ∧ ¬ unequalDuration divineOrigin) := fun h => (limits _ exhaustive).elim h.1 h.2

/-- ST I. 42.2, arg. 2 Two senses of beginning. -/
theorem calling_every_origin_a_beginning_in_duration_would_exclude_an_eternal_son_and_spirit
    (Person : Type)
    (son spirit : Person)
    (fromAnother begins eternal : Person → Prop)
    (origins : fromAnother son ∧ fromAnother spirit)
    (temporal : ∀ p, fromAnother p → begins p)
    (timeless : ∀ p, eternal p → ¬ begins p)
    : ¬ eternal son ∧ ¬ eternal spirit := ⟨fun e => timeless _ e (temporal _ origins.1),fun e => timeless _ e (temporal _ origins.2)⟩

/-- ST I. 42.2, arg. 3 Beginning and ceasing to be. -/
theorem the_proposed_symmetry_between_corruption_and_generation_would_require_a_prior_absence_of_the_generated_son
    (Person Kind : Type)
    (son : Person)
    (born : Person → Prop)
    (existsAt : Person → Kind → Prop)
    (given : born son)
    (reversal : ∀ p, born p → (∃ t, ¬ existsAt p t))
    : (∃ t, ¬ existsAt son t) ∧ ¬ (∀ t, existsAt son t) := by
  obtain ⟨t,no⟩ := reversal _ given
  exact ⟨⟨t,no⟩,fun all => no (all t)⟩

/-- ST I. 42.2, arg. 4 The objector’s two temporal models. -/
theorem distinctively_temporal_readings_of_always_being_born_and_born_at_one_instant_each_imply_a_deficiency
    (Kind : Type)
    (existsSon finished : Kind → Prop)
    (ongoing dated : Prop)
    (division : ongoing ∨ dated)
    (incomplete : ongoing → (∀ t, ¬ finished t))
    (earlier : dated → (∃ t, ¬ existsSon t))
    : ¬ ((∃ t, finished t) ∧ (∀ t, existsSon t)) := by
  rintro ⟨⟨t,done⟩,ever⟩
  rcases division with h | h
  · exact incomplete h t done
  · obtain ⟨s,no⟩ := earlier h
    exact no (ever s)

/-- ST I. 42.2, s. c. The creed’s mutual coeternity. -/
theorem mutual_coeternity_precludes_a_date_at_which_one_person_existed_in_the_absence_of_another
    (Person Kind : Type)
    (father son spirit : Person)
    (existsAt : Person → Kind → Prop)
    (fs : ∀ t, existsAt father t ↔ existsAt son t)
    (sh : ∀ t, existsAt son t ↔ existsAt spirit t)
    : ¬ (∃ t, existsAt father t ∧ ¬ existsAt son t) ∧ ¬ (∃ t, existsAt son t ∧ ¬ existsAt spirit t) := ⟨fun ⟨t,h,no⟩ => no ((fs t).1 h),fun ⟨t,h,no⟩ => no ((sh t).1 h)⟩

/-- ST I. 42.2, co. The three ways an effect can be late. -/
theorem choice_of_time_immature_power_and_a_successive_action_exhaust_the_proposed_explanations_of_delay
    (Kind : Type)
    (fatherExists sonExists choosesLater immature successive : Kind → Prop)
    (analysis : ∀ t, fatherExists t → ¬ sonExists t → choosesLater t ∨ immature t ∨ successive t)
    (natural : ∀ t, ¬ choosesLater t)
    (perfect : ∀ t, ¬ immature t)
    (instantaneous : ∀ t, ¬ successive t)
    : (∀ t, fatherExists t → sonExists t) ∧ ¬ (∃ t, fatherExists t ∧ ¬ sonExists t) := by
  classical
  have no : ∀ t, fatherExists t → sonExists t := by
    intro t h
    by_contra missing
    exact (analysis t h missing).elim (natural t) (fun cases => cases.elim (perfect t) (instantaneous t))
  exact ⟨no,fun ⟨t,h,missing⟩ => missing (no t h)⟩

/-- ST I. 42.2, ad 1 The Ephesian homily’s three comparisons. -/
theorem radiance_word_and_son_evidence_different_perfections_and_their_evidence_can_be_combined
    (Kind : Type)
    (brightness word son coeternity impassibility consubstantiality : Kind)
    (warrants : Kind → Kind → Prop)
    (data : warrants brightness coeternity ∧ warrants word impassibility ∧ warrants son consubstantiality)
    (boundary : ¬ warrants son coeternity)
    : ((∃ a, warrants a coeternity) ∧ (∃ a, warrants a impassibility) ∧ (∃ a, warrants a consubstantiality)) ∧ ¬ (∀ p, warrants son p) := ⟨⟨⟨_,data.1⟩,⟨_,data.2.1⟩,⟨_,data.2.2⟩⟩,fun all => boundary (all coeternity)⟩

/-- ST I. 42.2, ad 1 Why the Word is the closest comparison here. -/
theorem an_intellectual_word_need_not_lag_behind_an_intellect_that_never_passes_from_potentiality_to_act
    (Kind : Type)
    (divineIntellect humanLearner : Kind)
    (delayedWord passesToAct : Kind → Prop)
    (rule : ∀ i, delayedWord i → passesToAct i)
    (pure : ¬ passesToAct divineIntellect)
    (contrast : delayedWord humanLearner)
    : ¬ delayedWord divineIntellect ∧ passesToAct humanLearner ∧ humanLearner ≠ divineIntellect := by
  have no := fun h => pure (rule _ h)
  exact ⟨no,rule _ contrast,fun e => no (e ▸ contrast)⟩

/-- ST I. 42.2, ad 2 The order of origin is a different order. -/
theorem a_begotten_eternal_son_can_have_a_personal_principle_without_a_beginning_in_duration
    (Person : Type)
    (father son : Person)
    (everlasting born unbegotten : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (origin : fromPerson son father)
    (eternal : everlasting son)
    (generation : born son)
    (source : unbegotten father)
    (opposition : ∀ p, unbegotten p → ¬ born p)
    : (fromPerson son father ∧ father ≠ son) ∧ ¬ (∀ p, everlasting p → unbegotten p) := Lombard.a_principle_from_a_principle_can_be_coeternal_with_the_unbegotten_source father son everlasting born unbegotten fromPerson origin eternal generation source opposition

/-- ST I. 42.2, ad 3 The restricted symmetry. -/
theorem a_real_change_in_corruption_does_not_make_every_birth_a_change
    (Person : Type)
    (son : Person)
    (born corrupts changes : Person → Prop)
    (birth : born son)
    (immutability : ¬ changes son)
    (corruption : ∀ p, corrupts p → changes p)
    : ¬ corrupts son ∧ ¬ (∀ p, born p → changes p) := ⟨fun h => immutability (corruption _ h),fun all => immutability (all _ birth)⟩

/-- ST I. 42.2, ad 4 Always born and always being born. -/
theorem the_permanence_of_eternal_sonship_and_the_completeness_of_birth_exclude_both_lateness_and_incompletion
    (Kind : Type)
    (isSon born : Kind → Prop)
    (permanent : ∀ t, isSon t)
    (completed : ∀ t, isSon t → born t)
    : (∀ t, born t) ∧ ¬ (∃ t, ¬ born t) ∧ ¬ (∃ t, ¬ isSon t) := by
  have h := Lombard.eternal_generation_excludes_an_unfinished_birth isSon born permanent completed
  exact ⟨h.1,h.2,fun ⟨t,no⟩ => no (permanent t)⟩

end Aquinas.Prima
