import Scholasticism.Aquinas.SupplementFiveReceptacles

namespace Aquinas.Supplement

/-- ST Suppl. 70.1. The list in De spiritu et anima (objection 1). -/
theorem including_imagination_in_a_list_of_retained_powers_implies_sensory_survival_only_under_one_reading_of_retained
    (E : Type)
    (imagination : E)
    (carriedWithSoul actuallyRetained sensory : E → Prop)
    (list : carriedWithSoul imagination ∧ sensory imagination)
    (singleSense : ∀ p, carriedWithSoul p → actuallyRetained p)
    : ∃ p, sensory p ∧ actuallyRetained p := ⟨imagination, list.2, singleSense imagination list.1⟩

/-- ST Suppl. 70.1. Senses in De ecclesiasticis dogmatibus (objection 2). -/
theorem preserving_what_the_text_calls_sense_proves_preservation_of_external_sense_only_if_the_term_is_univocal
    (E : Type)
    (citedExpression : E)
    (stillPresent externalSense : E → Prop)
    (quotation : stillPresent citedExpression)
    (lexicalAssumption : externalSense citedExpression)
    : ∃ p, stillPresent p ∧ externalSense p := ⟨citedExpression, quotation, lexicalAssumption⟩

/-- ST Suppl. 70.1. The disjunction of essence and natural property (objection 3). -/
theorem an_essential_property_or_a_natural_property_of_a_surviving_subject_will_remain_if_both_rules_apply_to_the_same_subject
    (E : Type)
    (power : E)
    (essential natural persists : E → Prop)
    (alternatives : essential power ∨ natural power)
    (first : ∀ p, essential p → persists p)
    (second : ∀ p, natural p → persists p)
    : persists power := alternatives.elim (first power) (second power)

/-- ST Suppl. 70.1. A whole lacking one of its parts (objection 4). -/
theorem the_integrity_objection_requires_the_missing_power_to_be_a_constitutive_part_of_the_whole
    (E : Type)
    (whole power : E)
    (hasConstitutivePart presentlyContains : E → E → Prop)
    (intact : E → Prop)
    (part : hasConstitutivePart whole power)
    (rule : ∀ x p, intact x → hasConstitutivePart x p → presentlyContains x p)
    (absent : ¬ presentlyContains whole power)
    : ¬ intact whole := fun h => absent (rule whole power h part)

/-- ST Suppl. 70.1. Different contributors to one meritorious action (objection 5). -/
theorem the_argument_from_cooperation_in_merit_needs_its_reward_rule_to_cover_accidental_principles_as_well_as_constitutive_parts
    (E : Type)
    (body faculty : E)
    (sharesInMerit sharesInReward : E → Prop)
    (participants : sharesInMerit body ∧ sharesInMerit faculty)
    (transferRule : ∀ x, sharesInMerit x → sharesInReward x)
    : sharesInReward body ∧ sharesInReward faculty := ⟨transferRule body participants.1, transferRule faculty participants.2⟩

/-- ST Suppl. 70.1. The numerical identity of a resurrected person (objection 6). -/
theorem the_identity_objection_transmits_a_loss_from_visual_power_to_eye_and_from_eye_to_person_only_with_both_identity_conditions
    (samePower sameEye samePerson : Prop)
    (powerNecessary : sameEye → samePower)
    (eyeNecessary : samePerson → sameEye)
    (replacement : ¬ samePower)
    : ¬ samePerson := fun h => replacement (powerNecessary (eyeNecessary h))

/-- ST Suppl. 70.1. Aristotle’s old man with a young eye (objection 7). -/
theorem restoration_of_sight_with_a_sound_organ_challenges_an_inference_to_irreversible_weakening_of_its_root
    (E : Type)
    (elder : E)
    (regainedSight rootPermanentlyWeakened : E → Prop)
    (youngEye : regainedSight elder)
    (criterion : ∀ p, rootPermanentlyWeakened p → ¬ regainedSight p)
    : ¬ rootPermanentlyWeakened elder := fun h => criterion elder h youngEye

/-- ST Suppl. 70.1. The contrary quotation from De ecclesiasticis dogmatibus (contrary argument 1). -/
theorem if_sense_belongs_to_the_composite_its_actual_exercise_cannot_be_inferred_from_persistence_of_the_soul_alone
    (E : Type)
    (sensation : E)
    (needsFlesh exercisedInSeparation : E → Prop)
    (quotation : needsFlesh sensation)
    (dependence : ∀ p, needsFlesh p → ¬ exercisedInSeparation p)
    : ¬ exercisedInSeparation sensation := dependence sensation quotation

/-- ST Suppl. 70.1. Aristotle’s qualified remark in Metaphysics XII (contrary argument 2). -/
theorem the_metaphysics_contrarys_qualified_claim_about_intellect_does_not_entail_survival_of_every_kind_of_power
    (E : Type)
    (intellect sense : E)
    (mayRemain : E → Prop)
    (reading : mayRemain intellect ∧ ¬ mayRemain sense)
    : (∃ p, mayRemain p) ∧ ¬ (∀ p, mayRemain p) := ⟨⟨intellect, reading.1⟩, fun h => reading.2 (h sense)⟩

/-- ST Suppl. 70.1. The separable power in De anima II (contrary argument 3). -/
theorem the_exclusive_separability_reading_excludes_a_nonintellectual_power_from_existing_in_act_apart_from_the_body
    (E : Type)
    (sensation : E)
    (separates intellectual : E → Prop)
    (deAnima : ∀ p, separates p → intellectual p)
    (distinction : ¬ intellectual sensation)
    : ¬ separates sensation := fun h => distinction (deAnima sensation h)

inductive FacultyInSupplement where | sight | hearing | nutrition | understanding | willing
inductive SubjectOfFaculty where | livingComposite | intellectiveSoul
def properSubjectOfFaculty : FacultyInSupplement → SubjectOfFaculty
  | .sight | .hearing | .nutrition => .livingComposite
  | .understanding | .willing => .intellectiveSoul
def survivesAsActualFaculty (f : FacultyInSupplement) : Prop :=
  properSubjectOfFaculty f = .intellectiveSoul
theorem the_proper_subject_of_an_operation_distinguishes_actual_persistence_from_persistence_in_its_root :
    ¬ survivesAsActualFaculty .sight ∧ ¬ survivesAsActualFaculty .hearing ∧
    ¬ survivesAsActualFaculty .nutrition ∧ survivesAsActualFaculty .understanding ∧
    survivesAsActualFaculty .willing := by
  simp [survivesAsActualFaculty, properSubjectOfFaculty]
theorem a_strictly_lower_natural_rank_for_each_new_mediating_faculty_cannot_continue_indefinitely
    (rank : Nat → Nat) : ¬ (∀ n, rank (n+1) < rank n) := by
  intro descends
  have bound (n : Nat) : rank n + n ≤ rank 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := descends n
      omega
  have := bound (rank 0 + 1)
  omega

/-- ST Suppl. 70.1. Two senses of carrying a power (reply 1). -/
theorem a_single_inventory_can_include_both_an_actual_intellective_power_and_a_sensory_power_retained_only_radically
    (E : Type)
    (intellect sense : E)
    (carried actual : E → Prop)
    (listed : carried intellect ∧ carried sense)
    (kinds : actual intellect ∧ ¬ actual sense)
    : (∃ p, carried p ∧ actual p) ∧ (∃ p, carried p ∧ ¬ actual p) := ⟨⟨intellect, listed.1, kinds.1⟩, ⟨sense, listed.2, kinds.2⟩⟩

/-- ST Suppl. 70.1. The alternatives for the word sense (reply 2). -/
theorem an_intellectual_sense_or_a_radically_retained_external_sense_can_both_satisfy_the_quotation_without_actual_external_sensation
    (E : Type)
    (citedExpression : E)
    (intellectual retainedRadically externalInAct : E → Prop)
    (readings : intellectual citedExpression ∨ retainedRadically citedExpression)
    (first : intellectual citedExpression → ¬ externalInAct citedExpression)
    (second : retainedRadically citedExpression → ¬ externalInAct citedExpression)
    : ¬ externalInAct citedExpression := readings.elim first second

/-- ST Suppl. 70.1. A principle and a subject (reply 3). -/
theorem being_the_origin_of_an_organic_capacity_does_not_make_the_soul_its_proper_subject
    (E : Type)
    (soul power : E)
    (originates inheresIn : E → E → Prop)
    (distinction : originates soul power ∧ ¬ inheresIn power soul)
    : ¬ (∀ s p, originates s p → inheresIn p s) := fun h => distinction.2 (h soul power distinction.1)

/-- ST Suppl. 70.1. An integral whole and a potential whole (reply 4). -/
theorem loss_of_a_participating_deputy_does_not_abolish_the_power_still_possessed_by_the_king
    (E : Type)
    (king deputy : E)
    (retainsPower : E → Prop)
    (analogy : retainsPower king ∧ ¬ retainsPower deputy)
    : king ≠ deputy ∧ retainsPower king := ⟨fun h => analogy.2 (h ▸ analogy.1), analogy.1⟩

/-- ST Suppl. 70.1. Constitutive parts and accidental powers (reply 5). -/
theorem the_body_and_an_accidental_faculty_can_both_cooperate_in_merit_while_only_the_body_is_a_constitutive_part_of_the_person
    (E : Type)
    (body faculty : E)
    (cooperates constituent : E → Prop)
    (bodyCase : cooperates body ∧ constituent body)
    (facultyCase : cooperates faculty ∧ ¬ constituent faculty)
    : ¬ (∀ x, cooperates x → constituent x) ∧ body ≠ faculty := ⟨fun h => facultyCase.2 (h faculty facultyCase.1), fun h => facultyCase.2 (h ▸ bodyCase.2)⟩

/-- ST Suppl. 70.1. The same water after heating and cooling (reply 6). -/
theorem sameness_of_water_across_a_change_of_temperature_is_a_counterexample_to_identifying_a_subject_by_each_operational_accident
    (E : Type)
    (earlier later : E)
    (water quality : E → Nat)
    (persists : water earlier = water later)
    (differentColdness : quality earlier ≠ quality later)
    : ¬ (∀ x y, water x = water y → quality x = quality y) := fun h => differentColdness (h earlier later persists)

/-- ST Suppl. 70.1. What ages in Aristotle’s example (reply 7). -/
theorem decline_of_the_aged_organ_is_compatible_with_an_undiminished_source_of_its_power
    (E : Type)
    (body soul : E)
    (weakened : E → Prop)
    (senescence : weakened body ∧ ¬ weakened soul)
    : body ≠ soul := fun h => senescence.2 (h ▸ senescence.1)

end Aquinas.Supplement
