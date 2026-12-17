import Scholasticism.Aquinas.SupplementCommunionAndCorrection

namespace Aquinas.Supplement

/-- ST Suppl. 21.3. Comparing spiritual penalty and temporal injury (objection 1). -/
theorem a_spiritual_penalty_exceeding_the_temporal_loss_is_disproportionate_only_if_loss_sets_the_ceiling_for_culpability
    (loss guilt penalty : Nat)
    (hierarchy : loss < penalty)
    (materialMeasure : guilt ≤ loss)
    : guilt < penalty := Nat.lt_of_le_of_lt materialMeasure hierarchy

/-- ST Suppl. 21.3. Returning evil for evil (objection 2). -/
theorem the_prohibition_on_returning_evil_excludes_a_penalty_only_under_the_retaliatory_description
    (E : Type)
    (sentence : E)
    (repaysEvil lawful : E → Prop)
    (classification : repaysEvil sentence)
    (apostolicRule : ∀ x, repaysEvil x → ¬ lawful x)
    : ¬ lawful sentence := apostolicRule sentence classification

/-- ST Suppl. 21.3. Ananias and Sapphira (contrary argument 1). -/
theorem the_acts_case_would_support_a_lesser_corrective_penalty_under_an_explicit_a_fortiori_rule
    (E : Type)
    (fraud : E)
    (graveSentenceRecorded lesserCensureMayBePermitted : E → Prop)
    (acts : graveSentenceRecorded fraud)
    (comparison : ∀ x, graveSentenceRecorded x → lesserCensureMayBePermitted x)
    : ∃ x, lesserCensureMayBePermitted x := ⟨fraud, comparison fraud acts⟩

/-- ST Suppl. 21.3. Gravity of the act’s voluntary disorder (reply 1). -/
theorem a_penalty_can_exceed_material_harm_without_exceeding_the_gravity_of_culpable_intention
    (materialHarm penalty culpability : Nat)
    (exceedsLoss : materialHarm < penalty)
    (measuredByWill : penalty ≤ culpability)
    : materialHarm < culpability ∧ ¬ culpability < penalty := ⟨Nat.lt_of_lt_of_le exceedsLoss measuredByWill, Nat.not_lt_of_ge measuredByWill⟩

/-- ST Suppl. 21.3. The benefit of correction (reply 2). -/
theorem benefit_through_correction_is_compatible_with_an_immediately_burdensome_measure
    (E : Type)
    (sentence : E)
    (burden corrects benefits : E → Prop)
    (cost : burden sentence)
    (improvement : corrects sentence)
    (therapeutic : ∀ x, corrects x → benefits x)
    : burden sentence ∧ benefits sentence := ⟨cost, therapeutic sentence improvement⟩

/-- ST Suppl. 21.4. The alleged impossibility of an unjust loss (objection 1). -/
theorem the_inviolability_of_interior_grace_excludes_every_external_effect_only_by_identifying_the_two
    (E : Type)
    (unjustSentence : E)
    (removesGrace hasExternalEffect : E → Prop)
    (interiorLimit : ¬ removesGrace unjustSentence)
    (identification : ∀ x, hasExternalEffect x → removesGrace x)
    : ¬ hasExternalEffect unjustSentence := fun h => interiorLimit (identification unjustSentence h)

/-- ST Suppl. 21.4. The pretension of the Pharisees (objection 2). -/
theorem jeromes_rejection_of_an_unjust_disposition_of_guilt_reaches_punishment_only_under_an_equivalence_of_effects
    (E : Type)
    (sentence : E)
    (changesGuilt imposesPenalty : E → Prop)
    (jerome : ¬ changesGuilt sentence)
    (assumedEquivalence : ∀ x, imposesPenalty x → changesGuilt x)
    : ¬ imposesPenalty sentence := fun h => jerome (assumedEquivalence sentence h)

/-- ST Suppl. 21.4. The injunction of a pastor (contrary argument 1). -/
theorem the_duty_to_take_an_unjust_order_seriously_indicates_a_possible_effect_under_the_stated_reason_for_fear
    (E : Type)
    (sentence : E)
    (shouldFear canHarm : E → Prop)
    (gregory : shouldFear sentence)
    (practicalReason : ∀ x, shouldFear x → canHarm x)
    : canHarm sentence := practicalReason sentence gregory

/-- ST Suppl. 21.4. An unjust deprivation of a means (reply 1). -/
theorem unjust_loss_of_a_disposition_for_grace_can_coexist_with_the_retention_of_grace
    (E : Type)
    (person : E)
    (wronglyDeprivedOfTeaching retainsGrace : E → Prop)
    (exampleOfTeaching : wronglyDeprivedOfTeaching person)
    (interiorGift : retainsGrace person)
    : ¬ (∀ x, wronglyDeprivedOfTeaching x → ¬ retainsGrace x) := fun h => h person exampleOfTeaching interiorGift

/-- ST Suppl. 21.4. Jerome’s object and the reach of ecclesiastical penalties (reply 2). -/
theorem an_unjustly_imposed_penalty_can_have_effect_without_deciding_the_subjects_guilt
    (E : Type)
    (person : E)
    (penaltyHasEffect guiltyOfAllegedAct : E → Prop)
    (proceduralEffect : penaltyHasEffect person)
    (innocence : ¬ guiltyOfAllegedAct person)
    : ∃ x, penaltyHasEffect x ∧ ¬ guiltyOfAllegedAct x := ⟨person, proceduralEffect, innocence⟩

/-- ST Suppl. 21.1, main answer. Sacramental participation presupposes communion. -/
theorem baptismal_communion_admits_exactly_three_participation_states
    (inFellowship receivesSacraments : Bool) :
    (receivesSacraments = true → inFellowship = true) ↔
      ((inFellowship = true ∧ receivesSacraments = true) ∨
       (inFellowship = true ∧ receivesSacraments = false) ∨
       (inFellowship = false ∧ receivesSacraments = false)) := by
  cases inFellowship <;> cases receivesSacraments <;> decide

/-- The main answer in Suppl. 21.4 distinguishes three evaluations of a sentence. -/
structure CensureAssessment where
  properMotive : Bool
  nullifyingDefect : Bool
  correctOnFacts : Bool

def CensureAssessment.externallyOperative (s : CensureAssessment) : Bool :=
  !s.nullifyingDefect

/-- ST Suppl. 21.4. Neither the judge's motive nor the truth of an accusation alone
    fixes the external operation of a sentence under the article's validity rule. -/
theorem validity_can_persist_with_bad_motive_or_an_innocent_subject :
    (∃ s : CensureAssessment, s.properMotive = false ∧ s.correctOnFacts = true ∧
      s.externallyOperative = true) ∧
    (∃ s : CensureAssessment, s.properMotive = true ∧ s.correctOnFacts = false ∧
      s.externallyOperative = true) ∧
    (∀ s : CensureAssessment, s.nullifyingDefect = true → s.externallyOperative = false) := by
  refine ⟨⟨⟨false, false, true⟩, rfl, rfl, rfl⟩,
    ⟨⟨true, false, false⟩, rfl, rfl, rfl⟩, ?_⟩
  intro s defect
  simp [CensureAssessment.externallyOperative, defect]

end Aquinas.Supplement
