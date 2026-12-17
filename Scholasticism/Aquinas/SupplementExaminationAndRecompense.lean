import Scholasticism.Aquinas.SupplementMinisterAndWitness

namespace Aquinas.Supplement

/-- ST Suppl. 89.6, arg. 1 He who believes is not judged. -/
theorem johns_exclusion_of_judgment_for_believers_extends_to_the_good_under_the_objections_unrestricted_reading
    (Person : Type)
    (good believes judged : Person → Prop)
    (faith : ∀ p, good p → believes p)
    (john : ∀ p, believes p → ¬ judged p)
    : ∀ p, good p → ¬ judged p := fun p h => john p (faith p h)

/-- ST Suppl. 89.6, arg. 2 Augustine’s argument from certainty. -/
theorem certainty_of_beatitude_excludes_a_hearing_only_if_inquiry_has_no_public_purpose
    (Person : Type)
    (saint : Person)
    (blessed certain examined : Person → Prop)
    (beatitude : blessed saint)
    (assurance : ∀ p, blessed p → certain p)
    (solePurpose : ∀ p, certain p → ¬ examined p)
    : ¬ examined saint := solePurpose _ (assurance _ beatitude)

/-- ST Suppl. 89.6, arg. 3 Gregory’s account of terror. -/
theorem fearlessness_of_the_blessed_excludes_examination_only_if_it_necessarily_frightens_everyone_under_examination
    (Person : Type)
    (saint : Person)
    (blessed fears examined : Person → Prop)
    (peace : blessed saint)
    (excludes : ∀ p, blessed p → ¬ fears p)
    (terror : ∀ p, examined p → fears p)
    : ¬ examined saint := fun h => excludes _ peace (terror _ h)

/-- ST Suppl. 89.6, s. c. 1 The tribunal of Christ. -/
theorem pauls_universal_recompense_includes_the_good_without_settling_the_scope_of_examination
    (Person : Type)
    (saint : Person)
    (good receives judgedForAward : Person → Prop)
    (exampleHere : good saint)
    (tribunal : ∀ p, receives p)
    (reading : ∀ p, receives p → judgedForAward p)
    : ∃ p, good p ∧ judgedForAward p := ⟨saint,exampleHere,reading _ (tribunal _)⟩

/-- ST Suppl. 89.6, s. c. 2 Universal with respect to which relation?. -/
theorem a_universal_judgment_includes_each_person_under_the_respect_in_which_it_is_universal
    (Person : Type)
    (inScope receives : Person → Prop)
    (universal : ∀ p, inScope p)
    (respect : ∀ p, inScope p → receives p)
    : ∀ p, receives p := fun p => respect p (universal p)

/-- ST Suppl. 89.6, co. Recompense and examination of merit. -/
theorem two_people_can_both_receive_a_favorable_award_while_only_the_mixed_case_requires_examination
    (Person : Type)
    (dedicated mixedPerson : Person)
    (good mixture examined receives : Person → Prop)
    (subjects : good dedicated ∧ good mixedPerson)
    (histories : ¬ mixture dedicated ∧ mixture mixedPerson)
    (awards : ∀ p, good p → receives p)
    (hearings : ∀ p, examined p ↔ mixture p)
    : (receives dedicated ∧ ¬ examined dedicated) ∧ (receives mixedPerson ∧ examined mixedPerson) := ⟨⟨awards _ subjects.1,fun h => histories.1 ((hearings _).mp h)⟩,⟨awards _ subjects.2,(hearings _).mpr histories.2⟩⟩

/-- ST Suppl. 89.6, ad 1 Judgment used by antonomasia. -/
theorem a_use_of_judgment_for_condemnation_does_not_exclude_the_believers_favorable_recompense
    (Person : Type)
    (believer : Person)
    (condemned awarded : Person → Prop)
    (johnReading : ¬ condemned believer)
    (favorable : awarded believer)
    : ¬ (∀ p, awarded p → condemned p) := fun h => johnReading (h _ favorable)

/-- ST Suppl. 89.6, ad 2 The public purpose of examination. -/
theorem a_favorable_result_already_certain_to_its_subject_can_gain_publicly_known_grounds
    (Person Kind : Type)
    (viewer subject : Person)
    (ground : Kind)
    (ownCertain : Person → Prop)
    (hears seesJustice : Person → Person → Prop)
    (basis knows : Person → Kind → Prop)
    (assurance : ownCertain subject)
    (publicVerdict : ∀ p q, hears p q)
    (display : ∀ p q, hears p q → seesJustice p q)
    (intelligibility : ∀ p q d, seesJustice p q → basis q d → knows p d)
    (merit : basis subject ground)
    : ownCertain subject ∧ knows viewer ground := ⟨assurance,the_public_manifestation_of_a_sentences_justice_requires_evidence_for_every_relevant_observer_under_the_authors_rule Person Kind hears seesJustice basis knows publicVerdict display intelligibility viewer subject ground merit⟩

/-- ST Suppl. 89.6, ad 3 Before and at judgment. -/
theorem gregorys_fear_can_belong_to_the_mortal_preliminary_stage_and_be_absent_in_the_final_state
    (Kind : Type)
    (before last : Kind)
    (fear : Kind → Prop)
    (mortal : fear before)
    (beatitude : ¬ fear last)
    : before ≠ last ∧ ¬ (∀ t, fear t) := ⟨fun h => beatitude (h ▸ mortal),fun h => beatitude (h last)⟩

/-- ST Suppl. 89.7, arg. 1 Already judged in John 3.18. -/
theorem similar_certainty_of_an_unfavorable_result_would_imply_identical_examination_only_if_certainty_determined_the_procedure
    (Person : Type)
    (unbeliever believer : Person)
    (certain examined : Person → Prop)
    (shared : certain unbeliever ∧ certain believer)
    (first : ¬ examined unbeliever)
    (uniformity : ∀ p q, certain p → certain q → (examined p ↔ examined q))
    : ¬ examined believer := fun h => first ((uniformity _ _ shared.1 shared.2).mpr h)

/-- ST Suppl. 89.7, arg. 2 A proposed benefit from silence. -/
theorem absence_of_a_terrifying_address_would_confer_a_relative_benefit_only_if_all_its_contents_were_exclusively_distressing
    (address solelyHarsh relativeBenefit : Prop)
    (absenceCompared : address)
    (contents : address → solelyHarsh)
    (spared : solelyHarsh → relativeBenefit)
    (excluded : ¬ relativeBenefit)
    : False := excluded (spared (contents absenceCompared))

/-- ST Suppl. 89.7, s. c. 1 Proportioned penalty. -/
theorem a_penalty_determined_according_to_fault_requires_an_awarding_judgment_under_the_contrarys_principle
    (Person : Type)
    (culpable measured judgedForAward : Person → Prop)
    (assignment : ∀ p, culpable p → measured p)
    (determines : ∀ p, measured p → judgedForAward p)
    : ∀ p, culpable p → judgedForAward p := fun p h => determines p (assignment p h)

/-- ST Suppl. 89.7, co. The two adverse cases. -/
theorem the_same_unfavorable_recompense_can_follow_two_different_procedures_under_the_authors_account_of_faith
    (Person : Type)
    (faithful other : Person)
    (adverse foundation examined : Person → Prop)
    (destiny : adverse faithful ∧ adverse other)
    (different : foundation faithful ∧ ¬ foundation other)
    (procedure : ∀ p, adverse p → (examined p ↔ foundation p))
    : (adverse faithful ∧ examined faithful) ∧ (adverse other ∧ ¬ examined other) := ⟨⟨destiny.1,(procedure _ destiny.1).mpr different.1⟩,⟨destiny.2,fun h => different.2 ((procedure _ destiny.2).mp h)⟩⟩

/-- ST Suppl. 89.7, co. The four classes across the two articles. -/
theorem the_supplements_two_distinctions_give_the_four_congregations_reported_by_lombard
    (examined reigns : Bool)
    : ∃! order, Lombard.hearingAndOutcome order = (examined,reigns) := Lombard.each_combination_of_restricted_examination_and_destiny_has_its_own_order examined reigns

/-- ST Suppl. 89.7, ad 1 Manifest justice before the whole assembly. -/
theorem known_condemnation_need_not_remove_a_public_reason_for_reviewing_an_outward_citizens_case
    (Person : Type)
    (citizen : Person)
    (outward admitted groundsVisible : Person → Prop)
    (caseHere : outward citizen ∧ ¬ admitted citizen)
    (review : ∀ p, outward p → ¬ admitted p → groundsVisible p)
    : groundsVisible citizen ∧ ¬ (∀ p, outward p → admitted p) := ⟨review _ caseHere.1 caseHere.2,fun h => caseHere.2 (h _ caseHere.1)⟩

/-- ST Suppl. 89.7, ad 2 Two components of what is heard. -/
theorem a_common_terrible_sentence_can_be_distinguished_from_the_content_of_a_particular_address
    (Person : Type)
    (faithful other : Person)
    (adverse terrible addressed : Person → Prop)
    (common : adverse faithful ∧ adverse other)
    (sentence : ∀ p, adverse p → terrible p)
    (difference : addressed faithful ∧ ¬ addressed other)
    : terrible faithful ∧ terrible other ∧ ¬ (∀ p, terrible p → addressed p) := ⟨sentence _ common.1,sentence _ common.2,fun h => difference.2 (h _ (sentence _ common.2))⟩

/-- ST Suppl. 89.8, arg. 1 We shall judge angels. -/
theorem pauls_reference_to_judging_angels_points_to_the_future_under_an_exhaustive_temporal_division
    (present future : Prop)
    (paul : present ∨ future)
    (exclusion : ¬ present)
    : future := paul.resolve_left exclusion

/-- ST Suppl. 89.8, arg. 2 Two testimonies about the time. -/
theorem a_reserved_time_of_public_confinement_would_be_a_new_examination_only_under_the_objections_identification
    (futureFall earlierFear newExamination : Prop)
    (reports : futureFall ∧ earlierFear)
    (construal : futureFall → earlierFear → newExamination)
    : newExamination := construal reports.1 reports.2

/-- ST Suppl. 89.8, arg. 3 The angels reserved in 2 Peter. -/
theorem being_reserved_for_a_future_judgment_implies_a_new_hearing_only_if_the_term_is_read_in_that_sense
    (Person : Type)
    (fallen : Person)
    (reserved futureAction reviewed : Person → Prop)
    (peter : reserved fallen)
    (futurity : ∀ p, reserved p → futureAction p)
    (construal : ∀ p, futureAction p → reviewed p)
    : reviewed fallen := construal _ (futurity _ peter)

/-- ST Suppl. 89.8, s. c. 1 John 16.11 and double judgment. -/
theorem a_prior_definitive_sentence_excludes_a_second_original_sentence_on_the_same_matter
    (Kind : Type)
    (original later : Kind)
    (matter : Kind → Nat)
    (settled : Kind → Prop)
    (first : settled original)
    (difference : original ≠ later)
    (sameCase : matter original = matter later)
    (noDuplicate : ∀ x y, settled x → settled y → matter x = matter y → x = y)
    : ¬ settled later := fun h => difference (noDuplicate _ _ first h sameCase)

/-- ST Suppl. 89.8, s. c. 2 A comparison with settled human cases. -/
theorem a_lack_of_mixed_judicially_relevant_merit_precludes_examination_under_the_authors_criterion
    (Person : Type)
    (angel : Person)
    (mixed examined : Person → Prop)
    (settled : ¬ mixed angel)
    (requirement : ∀ p, examined p → mixed p)
    : ¬ examined angel := fun h => settled (requirement _ h)

/-- ST Suppl. 89.8, co. Judgment directly and by consequence. -/
theorem fixed_original_recompense_and_a_later_response_to_the_fruits_of_ministry_have_distinct_arguments
    (Kind : Type)
    (first last : Kind)
    (original fruit additional : Kind → Nat)
    (fixed : original first = original last)
    (growth : fruit first < fruit last)
    (tracks : ∀ a b, fruit a < fruit b → additional a < additional b)
    : original first = original last ∧ additional first < additional last ∧ ¬ (∀ a b, original a = original b → additional a = additional b) := by
  have change := tracks first last growth
  exact ⟨fixed,change,fun rule => Nat.ne_of_lt change (rule _ _ fixed)⟩

/-- ST Suppl. 89.8, ad 1 Paul read comparatively. -/
theorem a_human_superior_in_some_respect_can_judge_an_angel_by_comparison_without_holding_judicial_authority_over_it
    (Person : Type)
    (human angel : Person)
    (rank : Person → Nat)
    (compares : Person → Person → Prop)
    (excellence : rank angel < rank human)
    (rule : ∀ p q, rank q < rank p → compares p q)
    : compares human angel ∧ human ≠ angel := ⟨rule _ _ excellence,fun h => (Nat.ne_of_lt excellence) (congrArg rank h.symm)⟩

/-- ST Suppl. 89.8, ad 2 The end of probationary ministry. -/
theorem ending_an_interim_permission_to_go_out_can_realize_a_public_confinement_without_another_verdict
    (Kind : Type)
    (interim last : Kind)
    (probation permission settled : Kind → Prop)
    (temporary : permission interim)
    (endState : ¬ probation last ∧ settled last)
    (purpose : ∀ t, permission t → probation t)
    : permission interim ∧ ¬ permission last ∧ settled last := ⟨temporary,fun h => endState.1 (purpose _ h),endState.2⟩

/-- ST Suppl. 89.8, ad 3 The reference back to the second reply. -/
theorem the_same_end_of_permission_gives_a_future_execution_to_which_peters_reservation_can_refer
    (Kind : Type)
    (interim last : Kind)
    (probation permission settled : Kind → Prop)
    (earlier : permission interim)
    (endState : ¬ probation last ∧ settled last)
    (purpose : ∀ t, permission t → probation t)
    : interim ≠ last ∧ settled last := by
  have h := ending_an_interim_permission_to_go_out_can_realize_a_public_confinement_without_another_verdict Kind interim last probation permission settled earlier endState purpose
  exact ⟨fun eq => h.2.1 (eq ▸ h.1),h.2.2⟩

end Aquinas.Supplement
