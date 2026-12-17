import Scholasticism.Aquinas.VowsAndPromise
import Scholasticism.Aquinas.JeromeOnBeforeUntilFirstbornAndBrethren

namespace Aquinas.ConditionalPurposeTheMarianVowAndTheGoodOffered

/-- III.28.4, arg. 1. Deuteronomy 7 speaks of the absence of barrenness. The objection construes this as a duty binding each individual and treats a vow of virginity as an unconditional contrary commitment. Both steps are needed to infer that this vow was illicit. -/
theorem the_objection_from_deuteronomys_promise_needs_a_universal_duty_to_leave_descendants
    {P : Type}
    (dutyToPropagate vowsContrary lawfullyVows : P → Prop)
    (mary : P)
    (oldLaw : dutyToPropagate mary)
    (commitment : vowsContrary mary)
    (conflict : ∀ p, dutyToPropagate p → vowsContrary p → ¬ lawfullyVows p) :
    ¬ lawfullyVows mary := conflict _ oldLaw commitment

/-- III.28.4, ad 1. Lombard IV.30 c.2 distinguishes a present desire for virginity from willing to comply if God disposes otherwise. Aquinas dates the conditional and absolute commitments by the divine pleasure becoming known, placing the absolute vow before the Annunciation. The propositions distinguish willingness under the condition, the present intention, and the later commitment. -/
theorem marys_submission_to_divine_disposal_and_later_absolute_vow_are_distinct_commitments
    {P : Type}
    (mary : P)
    (purpose submits desiresUnion instruction complies : P → Prop)
    (laterVow knownPleasing : Prop)
    (intention : purpose mary)
    (submission : submits mary)
    (fidelity : ∀ p, submits p → instruction p → complies p)
    (abstention : ¬ desiresUnion mary)
    (disclosure : knownPleasing)
    (resolve : knownPleasing → laterVow) :
    ((purpose mary ∧ (instruction mary → complies mary)) ∧ laterVow) ∧ ¬ (∀ p, submits p → desiresUnion p) := by
  have prior := Lombard.the_conditional_marian_disposition_to_obey_a_divine_command_can_coexist_with_a_present_purpose_of_virginity mary purpose submits desiresUnion instruction complies intention submission fidelity abstention
  exact ⟨⟨prior.1,resolve disclosure⟩,prior.2⟩

/-- III.28.4, arg. 2. Paul distinguishes counsel from command. The objection invokes Christ as the end of the law and starts the perfected counsels with him. Excluding every earlier beginning additionally requires treating incipient observance as equivalent to the fullness. -/
theorem locating_the_perfection_of_the_counsels_in_christ_excludes_anticipation_only_if_every_beginning_is_already_that_perfection
    {P : Type}
    (observes fully : P → Prop)
    (mary : P)
    (priority : ¬ fully mary)
    (identification : ∀ p, observes p → fully p) :
    ¬ observes mary := fun earlier => priority (identification _ earlier)

/-- III.28.4, ad 2. Aquinas compares an inchoate participation in grace with the fullness found in Christ. If an inchoate gift can support an inchoate observance of counsel, earlier participation is compatible with the special perfection of Christ. -/
theorem the_beginning_of_grace_in_mary_and_its_fullness_in_christ_leave_room_for_an_anticipation_of_counsel
    {P : Type}
    (beginningGrace beginsCounsel fullness : P → Prop)
    (mary christ : P)
    (mother : beginningGrace mary ∧ ¬ fullness mary)
    (son : fullness christ)
    (participation : ∀ p, beginningGrace p → beginsCounsel p) :
    (beginsCounsel mary ∧ fullness christ) ∧ ¬ (∀ p, beginsCounsel p → fullness p) := by
  have began := participation _ mother.1
  exact ⟨⟨began,son⟩,fun all => mother.2 (all _ began)⟩

/-- III.28.4, arg. 3. The gloss on 1 Timothy 5 condemns a contrary intention to marry in someone bound by an absolute vow. Taking Mary’s sinlessness and her betrothal together with that rule can exclude a vow of that form at the time, without settling her later state. -/
theorem the_objection_based_on_betrothal_excludes_an_absolute_vow_in_force_at_that_time
    {T : Type}
    (betrothed absoluteVow condemned : T → Prop)
    (thenTime : T)
    (marriage : betrothed thenTime)
    (innocence : ¬ condemned thenTime)
    (rule : ∀ t, absoluteVow t → betrothed t → condemned t) :
    ¬ absoluteVow thenTime := fun bound => innocence (rule _ bound marriage)

/-- III.28.4, ad 3. Aquinas applies the gloss to absolute vows, then distinguishes the prior reserve from the joint commitment after betrothal. The article’s chronological result shows why exclusion at the earlier stage does not establish absence of a vow at every stage. -/
theorem the_prior_reserve_and_the_spouses_later_common_assent_block_the_extension_of_the_marriage_objection_across_both_times
    {T : Type}
    (earlier later : T)
    (desires absoluteVow jointVow : T → Prop)
    (intention : desires earlier)
    (reserve : ¬ absoluteVow earlier)
    (consent : jointVow later)
    (binding : ∀ t, jointVow t → absoluteVow t) :
    (desires earlier ∧ ¬ absoluteVow earlier) ∧ (absoluteVow later ∧ ¬ (∀ t, ¬ absoluteVow t)) := by
  have stages := Aquinas.Tertia.a_prior_desire_and_a_later_joint_vow_are_compatible T earlier later desires absoluteVow jointVow intention reserve consent binding
  exact ⟨stages.1,stages.2,fun none => none _ stages.2⟩

/-- III.28.4, s. c.. Augustine asks why a betrothed woman would raise the difficulty in Luke 1:34 if she expected ordinary marital relations. His interpretive premise is counterfactual. In conjunction with Luke’s report that she did ask, it yields the prior resolve in his reading. -/
theorem augustine_reads_marys_question_about_the_manner_of_conception_as_evidence_of_a_prior_purpose
    {P : Type}
    (asked priorResolve : P → Prop)
    (mary : P)
    (luke : asked mary)
    (reading : ∀ p, ¬ priorResolve p → ¬ asked p) :
    priorResolve mary := by
  by_contra none
  exact reading _ none luke

/-- III.28.4, co.. Aquinas expressly recalls the Secunda Secundae on the greater praise of an act performed under vow. The dedication includes a future choice beyond the present deed. With the article’s principle of fittingness for Mary, that strict addition yields a reason for the vow; it does not by itself establish the chronology. -/
theorem the_added_dedication_in_a_vow_gives_a_reason_for_consecrating_the_marian_purpose
    {X : Type}
    (mary : X)
    (eminent fitting : X → Prop)
    (excellence : eminent mary)
    (comparison : ∀ x, eminent x → ((∀ d, Aquinas.VowsAndPromise.dedicatedByPerformance d → Aquinas.VowsAndPromise.dedicatedUnderVow d) ∧ (∃ d, Aquinas.VowsAndPromise.dedicatedUnderVow d ∧ ¬ Aquinas.VowsAndPromise.dedicatedByPerformance d)) → fitting x) :
    fitting mary := comparison mary excellence Aquinas.VowsAndPromise.a_performed_vow_dedicates_a_choice_as_well_as_an_act

end Aquinas.ConditionalPurposeTheMarianVowAndTheGoodOffered
