import Scholasticism.Aquinas.SignsOfDishonorAndTheAimsOfRebukeDisputed

namespace Aquinas.PatienceCharitableCorrectionAndTheCausesOfInsultDisputed

/-- II-II.72.3, arg. 1. The objector invokes a case in which bearing an insult would embolden the speaker. Its argument for speaking depends on that projected harm. -/
theorem the_objections_reason_to_answer_is_the_risk_of_encouraging_further_injury
    {C : Type}
    (silenceEncouragesWrong reasonToAnswer : C → Prop)
    (occasion : C)
    (prospect : silenceEncouragesWrong occasion)
    (care : ∀ c, silenceEncouragesWrong c → reasonToAnswer c) :
    reasonToAnswer occasion := care occasion prospect

/-- II-II.72.3, arg. 2. The objector cites Proverbs 26 on checking a fool and transfers the duty to respond from another’s case to one’s own. -/
theorem the_appeal_to_love_of_self_presupposes_a_transfer_from_defending_anothers_honor_to_ones_own_case
    {P : Type}
    (oughtRespondFor : P → Prop)
    (self neighbor : P)
    (neighborCase : oughtRespondFor neighbor)
    (proposedSymmetry : oughtRespondFor neighbor → oughtRespondFor self) :
    oughtRespondFor self := proposedSymmetry neighborCase

/-- II-II.72.3, arg. 3. The objector reads Chrysostom on silence as an act meant to retaliate. The conclusion requires that description of the intention. -/
theorem the_objection_from_chrysostom_relies_on_describing_the_silence_as_private_vengeance
    {A : Type}
    (vengeful lawful : A → Prop)
    (silence : A)
    (interpretation : vengeful silence)
    (prohibition : ∀ a, lawful a → ¬ vengeful a) :
    ¬ lawful silence := fun h => prohibition silence h interpretation

/-- II-II.72.3, s. c.. The contrary reads the psalmist’s silence as an example of patience under reproach. It is a witness to a possible response. -/
theorem the_psalm_offers_a_case_of_bearing_an_insult_without_speaking_in_return
    {A : Type}
    (boreInsult answered : A → Prop)
    (psalmistsResponse : A)
    (text : boreInsult psalmistsResponse)
    (silence : ¬ answered psalmistsResponse) :
    ∃ a, boreInsult a ∧ ¬ answered a := ⟨psalmistsResponse, text, silence⟩

/-- II-II.72.3, ad 1. The reply reads the two sayings in Proverbs 26 with attention to motive. The earlier distinction between readiness and a particular outward response applies to the patient person. -/
theorem a_restrained_reply_for_the_speakers_good_can_be_consistent_with_a_disposition_of_patience
    {P A : Type}
    (preparedToForgo : P → Prop)
    (forgoesIn : P → A → Prop)
    (person : P)
    (occasion : A)
    (readiness : preparedToForgo person)
    (charitableReply : ¬ forgoesIn person occasion) :
    ¬ (∀ p, preparedToForgo p → ∀ a, forgoesIn p a) := Aquinas.PeaceOfficeAndIntentionDisputed.a_standing_disposition_of_nonretaliation_and_an_outward_case_are_distinct_objects_of_a_precept preparedToForgo forgoesIn person occasion readiness charitableReply

/-- II-II.72.3, ad 2. Aquinas compares the risk of coveting personal honor in two roles. A lower risk in the second case neither guarantees charity nor proves selfishness in the first. -/
theorem the_risk_of_self_regard_differs_when_one_defends_ones_own_honor_and_when_one_acts_for_another
    {A : Type}
    (riskOfSelfRegard : A → Nat)
    (defendingOther defendingSelf : A)
    (comparison : riskOfSelfRegard defendingOther < riskOfSelfRegard defendingSelf) :
    defendingOther ≠ defendingSelf := fun h => Nat.ne_of_lt comparison (congrArg riskOfSelfRegard h)

/-- II-II.72.3, ad 3. Silence leaves the agent’s intention undetermined. -/
theorem the_same_outward_silence_can_be_intended_to_inflame_anger_or_to_let_it_subside :
    ∃ (silent vengeful : Bool → Prop),
      (∀ a, silent a) ∧ (∃ a, silent a ∧ vengeful a) ∧ (∃ a, silent a ∧ ¬ vengeful a) :=
  ⟨fun _ => True, fun a => a = true, fun _ => True.intro,
    ⟨true, True.intro, rfl⟩, ⟨false, True.intro, by decide⟩⟩

/-- II-II.72.4, arg. 1. The objection cites Proverbs 11 on pride, then moves from its distinctness from anger to an exclusion of anger. The inference would require exclusivity of causes. -/
theorem a_connection_with_pride_in_proverbs_does_not_exclude_a_distinct_anger_related_cause
    {V A : Type}
    (cause : V → A → Prop)
    (pride anger : V)
    (insult : A)
    (distinction : pride ≠ anger)
    (proverb : cause pride insult)
    (exclusivity : ∀ x y, cause x insult → cause y insult → x = y) :
    ¬ cause anger insult := fun h => distinction (exclusivity pride anger proverb h)

/-- II-II.72.4, arg. 2. The objection connects folly to the loss of wisdom and anger to the loss of meekness. The proof identifies the extra step required to exclude all shared outcomes. -/
theorem the_distinction_between_wisdom_and_meekness_does_not_imply_that_two_vices_cannot_contribute_to_one_act
    {V A : Type}
    (cause : V → A → Prop)
    (folly anger : V)
    (insult : A)
    (proverbs : cause folly insult)
    (allegedExclusion : ∀ a, cause folly a → ¬ cause anger a) :
    ¬ cause anger insult := allegedExclusion insult proverbs

/-- II-II.72.4, arg. 3. The objection compares a remark out of anger with a remark out of hatred and treats relative mitigation as excluding causal relevance. -/
theorem the_comparative_gravity_objection_assumes_that_a_cause_cannot_be_attached_to_a_less_culpable_instance
    {A : Type}
    (lessCulpable dueToAnger : A → Prop)
    (remark : A)
    (comparison : lessCulpable remark)
    (proposedRule : ∀ a, lessCulpable a → ¬ dueToAnger a) :
    ¬ dueToAnger remark := proposedRule remark comparison

/-- II-II.72.4, s. c.. The contrary cites Gregory’s Moralia. Aquinas explains the attribution by nearness to retaliation as the characteristic end of anger. -/
theorem gregory_attributes_insulting_speech_to_anger_through_its_characteristic_end
    {A : Type}
    (anger retaliationAim hurtfulSpeech : A → Prop)
    (act : A)
    (passion : anger act)
    (endReason : ∀ a, anger a → retaliationAim a)
    (expression : hurtfulSpeech act) :
    retaliationAim act ∧ hurtfulSpeech act := Aquinas.JusticeAndInsult.the_desire_for_retaliation_can_motivate_dishonoring_speech anger retaliationAim hurtfulSpeech act passion endReason expression

/-- II-II.72.4, ad 1. The reply distinguishes pride’s aim of personal exaltation from the proneness to contempt or anger that it can foster. The proof follows the indirect disposition. -/
theorem pride_can_dispose_someone_through_contempt_even_when_retaliation_is_the_nearer_end
    {P : Type}
    (proud proneToContempt disposedToInsult : P → Prop)
    (person : P)
    (initial : proud person)
    (raisedSelfEstimate : ∀ p, proud p → proneToContempt p)
    (tendency : ∀ p, proneToContempt p → disposedToInsult p) :
    disposedToInsult person := tendency person (raisedSelfEstimate person initial)

/-- II-II.72.4, ad 2. The reply reads Aristotle’s Ethics VII as saying that anger hears reason imperfectly. It locates an affinity with folly in that respect. -/
theorem a_defect_in_attending_to_reason_can_be_shared_by_anger_and_folly
    {S : Type}
    (imperfectAttention : S → Prop)
    (anger folly : S)
    (distinctStates : anger ≠ folly)
    (aristotle : imperfectAttention anger)
    (follyDescription : imperfectAttention folly) :
    ∃ x y, x ≠ y ∧ imperfectAttention x ∧ imperfectAttention y := ⟨anger, folly, distinctStates, aristotle, follyDescription⟩

/-- II-II.72.4, ad 3. Aquinas cites Aristotle’s Rhetoric II on the characteristic aim of anger. The closer fit of open dishonor with anger depends on that psychological description. -/
theorem wanting_an_injury_to_be_manifest_distinguishes_anger_from_a_hatred_indifferent_to_that_manifestation
    {S : Type}
    (wantsManifestOffense : S → Prop)
    (anger hatredCase : S)
    (aristotle : wantsManifestOffense anger)
    (indifferent : ¬ wantsManifestOffense hatredCase) :
    anger ≠ hatredCase := fun h => indifferent (h ▸ aristotle)

end Aquinas.PatienceCharitableCorrectionAndTheCausesOfInsultDisputed
