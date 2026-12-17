import Scholasticism.Aquinas.AccuserConscienceDiscretionAndMercyDisputed
import Scholasticism.Aquinas.JusticeAndAccusation

namespace Aquinas.PublicDutiesAndTheRecordOfAnAccusationDisputed

/-- II-II.68.1, arg. 1. The objection lists historical procedural disabilities and argues that a person cannot profit from wrongdoing. Its conclusion depends on treating loss of eligibility as an advantage. -/
theorem the_objection_from_disqualification_supposes_that_losing_the_ability_to_perform_a_duty_benefits_the_offender
    {P : Type}
    (disqualified benefitsFromFailure : P → Prop)
    (party : P)
    (disability : disqualified party)
    (proposedAdvantage : ∀ p, disqualified p → benefitsFromFailure p) :
    benefitsFromFailure party := proposedAdvantage party disability

/-- II-II.68.1, arg. 2. The objection combines Romans 13 with a supposed prohibition on subjects accusing their superiors. Its argument needs uniformity of the act required under a universal debt of love. -/
theorem a_duty_of_charity_toward_every_person_does_not_select_the_same_procedural_act_in_every_relation
    {P : Type}
    (owedLove mayAccuse : P → Prop)
    (superior : P)
    (charity : ∀ p, owedLove p)
    (inhibited : ¬ mayAccuse superior) :
    ¬ (∀ p, owedLove p → mayAccuse p) := fun h => inhibited (h superior (charity superior))

/-- II-II.68.1, arg. 3. Proverbs 11 supplies a prohibition on a damaging betrayal of confidence. The inference requires describing the proposed disclosure as just such a betrayal. -/
theorem the_proverbs_objection_applies_the_duty_of_fidelity_to_a_confidence_entrusted_by_a_friend
    {A : Type}
    (betraysFriend violatesFidelity permissible : A → Prop)
    (disclosure : A)
    (description : betraysFriend disclosure)
    (proverbs : ∀ a, betraysFriend a → violatesFidelity a)
    (fidelity : ∀ a, permissible a → ¬ violatesFidelity a) :
    ¬ permissible disclosure := fun h => fidelity disclosure h (proverbs disclosure description)

/-- II-II.68.1, s. c.. Leviticus 5 concerns a witness who heard or knows the matter and fails to tell it. The restriction to a knowledgeable witness is part of the scriptural premise. -/
theorem leviticus_specifies_a_witness_with_relevant_knowledge_in_the_contrarys_argument
    {P : Type}
    (knowsMatter withholds incursFault : P → Prop)
    (witness : P)
    (knowledge : knowsMatter witness)
    (omission : withholds witness)
    (leviticus : ∀ p, knowsMatter p → withholds p → incursFault p) :
    incursFault witness := leviticus witness knowledge omission

/-- II-II.68.1, ad 1. Aquinas argues that virtuous acts perfect the person. Losing an eligibility through wrongdoing can therefore deprive the person of a good even where no act may now be undertaken. -/
theorem loss_of_capacity_to_perform_a_virtuous_act_can_itself_be_a_deprivation
    {P : Type}
    (losesCapacity deprivedOfPerfection benefitsSimply : P → Prop)
    (agent : P)
    (disability : losesCapacity agent)
    (actsPerfect : ∀ p, losesCapacity p → deprivedOfPerfection p)
    (loss : ∀ p, deprivedOfPerfection p → ¬ benefitsSimply p) :
    ¬ benefitsSimply agent := loss agent (actsPerfect agent disability)

/-- II-II.68.1, ad 2. Aquinas confines the prohibition to disqualification or a malicious wish to defame. He allows a suitable subordinate moved by charity to make an accusation. -/
theorem standing_as_a_subordinate_does_not_alone_disqualify_a_suitable_person_acting_from_charity
    {P : Type}
    (subordinate suitable charitable mayAccuse : P → Prop)
    (subject : P)
    (rank : subordinate subject)
    (fitness : suitable subject)
    (motive : charitable subject)
    (eligibility : ∀ p, suitable p → charitable p → mayAccuse p) :
    ¬ (∀ p, subordinate p → ¬ mayAccuse p) := fun h => h subject rank (eligibility subject fitness motive)

/-- II-II.68.1, ad 3. The reply gives the common good priority over a private interest and observes that a matter provable by sufficient witnesses has limited secrecy. The selected consequence concerns the second point. -/
theorem the_relevant_end_distinguishes_harming_a_friend_from_disclosing_a_matter_for_the_common_good
    {C : Type}
    (publiclyProvable absolutelySecret : C → Prop)
    (matter : C)
    (witnesses : publiclyProvable matter)
    (publicity : ∀ c, absolutelySecret c → ¬ publiclyProvable c) :
    ¬ absolutelySecret matter := fun h => publicity matter h witnesses

/-- II-II.68.2, arg. 1. If a record were needed exclusively for the presently absent past, the objection could infer that a present accusation requires no writing. -/
theorem the_objection_from_present_speech_assumes_writing_serves_only_past_events
    {C : Type}
    (pastAtOpening mustWrite : C → Prop)
    (presentCharge : C)
    (timeOfCharge : ¬ pastAtOpening presentCharge)
    (proposedOnlyUse : ∀ c, mustWrite c → pastAtOpening c) :
    ¬ mustWrite presentCharge := fun h => timeOfCharge (proposedOnlyUse presentCharge h)

/-- II-II.68.2, arg. 2. The objector combines a historical requirement of appearance with Augustine’s observation that writing communicates to the absent. Exclusivity of that function is the additional premise. -/
theorem the_absence_objection_depends_on_treating_communication_across_distance_as_writings_only_purpose
    {C : Type}
    (absentParty needsWriting : C → Prop)
    (hearing : C)
    (presence : ¬ absentParty hearing)
    (supposedOnlyEnd : ∀ c, needsWriting c → absentParty c) :
    ¬ needsWriting hearing := fun h => presence (supposedOnlyEnd hearing h)

/-- II-II.68.2, arg. 3. The objection compares two ways of bringing a wrong to notice and presupposes the same requirement of writing in both. -/
theorem the_analogy_with_denunciation_only_transfers_a_recording_rule_if_the_relevant_procedures_match
    {C : Type}
    (mustRecord : C → Prop)
    (denunciation accusation : C)
    (oralReport : ¬ mustRecord denunciation)
    (analogy : mustRecord accusation → mustRecord denunciation) :
    ¬ mustRecord accusation := fun h => oralReport (analogy h)

/-- II-II.68.2, s. c.. The cited canonical text makes a written charge a condition of receiving the accuser in the procedure Aquinas is discussing. -/
theorem the_canon_cited_in_the_contrary_excludes_an_unrecorded_criminal_accusation_in_its_historical_setting
    {C : Type}
    (received recorded : C → Prop)
    (charge : C)
    (canonicalRule : ∀ c, received c → recorded c)
    (noRecord : ¬ recorded charge) :
    ¬ received charge := fun h => noRecord (canonicalRule charge h)

/-- II-II.68.2, ad 1. An otherwise similar recollection may lose a negation. -/
theorem a_single_change_of_polarity_can_reverse_the_meaning_of_an_otherwise_identical_report
    {S : Type} (subject : S) :
    ∃ (affirmation denial : S × Bool),
      affirmation.1 = subject ∧ denial.1 = subject ∧ affirmation.2 ≠ denial.2 :=
  ⟨(subject, true), (subject, false), rfl, rfl, by change true ≠ false; decide⟩

/-- II-II.68.2, ad 2. The reply distinguishes communication across space from preservation through time. A proceeding can have parties present and involve a delay before judgment. -/
theorem a_present_party_may_need_a_record_for_a_later_judgment_at_a_different_time
    {C : Type}
    (presentAtHearing decidedLater needsRecord : C → Prop)
    (charge : C)
    (appearance : presentAtHearing charge)
    (timeGap : decidedLater charge)
    (preservation : ∀ c, decidedLater c → needsRecord c) :
    ∃ c, presentAtHearing c ∧ needsRecord c := ⟨charge, appearance, preservation charge timeGap⟩

/-- II-II.68.2, ad 3. The reply distinguishes bringing a matter for ecclesial correction from obligating oneself to sustain a formal criminal charge. Only the latter supplies this particular ground for writing. -/
theorem the_corrective_aim_explains_why_an_oral_denunciation_does_not_impose_the_accusers_burden_of_proof
    {C : Type}
    (seeksAmendment assumesBurden penalAccusation : C → Prop)
    (denunciation : C)
    (correction : seeksAmendment denunciation)
    (report : ¬ assumesBurden denunciation)
    (distinction : ∀ c, penalAccusation c → assumesBurden c) :
    seeksAmendment denunciation ∧ ¬ penalAccusation denunciation := ⟨correction, fun h => report (distinction denunciation h)⟩

end Aquinas.PublicDutiesAndTheRecordOfAnAccusationDisputed
