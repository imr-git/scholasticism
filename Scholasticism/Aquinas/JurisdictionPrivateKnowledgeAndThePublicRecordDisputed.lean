import Scholasticism.Aquinas.ComparisonOfLossShameAndPersonalInjuryDisputed
import Scholasticism.Aquinas.JusticeAndJudicialOffice

namespace Aquinas.JurisdictionPrivateKnowledgeAndThePublicRecordDisputed

/-- II-II.67.1, arg. 1. The objector reads Daniel 13, the story of Susanna, as an instance of the young Daniel judging elders beyond his ordinary office. -/
theorem daniels_case_challenges_a_requirement_of_ordinary_superiority_in_every_judgment
    {P : Type}
    (ordinarySuperior renderedJudgment : P → Prop)
    (daniel : P)
    (judgment : renderedJudgment daniel)
    (youth : ¬ ordinarySuperior daniel) :
    ¬ (∀ p, renderedJudgment p → ordinarySuperior p) := fun h => youth (h daniel judgment)

/-- II-II.67.1, arg. 2. Christ is described as king of kings and as submitting to a human proceeding. These two premises exclude an inference to natural inferiority from such submission alone. -/
theorem the_objection_from_christs_submission_distinguishes_appearance_before_a_tribunal_from_natural_inferiority
    {P : Type}
    (appearedBeforeTribunal naturallyInferior : P → Prop)
    (christ : P)
    (appearance : appearedBeforeTribunal christ)
    (kingship : ¬ naturallyInferior christ) :
    ¬ (∀ p, appearedBeforeTribunal p → naturallyInferior p) := fun h => kingship (h christ appearance)

/-- II-II.67.1, arg. 3. The objector considers someone acting in another diocese. Forum by place and forum by ordinary personal subjection can select different officers. -/
theorem territorial_forum_and_usual_personal_jurisdiction_need_not_choose_the_same_official
    {C P : Type}
    (localForum ordinaryForum : C → P)
    (matter : C)
    (localOfficer homeOfficer : P)
    (place : localForum matter = localOfficer)
    (usual : ordinaryForum matter = homeOfficer)
    (distinctOfficers : localOfficer ≠ homeOfficer) :
    localForum matter ≠ ordinaryForum matter := fun h => distinctOfficers (place.symm.trans (h.trans usual))

/-- II-II.67.1, s. c.. Gregory reads the image in Deuteronomy 23 as a limit on judging a matter entrusted elsewhere. Without ordinary jurisdiction or a commission the earlier account rules out a binding judgment. -/
theorem gregorys_reading_of_deuteronomy_protects_a_matter_committed_to_anothers_charge
    {P : Type}
    (ordinary commissioned bindingJudgment : P → Prop)
    (judge : P)
    (otherOffice : ¬ ordinary judge)
    (noCommission : ¬ commissioned judge)
    (jurisdiction : ∀ p, bindingJudgment p → ordinary p ∨ commissioned p) :
    ¬ bindingJudgment judge := Aquinas.JusticeAndJudicialOffice.a_commission_or_an_ordinary_office_must_reach_the_person_judged ordinary commissioned bindingJudgment judge otherOffice noCommission jurisdiction

/-- II-II.67.1, ad 1. Aquinas reads God’s awakening the spirit of the young Daniel as a special commission. It supplies the alternative to ordinary jurisdiction in this particular case. -/
theorem a_divine_commission_explains_daniels_case_without_conferring_an_ordinary_office
    {P : Type}
    (ordinary speciallyCommissioned authorizedForCase : P → Prop)
    (daniel : P)
    (youth : ¬ ordinary daniel)
    (scripturalReading : speciallyCommissioned daniel)
    (scope : ∀ p, speciallyCommissioned p → authorizedForCase p) :
    authorizedForCase daniel ∧ ¬ ordinary daniel := ⟨scope daniel scripturalReading, youth⟩

/-- II-II.67.1, ad 2. Aquinas compares Christ’s freely accepting judgment with voluntary arbitration and with Pope Leo’s submission. The analogy distinguishes the basis of that hearing from general jurisdiction. -/
theorem voluntary_submission_to_arbitration_can_give_a_hearing_a_basis_without_general_jurisdiction
    {P : Type}
    (chosenAsArbiter ordinarySuperior hearingByConsent : P → Prop)
    (arbiter : P)
    (agreement : chosenAsArbiter arbiter)
    (limitedOffice : ¬ ordinarySuperior arbiter)
    (consent : ∀ p, chosenAsArbiter p → hearingByConsent p) :
    hearingByConsent arbiter ∧ ¬ ordinarySuperior arbiter := ⟨consent arbiter agreement, limitedOffice⟩

/-- II-II.67.1, ad 3. Aquinas distinguishes the exempt administration of a monastery from a different matter arising locally. The model indexes the exemption to the matter as well as the person. -/
theorem an_exemption_for_one_subject_matter_does_not_transfer_to_every_case_of_the_same_person
    {P C : Type}
    (exempt : P → C → Prop)
    (person : P)
    (administration ordinaryMatter : C)
    (particularExemption : exempt person administration)
    (commonForum : ¬ exempt person ordinaryMatter) :
    administration ≠ ordinaryMatter ∧ ¬ (∀ c, exempt person c) := ⟨fun h => commonForum (h ▸ particularExemption), fun h => commonForum (h ordinaryMatter)⟩

/-- II-II.67.2, arg. 1. The objector joins Deuteronomy 17’s demand for true judgment to the occurrence of false testimony. The inference challenges the identification of whatever is alleged with the fact. -/
theorem false_testimony_makes_it_possible_for_the_proposed_record_and_the_truth_to_diverge
    {F : Type}
    (alleged trueOfCase : F → Prop)
    (falseWitnessClaim : F)
    (testimony : alleged falseWitnessClaim)
    (falsehood : ¬ trueOfCase falseWitnessClaim) :
    ¬ (∀ f, alleged f → trueOfCase f) := fun h => falsehood (h falseWitnessClaim testimony)

/-- II-II.67.2, arg. 2. The objection reads Deuteronomy 1, Romans 2 and Isaiah 11 together. Its inference to human procedure requires a further transfer of the manner of divine knowledge. -/
theorem the_divine_judgment_analogy_requires_a_bridge_from_unmediated_truth_to_the_human_office
    {P : Type}
    (judgesByKnownTruth holdsDivineMode requiredUnmediated : P → Prop)
    (judge : P)
    (modelOfTruth : judgesByKnownTruth judge)
    (proposedAnalogy : ∀ p, judgesByKnownTruth p → holdsDivineMode p)
    (transfer : ∀ p, holdsDivineMode p → requiredUnmediated p) :
    requiredUnmediated judge := transfer judge (proposedAnalogy judge modelOfTruth)

/-- II-II.67.2, arg. 3. First Timothy 5 distinguishes manifest matters. The objector treats the judge’s personal knowledge as sufficient for public manifestation, which is precisely the assumption the reply examines. -/
theorem the_appeal_to_manifest_facts_requires_a_claim_about_who_can_see_them
    {F : Type}
    (apparentToJudge publicManifest warrantsOrdinaryProofException : F → Prop)
    (fact : F)
    (privateNotice : apparentToJudge fact)
    (assumedBridge : ∀ f, apparentToJudge f → publicManifest f)
    (exceptionRule : ∀ f, publicManifest f → warrantsOrdinaryProofException f) :
    warrantsOrdinaryProofException fact := exceptionRule fact (assumedBridge fact privateNotice)

/-- II-II.67.2, arg. 4. The objection understands conscience as knowledge applied to action and reasons from the obligation to follow it. Which knowledge informs the judge’s official conscience remains disputed. -/
theorem the_conscience_objection_presupposes_that_private_knowledge_supplies_the_relevant_practical_judgment
    {A : Type}
    (againstPrivateKnowledge againstConscience sinful : A → Prop)
    (ruling : A)
    (conflict : againstPrivateKnowledge ruling)
    (application : ∀ a, againstPrivateKnowledge a → againstConscience a)
    (moralRule : ∀ a, againstConscience a → sinful a) :
    sinful ruling := moralRule ruling (application ruling conflict)

/-- II-II.67.2, s. c.. Aquinas quotes Augustine on the good judge’s pronouncing according to laws and rights. A decision contrary to the public rule falls outside the cited account. -/
theorem augustines_account_places_public_rules_above_the_judges_unsupported_personal_arbitrament
    {A : Type}
    (consistentWithLaw goodJudgment : A → Prop)
    (ruling : A)
    (opposition : ¬ consistentWithLaw ruling)
    (augustine : ∀ a, goodJudgment a → consistentWithLaw a) :
    ¬ goodJudgment ruling := fun h => opposition (augustine ruling h)

/-- II-II.67.2, ad 1. The reply reads the request made to the judges in Deuteronomy 17 as specifying the matters on which their reply pronounces. -/
theorem the_question_submitted_in_deuteronomy_limits_what_the_judges_answer_in_that_passage
    {F : Type}
    (submitted partOfAnswer : F → Prop)
    (extraneous : F)
    (textualScope : ∀ f, partOfAnswer f → submitted f)
    (extrinsic : ¬ submitted extraneous) :
    ¬ partOfAnswer extraneous := fun h => extrinsic (textualScope extraneous h)

/-- II-II.67.2, ad 2. The reply attributes immediate divine judgment also to Christ as true God and man. Human officers exercise delegated authority and receive public grounds for their judgments. -/
theorem gods_own_authority_and_a_delegated_human_office_have_different_epistemic_conditions
    {P : Type}
    (ownAuthority delegated : P → Prop)
    (christ officer : P)
    (christology : ownAuthority christ)
    (publicCharge : delegated officer)
    (distinction : ∀ p, delegated p → ¬ ownAuthority p) :
    christ ≠ officer := fun h => distinction officer publicCharge (h ▸ christology)

/-- II-II.67.2, ad 3. The judge and the public each have an epistemic position. -/
theorem only_joint_manifestness_meets_the_replys_two_sided_condition (judge publicView : Bool) :
    (judge && publicView) = true ↔ (judge, publicView) = (true, true) := by
  cases judge <;> cases publicView <;> decide

/-- II-II.67.2, ad 4. Aquinas assigns to private and public decisions the knowledge appropriate to their respective capacities. The earlier epistemic distinction gives a case of private knowledge absent from the record. -/
theorem private_knowledge_does_not_automatically_become_knowledge_available_to_the_judicial_conscience
    {F : Type}
    (personallyKnown establishedOnRecord : F → Prop)
    (fact : F)
    (privateKnowledge : personallyKnown fact)
    (record : ¬ establishedOnRecord fact) :
    ¬ (∀ f, personallyKnown f → establishedOnRecord f) := Aquinas.JusticeAndJudicialOffice.private_knowledge_and_evidence_available_to_a_public_office_can_differ personallyKnown establishedOnRecord fact privateKnowledge record

end Aquinas.JurisdictionPrivateKnowledgeAndThePublicRecordDisputed
