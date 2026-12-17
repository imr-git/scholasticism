import Scholasticism.Aquinas.JurisdictionPrivateKnowledgeAndThePublicRecordDisputed

namespace Aquinas.AccuserConscienceDiscretionAndMercyDisputed

/-- II-II.67.3, arg. 1. The objector reasons from divine judgment without a human accuser to a judge’s power to do likewise. Transferring the feature to the human case requires an analogy of powers. -/
theorem deriving_human_justice_from_divine_justice_does_not_by_itself_transfer_every_procedural_power
    {P : Type}
    (mayJudgeWithoutHumanAccuser modelsDivineJustice : P → Prop)
    (humanJudge divineJudge : P)
    (divineCase : mayJudgeWithoutHumanAccuser divineJudge)
    (office : modelsDivineJustice humanJudge)
    (analogy : ∀ p, modelsDivineJustice p → mayJudgeWithoutHumanAccuser divineJudge → mayJudgeWithoutHumanAccuser p) :
    mayJudgeWithoutHumanAccuser humanJudge := analogy humanJudge office divineCase

/-- II-II.67.3, arg. 2. The objector distinguishes several ways a judge can learn about a possible wrong. This establishes a claim of notice, leaving the authority to convict a separate issue. -/
theorem notice_can_reach_a_judge_from_another_source_without_a_personal_accuser
    {C : Type}
    (notified personallyAccused : C → Prop)
    (report : C)
    (known : notified report)
    (source : ¬ personallyAccused report) :
    ¬ (∀ c, notified c → personallyAccused c) := fun h => source (h report known)

/-- II-II.67.3, arg. 3. The objection treats biblical saints as exemplars and reads Daniel as both accuser and judge. The universal procedural conclusion depends on an added transfer from exemplar to ordinary office. -/
theorem the_appeal_to_daniels_example_requires_a_rule_extending_its_procedure_to_ordinary_judges
    {C : Type}
    (exemplar combinedRoles ordinaryPrecedent : C → Prop)
    (danielCase : C)
    (scripture : exemplar danielCase)
    (reading : combinedRoles danielCase)
    (imitation : ∀ c, exemplar c → combinedRoles c → ordinaryPrecedent c) :
    ordinaryPrecedent danielCase := imitation danielCase scripture reading

/-- II-II.67.3, s. c.. The contrary invokes a commentary attributed to Ambrose on 1 Corinthians 5. Its Judas example distinguishes knowledge of a wrong from expulsion after an accusation. -/
theorem the_commentary_attributed_to_ambrose_uses_judass_case_to_support_the_accuser_requirement
    {C : Type}
    (wrongKnown formallyAccused expelled : C → Prop)
    (judasCase : C)
    (wrong : wrongKnown judasCase)
    (missingCharge : ¬ formallyAccused judasCase)
    (proceduralReading : ∀ c, expelled c → formallyAccused c) :
    wrongKnown judasCase ∧ ¬ expelled judasCase := ⟨wrong, fun h => missingCharge (proceduralReading judasCase h)⟩

/-- II-II.67.3, ad 1. Romans 2 supplies thoughts accusing or defending. Genesis 4 gives the cry of Abel’s blood. The reply uses two different scriptural descriptions of the accusatory role. -/
theorem conscience_or_manifest_fact_can_fill_an_accusatory_role_in_aquinass_reading_of_divine_judgment
    {C : Type}
    (accusingConscience manifestFact accusatoryRole : C → Prop)
    (interior abel : C)
    (romans : accusingConscience interior)
    (genesis : manifestFact abel)
    (conscienceRole : ∀ c, accusingConscience c → accusatoryRole c)
    (factRole : ∀ c, manifestFact c → accusatoryRole c) :
    accusatoryRole interior ∧ accusatoryRole abel := ⟨conscienceRole interior romans, factRole abel genesis⟩

/-- II-II.67.3, ad 2. Aquinas distinguishes denunciation for amendment from a penal proceeding. The reply also treats public notoriety as a possible substitute for a personal accuser, and subjects the judge’s own knowledge to public procedure. -/
theorem a_corrective_denunciation_and_a_criminal_conviction_have_different_procedural_ends
    {C E : Type}
    (aim : C → E)
    (denunciation criminalHearing : C)
    (amendment penalty : E)
    (firstAim : aim denunciation = amendment)
    (secondAim : aim criminalHearing = penalty)
    (distinction : amendment ≠ penalty) :
    denunciation ≠ criminalHearing := fun h => distinction (firstAim.symm.trans ((congrArg aim h).trans secondAim))

/-- II-II.67.3, ad 3. In replying to the Daniel example Aquinas distinguishes an extraordinary execution of divine judgment from an ordinary human hearing. The ordinary conclusion uses the earlier result on the accuser and judge. -/
theorem daniels_exceptional_commission_leaves_the_distinction_of_ordinary_judicial_roles_intact
    {P : Type}
    (accuses decides : P → Prop)
    (claimant adjudicator : P)
    (charge : accuses claimant)
    (hearing : decides adjudicator)
    (betweenParties : ¬ accuses adjudicator) :
    claimant ≠ adjudicator ∧ decides adjudicator := Aquinas.JusticeAndJudicialOffice.the_offices_of_accusation_and_judgment_have_distinct_functions accuses decides claimant adjudicator charge hearing betweenParties

/-- II-II.67.4, arg. 1. The objector cites James 2 and reasons that one cannot be charged with omitting an impossible duty. Identifying every required act of mercy with relaxation of a particular sentence needs a further premise. -/
theorem the_appeal_to_james_establishes_that_required_mercy_must_be_possible_in_some_lawful_form
    {P : Type}
    (owesMercy canShowMercy : P → Prop)
    (judge : P)
    (james : owesMercy judge)
    (dutyPresupposesPossibility : ∀ p, owesMercy p → canShowMercy p) :
    canShowMercy judge := dutyPresupposesPossibility judge james

/-- II-II.67.4, arg. 2. The objection cites Ezekiel 18 on divine mercy to a penitent person and assumes the human judge may imitate that remission in office. -/
theorem the_argument_from_ezekiel_extends_divine_remission_to_a_human_judge_only_by_an_analogy
    {C : Type}
    (divinelyRemitted humanMayRemit : C → Prop)
    (penitent : C)
    (ezekiel : divinelyRemitted penitent)
    (imitation : ∀ c, divinelyRemitted c → humanMayRemit c) :
    humanMayRemit penitent := imitation penitent ezekiel

/-- II-II.67.4, arg. 3. The objection invokes a rule permitting what benefits someone and harms nobody. The universal absence-of-harm premise carries independent weight. -/
theorem a_benefit_to_the_accused_satisfies_the_objections_rule_only_if_no_other_party_is_harmed
    {P A : Type}
    (benefits harms : A → P → Prop)
    (allowed : A → Prop)
    (accused : P)
    (remission : A)
    (benefit : benefits remission accused)
    (noInjury : ∀ p, ¬ harms remission p)
    (principle : ∀ a p, benefits a p → (∀ q, ¬ harms a q) → allowed a) :
    allowed remission := principle remission accused benefit noInjury

/-- II-II.67.4, s. c.. The contrary cites Deuteronomy 13 and 19 as judicial texts prescribing a determination in their historical legal setting. The lemma concerns the limit upon an officer’s discretion within that setting. -/
theorem deuteronomys_judicial_texts_are_cited_as_cases_where_the_historical_law_withheld_discretion
    {C : Type}
    (fixedByHistoricalLaw openToOfficer : C → Prop)
    (adjudication : C)
    (deuteronomy : fixedByHistoricalLaw adjudication)
    (historicalOffice : ∀ c, fixedByHistoricalLaw c → ¬ openToOfficer c) :
    ¬ openToOfficer adjudication := historicalOffice adjudication deuteronomy

/-- II-II.67.4, ad 1. Aquinas places the judge’s mercy within a field of discretion. Aristotle’s equitable mitigation and a legally fixed case can both appear within the same system. -/
theorem mercy_within_assigned_discretion_does_not_give_the_judge_power_to_remit_a_legally_fixed_obligation
    {C : Type}
    (discretionary mayMitigate : C → Prop)
    (openCase fixedCase : C)
    (openMatter : discretionary openCase)
    (reservation : ¬ discretionary fixedCase)
    (lawfulScope : ∀ c, mayMitigate c ↔ discretionary c) :
    mayMitigate openCase ∧ ¬ mayMitigate fixedCase := ⟨(lawfulScope openCase).mpr openMatter, fun h => reservation ((lawfulScope fixedCase).mp h)⟩

/-- II-II.67.4, ad 2. The reply gives God supreme jurisdiction and describes divine goodness as the root of laws. Its scope restricts permissible divine remission to what accords with goodness. -/
theorem divine_remission_is_related_to_supreme_authority_and_to_goodness_in_aquinass_account
    {C : Type}
    (divinelyRemitted accordsWithGoodness legallyArbitrary : C → Prop)
    (matter : C)
    (mercy : divinelyRemitted matter)
    (goodness : ∀ c, divinelyRemitted c → accordsWithGoodness c)
    (rootOfLaw : ∀ c, accordsWithGoodness c → ¬ legallyArbitrary c) :
    ¬ legallyArbitrary matter := rootOfLaw matter (goodness matter mercy)

/-- II-II.67.4, ad 3. Aquinas points to public order and to the injured person’s honor. Either counterexample suffices to defeat the assertion of universal harmlessness while leaving open the possibility of lawful remission. -/
theorem the_reply_exhibits_two_other_interests_that_the_no_harm_premise_must_consider
    {P A : Type}
    (harms : A → P → Prop)
    (community injured : P)
    (irregularRemission : A)
    (interests : harms irregularRemission community ∨ harms irregularRemission injured) :
    ¬ (∀ p, ¬ harms irregularRemission p) := fun h => interests.elim (h community) (h injured)

end Aquinas.AccuserConscienceDiscretionAndMercyDisputed
