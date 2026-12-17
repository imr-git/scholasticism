import Scholasticism.Aquinas.SupplementMarriageLaw
import Scholasticism.Aquinas.GraceAdmissionAndObligationsTowardTheStranger

namespace Aquinas.TheHouseholdReleaseAndThePreservationOfAName

/-- I-II.105.4, arg. 1. The objection relies on an Aristotelian description of a slave as another person’s possession. Applying a permanent title to this case conflicts with release at a specified time. -/
theorem the_objection_to_seventh_year_release_depends_on_treating_every_historical_service_claim_as_a_permanent_title
    {P : Type}
    (worker : P)
    (subjectToClaim released perpetuallyClaimed : P → Prop)
    (exodus : subjectToClaim worker ∧ released worker)
    (releaseRule : ∀ p, released p → ¬ perpetuallyClaimed p) :
    ¬ (∀ p, subjectToClaim p → perpetuallyClaimed p) := fun all => releaseRule worker exodus.2 (all worker exodus.1)

/-- I-II.105.4, ad 1. Leviticus 25 distinguishes limited service arising from poverty from perpetual ownership. Aquinas gives the remembered divine release as the ground of the limit. -/
theorem leviticus_grounds_the_limit_on_a_human_claim_in_prior_deliverance_from_egypt_and_belonging_to_god
    {P : Type}
    (israelite : P)
    (delivered belongsToGod servesForTerm perpetualHumanTitle : P → Prop)
    (exodus : delivered israelite)
    (lordship : ∀ p, delivered p → belongsToGod p)
    (poverty : servesForTerm israelite)
    (leviticus : ∀ p, belongsToGod p → ¬ perpetualHumanTitle p) :
    (servesForTerm israelite ∧ belongsToGod israelite ∧ ¬ perpetualHumanTitle israelite) ∧ ¬ (∀ p, servesForTerm p → perpetualHumanTitle p) := by
  have g := lordship israelite exodus
  have n := leviticus israelite g
  exact ⟨⟨poverty,g,n⟩,fun all => n (all israelite poverty)⟩

/-- I-II.105.4, arg. 2. The objector appeals to Deuteronomy 22 and 23. Extending the return rule from lost property to a human being requires a further norm. -/
theorem an_analogy_from_the_return_of_a_straying_animal_reaches_a_fugitive_person_only_if_both_receivers_owe_identical_duties
    {B : Type}
    (animal fugitive : B)
    (disputedTitle mustReturn : B → Prop)
    (objects : disputedTitle animal ∧ disputedTitle fugitive)
    (lost : mustReturn animal)
    (inference : ∀ x y, disputedTitle x → disputedTitle y → mustReturn x → mustReturn y) :
    mustReturn fugitive := inference animal fugitive objects.1 objects.2 lost

/-- I-II.105.4, ad 2. Aquinas narrows the case to grave harm to the person or forced involvement in a fault. These grounds qualify an asserted claim to surrender. -/
theorem a_claim_for_surrender_can_fail_when_the_fugitive_is_sought_for_death_or_for_complicity_in_wrongdoing
    {P : Type}
    (refugee : P)
    (demanded soughtForDeath soughtForWrong mustSurrender : P → Prop)
    (claim : demanded refugee)
    (danger : soughtForDeath refugee ∨ soughtForWrong refugee)
    (protection : ∀ p, soughtForDeath p ∨ soughtForWrong p → ¬ mustSurrender p) :
    (demanded refugee ∧ ¬ mustSurrender refugee) ∧ ¬ (∀ p, demanded p → mustSurrender p) := by
  have n := protection refugee danger
  exact ⟨⟨claim,n⟩,fun all => n (all refugee claim)⟩

/-- I-II.105.4, arg. 3. The objector combines a duty of mercy with a reported death. Identifying the earlier injury as the cause is a further evidentiary step. -/
theorem a_deaths_gravity_alone_does_not_establish_a_particular_persons_causal_responsibility_for_it
    {C : Type}
    (caseData : C)
    (death occurredEarlierInjury causedDeath liable : C → Prop)
    (events : death caseData ∧ occurredEarlierInjury caseData)
    (evidenceRule : ∀ c, death c → occurredEarlierInjury c → causedDeath c)
    (liability : ∀ c, causedDeath c → liable c) :
    occurredEarlierInjury caseData ∧ liable caseData := ⟨events.2,liability caseData (evidenceRule caseData events.1 events.2)⟩

/-- I-II.105.4, ad 3. Aquinas places weight on certainty of injury and cause in the historical law. Absence of a judicial finding is compatible with an injury having in fact been causal. -/
theorem failure_to_establish_the_cause_of_a_death_differs_from_a_finding_that_the_earlier_injury_did_not_cause_it
    {C : Type}
    (doubtful : C)
    (causedDeath establishedCause adjudgedForDeath : C → Prop)
    (possibility : causedDeath doubtful ∧ ¬ establishedCause doubtful)
    (proofRule : ∀ c, adjudgedForDeath c → establishedCause c) :
    (causedDeath doubtful ∧ ¬ adjudgedForDeath doubtful) ∧ ¬ (∀ c, ¬ adjudgedForDeath c → ¬ causedDeath c) := by
  have n := fun (h : adjudgedForDeath doubtful) => possibility.2 (proofRule doubtful h)
  exact ⟨⟨possibility.1,n⟩,fun all => all doubtful n possibility.1⟩

/-- I-II.105.4, arg. 4. The ordinary power to sell a slave is attributed to one kind of rule in the objector’s Aristotelian framework. It does not follow merely from parental authority. -/
theorem the_objection_to_a_fathers_sale_of_a_daughter_distinguishes_parental_authority_from_ownership_as_a_master
    {P : Type}
    (father : P)
    (parental master maySellAbsolutely : P → Prop)
    (distinction : parental father ∧ ¬ master father)
    (title : ∀ p, maySellAbsolutely p → master p) :
    (parental father ∧ ¬ maySellAbsolutely father) ∧ ¬ (∀ p, parental p → maySellAbsolutely p) := by
  have n := fun (h : maySellAbsolutely father) => distinction.2 (title father h)
  exact ⟨⟨distinction.1,n⟩,fun all => n (all father distinction.1)⟩

/-- I-II.105.4, ad 4. The reply expressly returns to the preceding claim about an Israelite. The extension to a daughter concerns the reach of a poverty-induced arrangement in Aquinas’s reading. -/
theorem the_historical_rule_for_a_daughter_bound_by_poverty_is_interpreted_as_limited_service_under_the_prior_restriction_on_perpetual_title
    {P : Type}
    (daughter : P)
    (delivered belongsToGod servesForTerm perpetualHumanTitle : P → Prop)
    (exodus : delivered daughter)
    (lordship : ∀ p, delivered p → belongsToGod p)
    (poverty : servesForTerm daughter)
    (leviticus : ∀ p, belongsToGod p → ¬ perpetualHumanTitle p) :
    servesForTerm daughter ∧ ¬ perpetualHumanTitle daughter := by
  have limit := leviticus_grounds_the_limit_on_a_human_claim_in_prior_deliverance_from_egypt_and_belonging_to_god daughter delivered belongsToGod servesForTerm perpetualHumanTitle exodus lordship poverty leviticus
  exact ⟨limit.1.1,limit.1.2.2⟩

/-- I-II.105.4, arg. 5. Deuteronomy 21 requires an application to the elders. The objection assumes that parental authority by itself includes power over that sanction. -/
theorem a_fathers_power_of_correction_reaches_every_penalty_only_if_every_kind_of_authority_includes_public_jurisdiction
    {P : Type}
    (father : P)
    (familialAuthority publicJurisdiction mayDetermineSanction : P → Prop)
    (household : familialAuthority father)
    (extension : ∀ p, familialAuthority p → publicJurisdiction p)
    (decision : ∀ p, publicJurisdiction p → mayDetermineSanction p) :
    mayDetermineSanction father := decision father (extension father household)

/-- I-II.105.4, ad 5. Aquinas invokes Ethics X for the limitation of paternal authority. On his reading the law reserves a coercive public judgment to the city. -/
theorem the_duty_to_admonish_and_the_public_office_exercising_jurisdiction_can_belong_to_different_persons
    {P : Type}
    (father elder : P)
    (admonishes mayJudgePublicly : P → Prop)
    (fatherRole : admonishes father ∧ ¬ mayJudgePublicly father)
    (elderRole : mayJudgePublicly elder) :
    father ≠ elder ∧ ¬ (∀ p, admonishes p → mayJudgePublicly p) := ⟨fun eq => fatherRole.2 (eq ▸ elderRole),fun all => fatherRole.2 (all father fatherRole.1)⟩

/-- I-II.105.4, arg. 6. Ezra 10 and Deuteronomy 7 are read against the provision in Deuteronomy 21. The objector treats foreign origin alone as sufficient for the prohibition. -/
theorem the_objection_from_the_foreign_marriages_in_ezra_needs_an_unqualified_rule_about_all_people_of_foreign_origin
    {P : Type}
    (woman : P)
    (foreignOrigin permittedUnion : P → Prop)
    (exampleDatum : foreignOrigin woman ∧ permittedUnion woman) :
    ¬ (∀ p, foreignOrigin p → ¬ permittedUnion p) := fun all => all woman exampleDatum.1 exampleDatum.2

/-- I-II.105.4, ad 6. The reply invokes Ruth 1:16 and the marriage with Boaz. Aquinas reads the other provision as requiring relinquishment of the earlier cult. -/
theorem ruths_foreign_origin_and_her_profession_of_naomis_god_distinguish_descent_from_the_religious_condition_in_the_reply
    {P : Type}
    (ruth : P)
    (foreignOrigin joinsWorship retainsFormerCult marriedBoaz : P → Prop)
    (moab : foreignOrigin ruth)
    (confession : joinsWorship ruth)
    (change : ∀ p, joinsWorship p → ¬ retainsFormerCult p)
    (boaz : marriedBoaz ruth) :
    (foreignOrigin ruth ∧ marriedBoaz ruth ∧ ¬ retainsFormerCult ruth) ∧ ¬ (∀ p, foreignOrigin p → retainsFormerCult p) := by
  have n := change ruth confession
  exact ⟨⟨moab,boaz,n⟩,fun all => n (all ruth moab)⟩

/-- I-II.105.4, arg. 7. Leviticus 18 concerns a brother’s wife. Deuteronomy 25 adds a specific condition after the brother’s death. The universal form would prohibit the very case mandated. -/
theorem the_apparent_conflict_between_leviticus_and_deuteronomy_requires_a_rule_without_an_exception_for_childlessness
    {C : Type}
    (caseData : C)
    (brothersWidow childless required lawful : C → Prop)
    (deuteronomy : brothersWidow caseData ∧ childless caseData ∧ required caseData)
    (consistency : ∀ c, required c → lawful c) :
    childless caseData ∧ ¬ (∀ c, brothersWidow c → ¬ lawful c) := ⟨deuteronomy.2.1,fun all => all caseData deuteronomy.1 (consistency caseData deuteronomy.2.2)⟩

/-- I-II.105.4, ad 7. The Summa and Catena extract two reasons for a kinsman: public attribution and his obligation to build up the house. Homily 48 applies the childlessness condition to Herodias, who already had a child. -/
theorem preserving_a_childless_brothers_name_and_the_presence_of_an_existing_child_distinguish_the_two_cases_in_chrysostoms_homily
    {C : Type}
    (levirate herodias : C)
    (hasChild kinReady markedForDeceased preservesName fitsInstitution : C → Prop)
    (first : ¬ hasChild levirate ∧ kinReady levirate)
    (representation : ∀ c, ¬ hasChild c → kinReady c → markedForDeceased c)
    (continuation : ∀ c, markedForDeceased c → preservesName c)
    (prerequisite : ∀ c, fitsInstitution c → ¬ hasChild c)
    (gospel : hasChild herodias) :
    (markedForDeceased levirate ∧ preservesName levirate) ∧ ¬ fitsInstitution herodias ∧ levirate ≠ herodias := by
  have mark := representation levirate first.1 first.2
  exact ⟨⟨mark,continuation levirate mark⟩,fun h => prerequisite herodias h gospel,fun eq => first.1 (eq ▸ gospel)⟩

/-- I-II.105.4, arg. 8. The objection joins a duty of fidelity to the concession of Deuteronomy 24. The transfer from permission to unfaithfulness is its contested general premise. -/
theorem a_bill_of_repudiation_challenges_the_rule_of_fidelity_only_if_dissolubility_itself_precludes_every_firm_marital_commitment
    {C : Type}
    (marriage : C)
    (requiresFidelity permitsDissolution firmFidelityPossible : C → Prop)
    (relationship : requiresFidelity marriage)
    (concession : permitsDissolution marriage)
    (premise : ∀ c, permitsDissolution c → ¬ firmFidelityPossible c) :
    requiresFidelity marriage ∧ ¬ firmFidelityPossible marriage := ⟨relationship,premise marriage concession⟩

/-- I-II.105.4, ad 8. Matthew 19 identifies hardness of heart as the reason for permission. Aquinas refers fuller treatment to marriage. The Supplement’s procedural theorem describes a case after an intervening union. -/
theorem requiring_a_document_and_barring_return_after_a_later_union_can_regulate_a_concession_without_proving_that_the_repudiation_is_simply_just
    {E : Type}
    (afterUnion : E)
    (permitted requiresDocument forbidsReturn simplyJust : E → Prop)
    (tolerance : permitted afterUnion)
    (law : ∀ e, permitted e → requiresDocument e ∧ forbidsReturn e)
    (qualification : ¬ simplyJust afterUnion) :
    (requiresDocument afterUnion ∧ forbidsReturn afterUnion ∧ ¬ simplyJust afterUnion) ∧ ¬ (∀ e, permitted e → simplyJust e) := by
  have effects := Aquinas.Supplement.a_permitted_repudiation_can_have_mandatory_procedural_consequences E afterUnion permitted requiresDocument forbidsReturn tolerance law
  exact ⟨⟨effects.1,effects.2,qualification⟩,fun all => qualification (all afterUnion tolerance)⟩

/-- I-II.105.4, arg. 9. The objection derives a demand for parity from a common possibility of breach in marriage, parenthood and service, observing the special rite in Numbers 5. -/
theorem the_possibility_of_breach_in_three_household_relations_does_not_by_itself_select_a_unique_procedure_for_one_of_them
    {R : Type}
    (marriage parent service : R)
    (admitsBreach hasSpecialRite : R → Prop)
    (common : admitsBreach marriage ∧ admitsBreach parent ∧ admitsBreach service)
    (difference : hasSpecialRite marriage ∧ ¬ hasSpecialRite service) :
    admitsBreach parent ∧ ¬ (∀ x y, admitsBreach x → admitsBreach y → hasSpecialRite x → hasSpecialRite y) := ⟨common.2.1,fun all => difference.2 (all marriage service common.1 common.2.2 difference.1)⟩

/-- I-II.105.4, ad 9. Aquinas argues from differing causes and visibility in the historical cases. This selected inference concerns the need to establish the further evidentiary premise; the gendered generalizations are separately attributed. -/
theorem sharing_the_category_of_unfaithfulness_does_not_make_every_breach_equally_open_to_public_observation
    {C : Type}
    (hiddenCase openCase : C)
    (breach publiclyKnown : C → Prop)
    (cases : (breach hiddenCase ∧ ¬ publiclyKnown hiddenCase) ∧ (breach openCase ∧ publiclyKnown openCase)) :
    hiddenCase ≠ openCase ∧ ¬ (∀ x y, breach x → breach y → publiclyKnown x → publiclyKnown y) := ⟨fun eq => cases.1.2 (eq ▸ cases.2.2),fun all => cases.1.2 (all openCase hiddenCase cases.2.1 cases.1.1 cases.2.2)⟩

/-- I-II.105.4, s. c.. Psalm 18:10, modern Psalm 19, predicates truth and justice of the Lord’s judgments. Which particulars count as instances must still be specified. -/
theorem the_psalms_description_of_divine_judgments_as_true_and_just_extends_to_household_ordinances_under_a_premise_of_attribution
    {P : Type}
    (householdRule : P)
    (divineJudgment trueRule justified : P → Prop)
    (application : divineJudgment householdRule)
    (psalm : ∀ p, divineJudgment p → trueRule p ∧ justified p) :
    trueRule householdRule ∧ justified householdRule := psalm householdRule application

/-- I-II.105.4, co.. The prior catechetical result supplies the duty at Exodus 12. Deuteronomy 5 independently prescribes rest for those serving in the household, measured against the master’s own sabbath. -/
theorem explaining_the_passover_to_a_child_and_respecting_household_rest_establish_distinct_obligations_in_the_same_daily_community
    {A P : Type}
    (occasion : A)
    (householder servant : P)
    (asks needsAccount teachesFaith : A → Prop)
    (rests : P → Prop)
    (sharesRest : P → P → Prop)
    (question : asks occasion)
    (exodus : ∀ a, asks a → needsAccount a)
    (catechesis : ∀ a, needsAccount a → teachesFaith a)
    (sabbath : rests householder)
    (household : sharesRest householder servant)
    (commonRest : ∀ x y, sharesRest x y → rests x → rests y) :
    teachesFaith occasion ∧ (rests householder ∧ rests servant) := by
  have teaching := Aquinas.MoralJudicialReasons.household_instruction_includes_explanation_of_the_passover asks needsAccount teachesFaith occasion question exodus catechesis
  exact ⟨teaching,sabbath,commonRest householder servant household sabbath⟩

end Aquinas.TheHouseholdReleaseAndThePreservationOfAName
