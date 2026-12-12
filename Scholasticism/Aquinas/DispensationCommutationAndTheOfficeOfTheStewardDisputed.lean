import Scholasticism.Aquinas.PublicityConsecrationAndTheExtentOfPersonalAuthorityDisputed

namespace Aquinas.DispensationCommutationAndTheOfficeOfTheStewardDisputed

/-- II-II.88.10, arg. 1. The objection argues from the prohibition of exchange to the stronger release. Its inference requires every case of release to admit at least the weaker substitution under the same conditions. -/
theorem leviticus_prohibits_substituting_for_a_consecrated_offering_under_its_specified_conditions
    {V : Type}
    (substitutable releasable : V → Prop)
    (consecrated : V)
    (leviticus : ¬ substitutable consecrated)
    (weaker : ∀ v, releasable v → substitutable v) :
    ¬ releasable consecrated := fun h => leviticus (weaker consecrated h)

/-- II-II.88.10, arg. 2. The objection invokes the natural and divine duty of fidelity. Its argument against a release needs a determination about this matter to suspend the duty itself. -/
theorem the_natural_law_objection_equates_qualifying_a_particular_application_with_suspending_the_general_precept
    {V : Type}
    (individualRelease suspendsFidelity : V → Prop)
    (caseOfVow : V)
    (immutable : ¬ suspendsFidelity caseOfVow)
    (identification : ∀ v, individualRelease v → suspendsFidelity v) :
    ¬ individualRelease caseOfVow := fun h => immutable (identification caseOfVow h)

/-- II-II.88.10, arg. 3. The objector asserts that no one can dispense with fidelity to God. An obligation to perform some particular work follows only where fidelity actually requires this work. -/
theorem the_objection_from_fidelity_requires_every_release_from_a_particular_work_to_remove_fidelity_to_god
    {A : Type}
    (releaseFromWork dispensesWithFidelity : A → Prop)
    (act : A)
    (fidelity : ¬ dispensesWithFidelity act)
    (assumption : ∀ a, releaseFromWork a → dispensesWithFidelity a) :
    ¬ releaseFromWork act := fun h => fidelity (assumption act h)

/-- II-II.88.10, s. c.. The contrary argues from the stronger common undertaking to the particular one. Its inference uses an explicit transfer of casewise determination. -/
theorem the_analogy_with_public_law_applies_a_casewise_determination_to_a_personal_undertaking
    {R : Type}
    (acceptsCasewiseDetermination : R → Prop)
    (generalLaw individualVow : R)
    (dispensationInLaw : acceptsCasewiseDetermination generalLaw)
    (analogy : acceptsCasewiseDetermination generalLaw → acceptsCasewiseDetermination individualVow) :
    acceptsCasewiseDetermination individualVow := analogy dispensationInLaw

/-- II-II.88.10, ad 1. The reply points to the redeemable case within Leviticus itself. It therefore denies a universal restriction even within that legal context. -/
theorem the_levitical_rule_distinguishes_a_consecrated_offering_from_one_that_may_be_redeemed
    {G : Type}
    (pledged mayRedeem : G → Prop)
    (redeemableGood : G)
    (vowed : pledged redeemableGood)
    (leviticus : mayRedeem redeemableGood) :
    ¬ (∀ g, pledged g → ¬ mayRedeem g) := fun h => h redeemableGood vowed leviticus

/-- II-II.88.10, ad 2. The reply treats the superior’s judgment as a decision about fitting matter in this case. The general duty of fidelity retains its full implication over cases that remain within the vow. -/
theorem removing_a_case_from_the_matter_of_a_vow_preserves_the_general_duty_to_perform_what_it_still_covers
    {A : Type}
    (remainsWithinVow dueInFidelity : A → Prop)
    (unsuitableCase : A)
    (general : ∀ a, remainsWithinVow a → dueInFidelity a)
    (dispensed : ¬ remainsWithinVow unsuitableCase) :
    (∀ a, remainsWithinVow a → dueInFidelity a) ∧ ¬ (∀ a, remainsWithinVow a) := ⟨general, fun h => dispensed (h unsuitableCase)⟩

/-- II-II.88.10, ad 3. Aquinas lists wrongful, useless or greater-good-obstructing outcomes. If an obligation of fidelity requires a fitting object, a case that fails this requirement cannot be imposed on that ground. -/
theorem fidelity_does_not_impose_a_work_that_fails_the_conditions_of_fitting_vowed_matter
    {A : Type}
    (fittingForVow dutyOfFidelity : A → Prop)
    (unsuitable : A)
    (defect : ¬ fittingForVow unsuitable)
    (fidelity : ∀ a, dutyOfFidelity a → fittingForVow a) :
    ¬ dutyOfFidelity unsuitable := fun h => defect (fidelity unsuitable h)

/-- II-II.88.11, arg. 1. The objection proposes a political marriage for peace. Its inference about a person under solemn profession requires that the expected benefit give a warrant in that very class of obligations. -/
theorem the_peace_objection_construes_an_expected_public_benefit_as_a_warrant_for_releasing_a_solemn_obligation
    {V : Type}
    (wouldAdvancePublicPeace warrantForRelease : V → Prop)
    (proposedChange : V)
    (publicAim : wouldAdvancePublicPeace proposedChange)
    (transfer : ∀ v, wouldAdvancePublicPeace v → warrantForRelease v) :
    warrantForRelease proposedChange := transfer proposedChange publicAim

/-- II-II.88.11, arg. 2. The objection compares a vow of higher worship that can be released with an act of chastity. The inferential bridge is the rule passing dispensability down a ranking of virtues. -/
theorem the_comparison_of_religion_and_chastity_determines_dispensability_only_if_the_virtues_rank_is_its_measure
    {V : Type}
    (lessExalted : V → V → Prop)
    (dispensable : V → Prop)
    (apparentChastityVow worshipVow : V)
    (ranking : lessExalted apparentChastityVow worshipVow)
    (release : dispensable worshipVow)
    (transfer : ∀ x y, lessExalted x y → dispensable y → dispensable x) :
    dispensable apparentChastityVow := transfer apparentChastityVow worshipVow ranking release

/-- II-II.88.11, arg. 3. The objector analogizes one practice that threatens the individual’s well-being with a different practice. The proposed analogy requires the same relevant harm. -/
theorem the_objection_from_abstinence_requires_the_same_ground_of_harm_in_the_case_under_comparison
    {A : Type}
    (threatensPersonalWellbeing allowsRelease : A → Prop)
    (abstinence continence : A)
    (first : threatensPersonalWellbeing abstinence)
    (analogy : threatensPersonalWellbeing abstinence → threatensPersonalWellbeing continence)
    (principle : ∀ a, threatensPersonalWellbeing a → allowsRelease a) :
    allowsRelease continence := principle continence (analogy first)

/-- II-II.88.11, arg. 4. The objection treats a professed bishop’s administration of property as a release from poverty. Its inference requires the bishop to possess goods as private property. -/
theorem the_episcopal_example_has_force_only_if_the_professed_bishops_relation_to_property_is_private_ownership
    {P : Type}
    (administersChurchGoods ownsPersonally releasedFromPoverty : P → Prop)
    (bishop : P)
    (office : administersChurchGoods bishop)
    (identification : ∀ p, administersChurchGoods p → ownsPersonally p)
    (contrary : ∀ p, ownsPersonally p → releasedFromPoverty p) :
    releasedFromPoverty bishop := contrary bishop (identification bishop office)

/-- II-II.88.11, s. c. 1. The first contrary cites Sirach 26 on the value of a continent soul. A ranking above the bodily goods under comparison does not by itself settle every case of dispensation. -/
theorem sirachs_comparison_of_value_is_invoked_about_the_continent_soul
    {G : Type}
    (bodilyGood comparableInValue : G → Prop)
    (particularGood : G)
    (body : bodilyGood particularGood)
    (sirachReading : ∀ g, bodilyGood g → ¬ comparableInValue g) :
    ¬ comparableInValue particularGood := sirachReading particularGood body

/-- II-II.88.11, s. c. 2. The second contrary adduces the decretal Cum ad monasterium. Under its premise that the obligation is essential, the state cannot be preserved without that obligation. -/
theorem the_decretal_cited_in_the_second_contrary_makes_chastity_an_essential_condition_of_the_monastic_rule
    {P : Type}
    (retainsReligiousState retainsContinenceDuty : P → Prop)
    (essential : ∀ p, retainsReligiousState p → retainsContinenceDuty p) :
    ¬ (∃ p, retainsReligiousState p ∧ ¬ retainsContinenceDuty p) := Aquinas.VowsAndPromise.a_dispensation_cannot_remove_an_essential_condition_while_preserving_the_state retainsReligiousState retainsContinenceDuty essential

/-- II-II.88.11, ad 1. Aquinas’s historical argument refuses to reassign the consecrated person solely to secure a temporal public good. Its constraint on the means survives a claim about the value of the end. -/
theorem the_reply_limits_the_available_means_to_a_public_end_by_the_prior_consecration
    {A : Type}
    (goodPoliticalAim conflictsWithConsecration permittedMeans : A → Prop)
    (proposal : A)
    (publicPeace : goodPoliticalAim proposal)
    (conflict : conflictsWithConsecration proposal)
    (limit : ∀ a, conflictsWithConsecration a → ¬ permittedMeans a) :
    goodPoliticalAim proposal ∧ ¬ permittedMeans proposal := ⟨publicPeace, limit proposal conflict⟩

/-- II-II.88.11, ad 2. The reply allows a release in a temporary undertaking while retaining the rule for solemn profession. Common material content is therefore insufficient to fix dispensability. -/
theorem temporal_continence_and_continence_annexed_to_profession_enter_the_argument_under_different_descriptions
    {V : Type}
    (hasContinenceAsMatter dispensable : V → Prop)
    (temporary solemn : V)
    (one : hasContinenceAsMatter temporary)
    (two : hasContinenceAsMatter solemn)
    (firstRule : dispensable temporary)
    (secondRule : ¬ dispensable solemn) :
    ∃ x y, hasContinenceAsMatter x ∧ hasContinenceAsMatter y ∧ dispensable x ∧ ¬ dispensable y := ⟨temporary, solemn, one, two, firstRule, secondRule⟩

/-- II-II.88.11, ad 3. Aquinas analyzes two practices by the ends to which he assigns them. His distinction of ends alone does not establish the same dispensatory ground for both practices. -/
theorem the_reply_about_personal_need_distinguishes_preservation_of_an_individual_from_continuation_of_a_species
    {A G : Type}
    (immediateEnd : A → G)
    (nourishment reproduction : A)
    (individualMaintenance speciesContinuity : G)
    (first : immediateEnd nourishment = individualMaintenance)
    (second : immediateEnd reproduction = speciesContinuity)
    (ends : individualMaintenance ≠ speciesContinuity) :
    immediateEnd nourishment ≠ immediateEnd reproduction := fun h => ends (first.symm.trans (h.trans second))

/-- II-II.88.11, ad 4. Aquinas’s bishop administers goods of the church as steward. The goods under his care need not thereby become his own property. -/
theorem administration_of_common_goods_is_compatible_with_the_absence_of_private_ownership
    {P G : Type}
    (administers ownsPrivately : P → G → Prop)
    (bishop : P)
    (churchGoods : G)
    (stewardship : administers bishop churchGoods)
    (title : ¬ ownsPrivately bishop churchGoods) :
    ¬ (∀ p g, administers p g → ownsPrivately p g) := fun h => title (h bishop churchGoods stewardship)

/-- II-II.88.11, ad 5. Aquinas appeals to Augustine’s classification of continence among goods of the soul. His restriction on the comparison does not rank every other spiritual good. -/
theorem the_reply_to_sirach_restricts_the_comparison_to_bodily_goods_in_relation_to_the_continent_soul
    {G : Type}
    (bodily rankedBelowContinence : G → Prop)
    (bodilyGood : G)
    (classification : bodily bodilyGood)
    (scopedRanking : ∀ g, bodily g → rankedBelowContinence g) :
    ∃ g, bodily g ∧ rankedBelowContinence g := ⟨bodilyGood, classification, scopedRanking bodilyGood classification⟩

/-- II-II.88.12, arg. 1. The objector adduces earlier undertakings superseded by religious profession. A case triggered by taking up a new state does not itself provide a general private authority over vows. -/
theorem the_objection_from_profession_infers_a_general_power_of_private_release_from_a_specific_change_of_state
    {V : Type}
    (supersededByProfession privatelyReleasable : V → Prop)
    (earlierUndertaking : V)
    (changeOfState : supersededByProfession earlierUndertaking)
    (transfer : ∀ v, supersededByProfession v → privatelyReleasable v) :
    privatelyReleasable earlierUndertaking := transfer earlierUndertaking changeOfState

/-- II-II.88.12, arg. 2. The objection appeals to the possibility that a superior judges wrongly while another person judges the case rightly. A correct conclusion and the title to decide it are distinct properties. -/
theorem the_objection_from_a_correct_private_judgment_equates_being_right_with_holding_the_relevant_office
    {P : Type}
    (judgesCorrectly representsRecipient : P → Prop)
    (privatePerson : P)
    (correct : judgesCorrectly privatePerson)
    (office : ¬ representsRecipient privatePerson) :
    ¬ (∀ p, judgesCorrectly p → representsRecipient p) := fun h => office (h privatePerson correct)

/-- II-II.88.12, arg. 3. The objector notes that an individual prelate cannot release every vow. This excludes some jurisdictions without excluding every jurisdiction. -/
theorem the_objection_from_unequal_jurisdiction_assumes_that_holding_office_grants_identical_scope_to_all
    {P V : Type}
    (mayDispense : P → V → Prop)
    (lowerPrelate : P)
    (ordinary reservedVow : V)
    (ordinaryScope : mayDispense lowerPrelate ordinary)
    (limit : ¬ mayDispense lowerPrelate reservedVow) :
    (∃ v, mayDispense lowerPrelate v) ∧ ¬ (∀ v, mayDispense lowerPrelate v) := ⟨⟨ordinary, ordinaryScope⟩, fun h => limit (h reservedVow)⟩

/-- II-II.88.12, s. c.. The contrary reasons from public law to a vow’s application. The earlier representation theorem gives the required office when a dispensation is conceded. -/
theorem the_analogy_with_legal_dispensation_uses_authority_over_a_case_as_its_middle_term
    {P : Type}
    (grantsDispensation authorizedToDetermine representsRecipient : P → Prop)
    (office : ∀ p, grantsDispensation p → authorizedToDetermine p)
    (representation : ∀ p, authorizedToDetermine p → representsRecipient p) :
    ∀ p, grantsDispensation p → representsRecipient p := Aquinas.VowsAndPromise.dispensation_requires_authority_to_decide_for_the_recipient grantsDispensation authorizedToDetermine representsRecipient office representation

/-- II-II.88.12, ad 1. The reply relates older individual observances to undertaking a state of life. A particular commitment may be included in a larger dedication without exhausting it. -/
theorem a_particular_period_of_service_and_the_dedication_of_a_whole_life_are_different_scopes_of_commitment
    {A : Type}
    (inParticularService inWholeDedication : A → Prop)
    (otherWork : A)
    (inclusion : ∀ a, inParticularService a → inWholeDedication a)
    (broader : inWholeDedication otherWork)
    (other : ¬ inParticularService otherWork) :
    (∀ a, inParticularService a → inWholeDedication a) ∧ ¬ (∀ a, inWholeDedication a → inParticularService a) := ⟨inclusion, fun h => other (h otherWork broader)⟩

/-- II-II.88.12, ad 2. Aquinas invokes 2 Corinthians 10 on authority given for edification. An office for a specified good cannot license a manifestly contrary decision merely at will. -/
theorem a_prelates_authority_as_steward_cannot_supply_unlimited_permission_independent_of_the_good_of_the_case
    {A : Type}
    (manifestlyContrary servesEdification authorizedByStewardship : A → Prop)
    (decree : A)
    (conflict : manifestlyContrary decree)
    (norm : ∀ a, manifestlyContrary a → ¬ servesEdification a)
    (purpose : ∀ a, authorizedByStewardship a → servesEdification a) :
    ¬ authorizedByStewardship decree := fun h => norm decree conflict (purpose decree h)

/-- II-II.88.12, ad 3. Aquinas distinguishes ordinary delegated jurisdiction from reserved cases within his account of ecclesiastical office. The distinction is a difference of range over vows capable of dispensation. -/
theorem delegated_authority_for_ordinary_vows_can_be_wider_in_one_office_than_in_another
    {P V : Type}
    (withinCompetence : P → V → Prop)
    (ordinaryPrelate superior : P)
    (reservedVow ordinaryVow : V)
    (first : withinCompetence ordinaryPrelate ordinaryVow)
    (reserved : ¬ withinCompetence ordinaryPrelate reservedVow)
    (broader : withinCompetence superior reservedVow) :
    (∃ v, withinCompetence ordinaryPrelate v) ∧ (∃ v, withinCompetence superior v ∧ ¬ withinCompetence ordinaryPrelate v) := ⟨⟨ordinaryVow, first⟩, ⟨reservedVow, broader, reserved⟩⟩

end Aquinas.DispensationCommutationAndTheOfficeOfTheStewardDisputed
