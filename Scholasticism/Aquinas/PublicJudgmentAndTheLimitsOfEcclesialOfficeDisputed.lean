import Scholasticism.Aquinas.ProvidenceLifeAndTheScopeOfPenalAnalogiesDisputed

namespace Aquinas.PublicJudgmentAndTheLimitsOfEcclesialOfficeDisputed

/-- II-II.64.3, arg. 1. The objector invokes the Mosaic narrative in Exodus 32. The inference from a person acting under an attributed commission to an ordinary private prerogative requires a further premise. -/
theorem the_objection_from_exodus_treats_a_narrated_commission_as_if_it_were_ordinary_private_authority
    {P : Type}
    (underNarratedCommission holdsOrdinaryPrerogative : P → Prop)
    (participant : P)
    (historicalClaim : underNarratedCommission participant)
    (proposedTransfer : ∀ p, underNarratedCommission p → holdsOrdinaryPrerogative p) :
    holdsOrdinaryPrerogative participant := proposedTransfer participant historicalClaim

/-- II-II.64.3, arg. 2. The objection relies on the preceding comparison with beasts. Its inference fails when analogous conduct leaves the human being naturally distinct. -/
theorem the_comparison_to_an_animal_would_transfer_a_moral_rule_only_if_analogy_of_conduct_entails_identity_of_kind
    {B K : Type}
    (kind : B → K)
    (comparedByConduct : B → B → Prop)
    (person animal : B)
    (analogy : comparedByConduct person animal)
    (distinctKinds : kind person ≠ kind animal) :
    comparedByConduct person animal ∧ person ≠ animal := Aquinas.ProvidenceLifeAndTheScopeOfPenalAnalogiesDisputed.an_analogical_reference_to_beasts_does_not_change_a_persons_natural_kind kind comparedByConduct person animal analogy distinctKinds

/-- II-II.64.3, arg. 3. The objector generalizes from private service to the common good. Its conclusion requires treating a good end as sufficient for jurisdiction. -/
theorem an_act_described_as_serving_a_common_good_does_not_acquire_a_private_commission_from_the_description_alone
    {A : Type}
    (servesCommonGood privatelyCommissioned : A → Prop)
    (proposedAct : A)
    (claimedBenefit : servesCommonGood proposedAct)
    (extraPremise : ∀ a, servesCommonGood a → privatelyCommissioned a) :
    privatelyCommissioned proposedAct := extraPremise proposedAct claimedBenefit

/-- II-II.64.3, s. c.. The contrary invokes The City of God. The earlier public-trust restriction supplies the consequence for a person without any such commission. -/
theorem augustines_condemnation_of_usurpation_excludes_an_uncommissioned_private_claim_to_penal_office
    {P : Type}
    (holdsPublicTrust entitledByOffice : P → Prop)
    (privatePerson : P)
    (privateStanding : ¬ holdsPublicTrust privatePerson)
    (commission : ∀ p, entitledByOffice p → holdsPublicTrust p) :
    ¬ entitledByOffice privatePerson := Aquinas.JusticeAndLife.care_for_a_community_does_not_belong_to_every_private_person_as_an_office holdsPublicTrust entitledByOffice privatePerson privateStanding commission

/-- II-II.64.3, ad 1. In Aquinas’s interpretation of Exodus the named minister and the source of commission play distinct roles. The theorem states that difference in attribution without extending the narrative to other cases. -/
theorem attributing_an_act_to_the_authority_named_by_a_narrative_does_not_make_its_minister_the_original_source_of_that_authority
    {P : Type}
    (namedMinister sourceOfCommission : P → Prop)
    (participant : P)
    (ministerial : namedMinister participant)
    (derivedOffice : ¬ sourceOfCommission participant) :
    ¬ (∀ p, namedMinister p → sourceOfCommission p) := fun h => derivedOffice (h participant ministerial)

/-- II-II.64.3, ad 2. Aquinas expressly says the sinner does not differ in nature from just persons. The need for public judgment therefore cannot be replaced by a natural-species analogy. -/
theorem a_moral_accusation_does_not_change_the_natural_kind_shared_by_the_accused_and_another_person
    {P K : Type}
    (humanNature : P → K)
    (accused comparison : P)
    (commonKind : K)
    (first : humanNature accused = commonKind)
    (second : humanNature comparison = commonKind) :
    humanNature accused = humanNature comparison := first.trans second.symm

/-- II-II.64.3, ad 3. The reply differentiates ordinary service of the common good from an injury alleged to be undertaken for it. The public-authority analysis excludes a private claim to bind another. -/
theorem a_statement_of_private_concern_for_the_common_good_does_not_confer_authority_to_bind_others
    {P : Type}
    (statesTruth canBind holdsOffice : P → Prop)
    (privatePerson : P)
    (assertion : statesTruth privatePerson)
    (standing : ¬ holdsOffice privatePerson)
    (authority : ∀ p, canBind p → holdsOffice p) :
    statesTruth privatePerson ∧ ¬ canBind privatePerson := Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed.truth_in_the_content_of_a_statement_does_not_give_its_speaker_the_authority_to_bind_another_person statesTruth canBind holdsOffice privatePerson assertion standing authority

/-- II-II.64.4, arg. 1. The objection draws on Paul’s exhortation to imitation and a series of biblical narratives. Its scope turns on whether every narrated deed belongs to every later minister’s office. -/
theorem the_objection_from_scriptural_exemplars_requires_undifferentiated_imitation_across_offices_and_covenants
    {E : Type}
    (narratedOfExemplar belongsToLaterOffice : E → Prop)
    (episode : E)
    (scripturalExample : narratedOfExemplar episode)
    (transfer : ∀ e, narratedOfExemplar e → belongsToLaterOffice e) :
    belongsToLaterOffice episode := transfer episode scripturalExample

/-- II-II.64.4, arg. 2. The objection argues from superior standing to inclusion of all powers. A distinction of official functions exposes the added inclusion assumption. -/
theorem priority_of_a_spiritual_end_over_a_temporal_end_does_not_itself_include_all_the_functions_of_temporal_office
    {F : Type}
    (temporalFunction spiritualFunction : F → Prop)
    (civilTask : F)
    (temporal : temporalFunction civilTask)
    (distinctOffice : ¬ spiritualFunction civilTask) :
    ¬ (∀ f, temporalFunction f → spiritualFunction f) := fun h => distinctOffice (h civilTask temporal)

/-- II-II.64.4, arg. 3. The objection reasons from a prelate occupying a territorial office to personal performance of all functions associated with that office. -/
theorem holding_a_civil_title_would_make_every_personal_exercise_part_of_clerical_office_only_under_an_unqualified_inheritance_rule
    {P F : Type}
    (holdsCivilTitle : P → Prop)
    (attachedToTitle : F → Prop)
    (personallyExercises : P → F → Prop)
    (prelate : P)
    (civilTask : F)
    (title : holdsCivilTitle prelate)
    (ordinaryFunction : attachedToTitle civilTask)
    (unrestricted : ∀ p f, holdsCivilTitle p → attachedToTitle f → personallyExercises p f) :
    personallyExercises prelate civilTask := unrestricted prelate civilTask title ordinaryFunction

/-- II-II.64.4, s. c.. The contrary cites First Timothy 3 on a bishop not being a striker. The formalization states the office norm as the basis for excluding conduct contrary to it. -/
theorem first_timothys_description_of_the_bishop_excludes_violent_conduct_from_the_office_norm_under_discussion
    {P : Type}
    (bishopCalledToRestraint contraryToRestraint conformsToOffice : P → Prop)
    (prelate : P)
    (office : bishopCalledToRestraint prelate)
    (breach : contraryToRestraint prelate)
    (norm : ∀ p, bishopCalledToRestraint p → conformsToOffice p → ¬ contraryToRestraint p) :
    ¬ conformsToOffice prelate := fun h => norm prelate office h breach

/-- II-II.64.4, ad 1. The reply qualifies imitation by fitness for the particular office. First Peter’s witness to Christ’s nonretaliation supplies the positive content already established in the article. -/
theorem imitation_of_christ_in_altar_ministry_is_specified_by_the_exemplar_represented_in_that_ministry
    {P : Type}
    (ministersAtAltar representsPassion calledToNonretaliation : P → Prop)
    (minister : P)
    (office : ministersAtAltar minister)
    (sacrament : ∀ p, ministersAtAltar p → representsPassion p)
    (imitation : ∀ p, representsPassion p → calledToNonretaliation p) :
    calledToNonretaliation minister := Aquinas.JusticeAndLife.imitation_of_christs_nonretaliation_shapes_the_ministry_of_the_altar ministersAtAltar representsPassion calledToNonretaliation minister office sacrament imitation

/-- II-II.64.4, ad 2. Aquinas understands the ministry as dedicated to spiritual salvation. The ordering of this office supplies a criterion of fit that can exclude a temporal function. -/
theorem the_spiritual_end_of_ministry_can_limit_its_proper_functions_despite_its_rank_in_aquinas_account
    {F : Type}
    (assignedToMinistry suitedToSpiritualEnd : F → Prop)
    (temporalFunction : F)
    (office : ∀ f, assignedToMinistry f → suitedToSpiritualEnd f)
    (mismatch : ¬ suitedToSpiritualEnd temporalFunction) :
    ¬ assignedToMinistry temporalFunction := fun h => mismatch (office temporalFunction h)

/-- II-II.64.4, ad 3. The reply distinguishes the holding of a territorial office by a prelate from the prelate’s personal performance of its various acts. The model limits itself to that distinction of roles. -/
theorem a_prelates_historical_civil_title_does_not_identify_every_associated_public_function_with_personal_ministerial_action
    {P : Type}
    (holdsTitle personallyPerformsAll : P → Prop)
    (prelate : P)
    (title : holdsTitle prelate)
    (ecclesialLimit : ¬ personallyPerformsAll prelate) :
    ¬ (∀ p, holdsTitle p → personallyPerformsAll p) := fun h => ecclesialLimit (h prelate title)

end Aquinas.PublicJudgmentAndTheLimitsOfEcclesialOfficeDisputed
