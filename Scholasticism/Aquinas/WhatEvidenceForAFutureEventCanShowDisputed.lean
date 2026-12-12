import Scholasticism.Aquinas.TheObjectOfHonorAndTheCausesOfMisattributionDisputed
import Scholasticism.Aquinas.SignsAndForeknowledge

namespace Aquinas.WhatEvidenceForAFutureEventCanShowDisputed

/-- II-II.95.1, arg. 1. The objection reasons from a name derived from the divine to holiness. Its premise requires that the name record a genuine share in divine knowledge. -/
theorem the_name_divination_does_not_by_itself_establish_a_proper_share_in_divine_knowledge
    {A : Type}
    (namedFromDivine properlyParticipates sacred : A → Prop)
    (forecast : A)
    (etymology : namedFromDivine forecast)
    (bridge : ∀ a, namedFromDivine a → properlyParticipates a)
    (participation : ∀ a, properlyParticipates a → sacred a) :
    sacred forecast := participation forecast (bridge forecast etymology)

/-- II-II.95.1, arg. 2. The objection appeals to Augustine on discipline and Aristotle on purported arts of forecasting. Being called an art cannot supply what the argument needs unless its method gives knowledge. -/
theorem augustines_praise_of_understanding_covers_a_proposed_art_only_if_it_yields_genuine_understanding
    {A : Type}
    (calledArt suppliesKnowledge worthyAsKnowledge : A → Prop)
    (practice : A)
    (name : calledArt practice)
    (bridge : ∀ a, calledArt a → suppliesKnowledge a)
    (augustine : ∀ a, suppliesKnowledge a → worthyAsKnowledge a) :
    worthyAsKnowledge practice := augustine practice (bridge practice name)

/-- II-II.95.1, arg. 3. The objection assigns a natural end to the search for future knowledge. A proposed means may pursue that end while lacking an adequate basis. -/
theorem a_natural_desire_for_knowledge_does_not_settle_the_suitability_of_every_way_of_seeking_it
    {A : Type}
    (seeksNaturalEnd adequatelyGrounded : A → Prop)
    (unsupported : A)
    (aim : seeksNaturalEnd unsupported)
    (lack : ¬ adequatelyGrounded unsupported) :
    ¬ (∀ a, seeksNaturalEnd a → adequatelyGrounded a) := fun h => lack (h unsupported aim)

/-- II-II.95.1, s. c. The cited quinquennium expressed in completed whole years. -/
def hasCompletedQuinquennium (elapsedYears : Nat) : Prop := 5 ≤ elapsedYears

theorem the_historical_disciplinary_period_for_divination_is_five_years_in_the_contrary_authority :
    ¬ hasCompletedQuinquennium 4 ∧ hasCompletedQuinquennium 5 := by
  unfold hasCompletedQuinquennium
  decide

/-- II-II.95.1, ad 1. The reply contrasts receiving a revelation with appropriating knowledge without title. The two relations cannot be identified merely because both involve a claim about the divine. -/
theorem reception_of_a_divine_gift_and_a_claim_to_self_acquired_divine_knowledge_are_different_relations
    {A : Type}
    (receivedFromGod presumptuouslyAppropriated : A → Prop)
    (revelation : A)
    (gift : receivedFromGod revelation)
    (dueReception : ¬ presumptuouslyAppropriated revelation) :
    ¬ (∀ a, receivedFromGod a ↔ presumptuouslyAppropriated a) := fun h => dueReception ((h revelation).1 gift)

/-- II-II.95.1, ad 2. Aquinas grants natural arts dealing with necessary or usual effects and rejects an art claiming certainty about undetermined ones. The earlier impossibility theorem gives the boundary in the case of two observationally identical possibilities. -/
theorem a_rule_founded_on_one_observation_cannot_certainly_predict_two_compatible_opposite_outcomes
    {W S : Type}
    (observation : W → S)
    (outcome : W → Bool)
    (first second : W)
    (same : observation first = observation second)
    (different : outcome first ≠ outcome second) :
    ¬ Aquinas.SignsAndForeknowledge.determinedBy observation outcome := Aquinas.SignsAndForeknowledge.one_unchanged_observation_cannot_determine_two_opposite_futures observation outcome first second same different

/-- II-II.95.1, ad 3. Aquinas restricts natural inclination to knowledge in a human manner. His restriction allows natural causal prediction while excluding an unsupported claim about a different object. -/
theorem the_human_desire_to_know_can_be_satisfied_by_a_mode_of_inquiry_proportionate_to_its_object
    {A : Type}
    (seeksKnowledge proportionateMode : A → Prop)
    (causalForecast unsupportedForecast : A)
    (naturalAim : seeksKnowledge causalForecast)
    (supported : proportionateMode causalForecast)
    (sameAim : seeksKnowledge unsupportedForecast)
    (inadequate : ¬ proportionateMode unsupportedForecast) :
    (∃ a, seeksKnowledge a ∧ proportionateMode a) ∧ (∃ a, seeksKnowledge a ∧ ¬ proportionateMode a) := ⟨⟨causalForecast, naturalAim, supported⟩, ⟨unsupportedForecast, sameAim, inadequate⟩⟩

/-- II-II.95.2, arg. 1. The objection invokes Augustine on curiosity and presupposes a single axis of classification. A classification by aim need not rule out a second classification by method. -/
theorem classifying_an_inquiry_by_its_end_does_not_exhaust_the_classification_of_its_manner
    {A : Type}
    (curiosityByEnd superstitionByMode : A → Prop)
    (inquiry : A)
    (endClass : curiosityByEnd inquiry)
    (modeClass : superstitionByMode inquiry) :
    ¬ (∀ a, curiosityByEnd a → ¬ superstitionByMode a) := fun h => h inquiry endClass modeClass

/-- II-II.95.2, arg. 2. The objection reasons that the practice supplies no instance of improper worship. Aquinas contests the exhaustive premise limiting improper worship to a visible offering. -/
theorem an_argument_denying_improper_cult_must_cover_both_giving_a_sign_of_honor_and_improperly_claiming_guidance
    {A : Type}
    (improperWorship makesOffering : A → Prop)
    (appeal : A)
    (supposedExhaustion : ∀ a, improperWorship a → makesOffering a)
    (noOblation : ¬ makesOffering appeal) :
    ¬ improperWorship appeal := fun h => noOblation (supposedExhaustion appeal h)

/-- II-II.95.2, arg. 3. The objection finds no divinatory institution in true religion. It assumes every contrary abuse must be matched by an institution serving the same purpose. -/
theorem the_absence_of_one_corresponding_institution_is_insufficient_without_a_rule_about_all_opposing_practices
    {A : Type}
    (contraryAbuse hasMatchingInstitution : A → Prop)
    (inquiry : A)
    (absence : ¬ hasMatchingInstitution inquiry)
    (correspondence : ∀ a, contraryAbuse a → hasMatchingInstitution a) :
    ¬ contraryAbuse inquiry := fun h => absence (correspondence inquiry h)

/-- II-II.95.2, s. c.. Origen and Augustine supply distinct theological premises. The classification follows for any case placed by the first under the kind of fellowship to which the second assigns the term. -/
theorem the_contrary_joins_origens_attribution_of_agency_to_augustines_rule_about_fellowship
    {A : Type}
    (withinOrigensAccount involvesFellowship superstitious : A → Prop)
    (practice : A)
    (ascription : withinOrigensAccount practice)
    (origen : ∀ a, withinOrigensAccount a → involvesFellowship a)
    (augustine : ∀ a, involvesFellowship a → superstitious a) :
    superstitious practice := augustine practice (origen practice ascription)

/-- II-II.95.2, ad 1. The reply assigns seeking future knowledge to the axis of curiosity and the improper means to the axis of superstition. An act can instantiate both descriptions without either classification exhausting the other. -/
theorem one_and_the_same_inquiry_can_be_described_by_its_intended_end_and_its_chosen_mode
    {A : Type}
    (seeksUndueKnowledge usesIllicitMode curious superstitious : A → Prop)
    (practice : A)
    (aim : seeksUndueKnowledge practice)
    (mode : usesIllicitMode practice)
    (endRule : ∀ a, seeksUndueKnowledge a → curious a)
    (modeRule : ∀ a, usesIllicitMode a → superstitious a) :
    curious practice ∧ superstitious practice := ⟨endRule practice aim, modeRule practice mode⟩

/-- II-II.95.2, ad 2. The reply identifies the theological premise about an alleged agreement. The distinction between implicit and express agreement does not remove the common ground of classification for cases admitted under either description. -/
theorem aquinas_places_the_alleged_agreement_under_improper_worship_whether_tacit_or_express
    {A : Type}
    (tacit express implicitOrExpress groundOfClassification : A → Prop)
    (tacitAgreement : ∀ a, tacit a → implicitOrExpress a)
    (expressAgreement : ∀ a, express a → implicitOrExpress a)
    (ground : ∀ a, implicitOrExpress a → groundOfClassification a) :
    ∀ a, tacit a ∨ express a → groundOfClassification a := fun a h => ground a (h.elim (tacitAgreement a) (expressAgreement a))

/-- II-II.95.2, ad 3. Aquinas assigns consultations concerning temporal matters to the older dispensation and distinguishes the instruction he ascribes to the new law. The comparison rebuts an inference from absence in one period to absence in all. -/
theorem an_institution_cited_for_one_period_need_not_be_present_in_another
    {E : Type}
    (includesAuthorizedTemporalInquiry : E → Prop)
    (oldLaw newLaw : E)
    (older : includesAuthorizedTemporalInquiry oldLaw)
    (newer : ¬ includesAuthorizedTemporalInquiry newLaw) :
    oldLaw ≠ newLaw ∧ ¬ (∀ e, ¬ includesAuthorizedTemporalInquiry e) := ⟨fun eq => newer (eq ▸ older), fun h => h oldLaw older⟩

/-- II-II.95.3, arg. 1. The objection points to a common disordered ground. Moving from sameness of genus to a single species assumes that no finer distinction survives within the genus. -/
theorem a_common_general_fault_need_not_determine_the_only_special_kind_of_an_inquiry
    {A K : Type}
    (broadClass kind : A → K)
    (first second : A)
    (sameGenus : broadClass first = broadClass second)
    (difference : kind first ≠ kind second) :
    ¬ (∀ a b, broadClass a = broadClass b → kind a = kind b) := fun h => difference (h first second sameGenus)

/-- II-II.95.3, arg. 2. The objection argues from the shared end of foreknowledge. The inference to an undifferentiated species fails when immediate objects differ despite a common ultimate aim. -/
theorem identity_of_a_remote_end_does_not_require_identity_of_the_immediate_object
    {A G O : Type}
    (aim : A → G)
    (objectOf : A → O)
    (first second : A)
    (endShared : aim first = aim second)
    (differentEvidence : objectOf first ≠ objectOf second) :
    aim first = aim second ∧ first ≠ second := ⟨endShared, fun h => differentEvidence (congrArg objectOf h)⟩

/-- II-II.95.3, arg. 3. The objector compares speech, writing and gesture used to express what is already known. An example of varied expression preserving the same wrong cannot settle whether different epistemic bases yield different kinds of inquiry. -/
theorem the_comparison_with_detraction_treats_means_of_expression_as_if_they_were_means_of_discovery
    {A C : Type}
    (content : A → C)
    (differentChannel : A → A → Prop)
    (speech writing : A)
    (same : content speech = content writing)
    (channel : differentChannel speech writing) :
    ∃ a b, differentChannel a b ∧ content a = content b := ⟨speech, writing, channel, same⟩

/-- II-II.95.3, s. c.. Aquinas invokes Isidore’s enumeration. Two entries with incompatible distinguishing features witness plurality even when they share one broad description. -/
theorem isidores_enumeration_contains_more_than_one_kind_of_foretelling
    {K : Type}
    (listedByIsidore : K → Prop)
    (first second : K)
    (one : listedByIsidore first)
    (two : listedByIsidore second)
    (distinction : first ≠ second) :
    ∃ a b, listedByIsidore a ∧ listedByIsidore b ∧ a ≠ b := ⟨first, second, one, two, distinction⟩

/-- II-II.95.3, ad 1. Aquinas distinguishes the shared general description from the more particular comparison of explicit request and tacit attribution. Presence in only one case distinguishes the acts without removing their common genus. -/
theorem the_more_specific_feature_of_explicit_invocation_can_be_absent_from_another_case_under_the_same_genus
    {A : Type}
    (generalFault explicitRequest : A → Prop)
    (one two : A)
    (first : generalFault one)
    (second : generalFault two)
    (express : explicitRequest one)
    (tacit : ¬ explicitRequest two) :
    generalFault one ∧ generalFault two ∧ one ≠ two := ⟨first, second, fun h => tacit (h ▸ express)⟩

/-- II-II.95.3, ad 2. Aquinas assigns the general class by the remote end and species by the things considered. The earlier distinction of a deliberately produced lot from an observed omen supplies an instance. -/
theorem the_production_of_the_sign_distinguishes_a_lot_from_an_observation_even_when_both_seek_hidden_knowledge
    {A : Type}
    (explicitlyInvokes producedForConsultation : A → Prop)
    (omen lot : A)
    (observed : ¬ producedForConsultation omen)
    (produced : producedForConsultation lot)
    (tacit : ¬ explicitlyInvokes omen ∧ ¬ explicitlyInvokes lot) :
    omen ≠ lot ∧ ¬ explicitlyInvokes omen ∧ ¬ explicitlyInvokes lot := Aquinas.SignsAndForeknowledge.an_omen_and_a_lot_are_distinguished_by_the_production_of_the_sign explicitlyInvokes producedForConsultation omen lot observed produced tacit

/-- II-II.95.3, ad 3. The reply distinguishes expression from a proposed source of knowledge and invokes demonstrative sciences as an analogy. A variation in an epistemic principle can matter even when a variation of utterance leaves the assertion unchanged. -/
theorem signs_that_express_prior_knowledge_and_signs_used_to_acquire_knowledge_have_different_inferential_roles
    {A S : Type}
    (epistemicBasis : A → S)
    (displaysSameContent : A → A → Prop)
    (first second : A)
    (expressed : displaysSameContent first second)
    (basis : epistemicBasis first ≠ epistemicBasis second) :
    displaysSameContent first second ∧ first ≠ second := ⟨expressed, fun h => basis (congrArg epistemicBasis h)⟩

end Aquinas.WhatEvidenceForAFutureEventCanShowDisputed
