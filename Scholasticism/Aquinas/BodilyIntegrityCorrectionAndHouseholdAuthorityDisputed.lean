import Scholasticism.Aquinas.IntendedEffectsNonretaliationAndDueCareDisputed
import Scholasticism.Aquinas.JusticeAndBodilyGoods

namespace Aquinas.BodilyIntegrityCorrectionAndHouseholdAuthorityDisputed

/-- II-II.65.1, arg. 1. The objector joins John of Damascus on sin as a departure from nature to the natural integrity of the whole body. The theorem isolates the claim against needless injury to a healthy member. -/
theorem the_objection_from_damascene_treats_a_loss_of_bodily_integrity_as_contrary_to_the_individuals_natural_good
    {B : Type}
    (healthy supportsWhole mayInjurePurposelessly : B → Prop)
    (memberPart : B)
    (integrity : healthy memberPart)
    (contribution : ∀ b, healthy b → supportsWhole b)
    (protection : ∀ b, supportsWhole b → ¬ mayInjurePurposelessly b) :
    ¬ mayInjurePurposelessly memberPart := Aquinas.JusticeAndBodilyGoods.the_usual_good_of_a_part_is_measured_in_relation_to_bodily_integrity healthy supportsWhole mayInjurePurposelessly memberPart integrity contribution protection

/-- II-II.65.1, arg. 2. The objection moves from Aristotle on soul and body to a public authority condition for every bodily part. The inferential step is an additional premise about that analogy. -/
theorem the_analogy_between_whole_life_and_a_bodily_part_requires_transfer_of_an_authority_condition
    {A : Type}
    (concernsPart analogousToWhole requiresPublicOffice : A → Prop)
    (deed : A)
    (scope : concernsPart deed)
    (aristotelianAnalogy : ∀ a, concernsPart a → analogousToWhole a)
    (transfer : ∀ a, analogousToWhole a → requiresPublicOffice a) :
    requiresPublicOffice deed := transfer deed (aristotelianAnalogy deed scope)

/-- II-II.65.1, arg. 3. The objection cites the Nicene discipline against self-injury for chastity. The argument rejects treating a profession of spiritual purpose as sufficient justification. -/
theorem the_nicene_objection_rules_out_a_harmful_ascetical_means_even_when_the_professed_end_is_spiritual
    {A : Type}
    (spiritualPurpose forbiddenInCanon allowed : A → Prop)
    (deed : A)
    (asceticClaim : spiritualPurpose deed)
    (nicaea : forbiddenInCanon deed)
    (limit : ∀ a, forbiddenInCanon a → ¬ allowed a) :
    spiritualPurpose deed ∧ ¬ allowed deed := ⟨asceticClaim, limit deed nicaea⟩

/-- II-II.65.1, s. c.. The contrary cites Exodus 21. The established account of Old Law judicial enactments distinguishes the legal ground of a historical text from later adoption under another authority. -/
theorem the_citation_of_an_exodus_judicial_formula_does_not_itself_supply_authority_outside_the_cited_legal_order
    {P : Type}
    (currentlyMosaic newlyEnacted currentlyBinding : P → Prop)
    (precept : P)
    (expiration : ¬ currentlyMosaic precept)
    (adoption : newlyEnacted precept)
    (forceOfLaw : ∀ p, newlyEnacted p → currentlyBinding p) :
    currentlyBinding precept ∧ ¬ currentlyMosaic precept := Aquinas.MoralJudicialLaw.particular_judicial_content_can_be_reenacted_under_new_authority currentlyMosaic newlyEnacted currentlyBinding precept expiration adoption forceOfLaw

/-- II-II.65.1, ad 1. Aquinas compares particular nature with universal nature. His example is the occurrence of corruption within a wider natural order. -/
theorem an_evaluation_relative_to_a_part_does_not_deduce_the_same_evaluation_in_the_wider_order
    {E : Type}
    (againstParticular consistentWithWhole : E → Prop)
    (naturalChange : E)
    (part : againstParticular naturalChange)
    (whole : consistentWithWhole naturalChange) :
    ¬ (∀ e, againstParticular e → ¬ consistentWithWhole e) := fun h => h naturalChange part whole

/-- II-II.65.1, ad 2. Aquinas distinguishes a bodily member ordered to personal health from the person’s own life as the end to which personal bodily goods are ordered. -/
theorem the_preservation_of_the_person_is_a_different_end_from_the_function_of_one_member
    {G : Type}
    (orderedTo : G → G → Prop)
    (memberGood personalLife : G)
    (functionOfMember : orderedTo memberGood personalLife)
    (direction : ¬ orderedTo personalLife memberGood) :
    memberGood ≠ personalLife := fun h => direction (h ▸ functionOfMember)

/-- II-II.65.1, ad 3. Aquinas invokes Chrysostom against a literalizing reading of Matthew 19, arguing that the relevant voluntary moral work can be pursued otherwise. -/
theorem chrysostoms_reading_of_matthew_nineteen_directs_ascetic_attention_to_intentions_and_rules_out_needless_bodily_injury
    {A : Type}
    (saferMeansAvailable bodilyInjuryNecessary : A → Prop)
    (moralTask : A)
    (interpretation : saferMeansAvailable moralTask)
    (necessity : ∀ a, bodilyInjuryNecessary a → ¬ saferMeansAvailable a) :
    ¬ bodilyInjuryNecessary moralTask := fun h => necessity moralTask h interpretation

/-- II-II.65.2, arg. 1. The objector joins the Pauline injunction against provoking children to anger with the injunction against threats. Its argument identifies the conduct by the harm it occasions. -/
theorem ephesians_prohibits_a_form_of_household_conduct_that_unjustly_provokes_anger
    {A : Type}
    (unjustlyProvokesAnger contraryToEphesians : A → Prop)
    (conduct : A)
    (injury : unjustlyProvokesAnger conduct)
    (paulineNorm : ∀ a, unjustlyProvokesAnger a → contraryToEphesians a) :
    contraryToEphesians conduct := paulineNorm conduct injury

/-- II-II.65.2, arg. 2. The objection reads Aristotle’s characterization of parental speech as a limitation to admonition, adding the distinction between admonition and coercion. -/
theorem an_authority_limited_to_admonition_would_not_under_that_title_include_coercive_action
    {A : Type}
    (inOffice admonition coercive : A → Prop)
    (proposedAct : A)
    (scope : ∀ a, inOffice a → admonition a)
    (exclusion : ∀ a, admonition a → ¬ coercive a)
    (description : coercive proposedAct) :
    ¬ inOffice proposedAct := fun h => exclusion proposedAct (scope proposedAct h) description

/-- II-II.65.2, arg. 3. The objector compares universal eligibility for spiritual works of mercy with a proposed coercive authority. A teacher without such office separates the two. -/
theorem the_general_duty_to_give_spiritual_instruction_does_not_make_private_jurisdiction_universal
    {P : Type}
    (mayOfferInstruction holdsCoerciveOffice : P → Prop)
    (volunteer : P)
    (willingInstruction : mayOfferInstruction volunteer)
    (office : ¬ holdsCoerciveOffice volunteer) :
    ¬ (∀ p, mayOfferInstruction p → holdsCoerciveOffice p) := fun h => office (h volunteer willingInstruction)

/-- II-II.65.2, s. c.. Aquinas invokes Proverbs 13 and 23 together with Sirach 33 in a medieval discussion of parental and enslaving household relations. The scope reading distinguishes the fact of citation from an unrestricted personal prerogative. -/
theorem the_contrarys_proverbs_about_discipline_and_its_sirach_citation_presuppose_a_historical_household_setting
    {T : Type}
    (historicalCitation unrestrictedAuthority : T → Prop)
    (householdText : T)
    (citation : historicalCitation householdText)
    (scope : ¬ unrestrictedAuthority householdText) :
    ¬ (∀ t, historicalCitation t → unrestrictedAuthority t) := fun h => scope (h householdText citation)

/-- II-II.65.2, ad 1. Aquinas reads the instruction to relinquish threats as allowing moderation or merciful remission. An announced penalty and a later remitted penalty can concern the same case. -/
theorem the_reply_to_ephesians_allows_mercy_to_reduce_a_threatened_penalty
    {C : Type}
    (announced remitted imposedInFull : C → Prop)
    (caseInPoint : C)
    (warning : announced caseInPoint)
    (mercy : remitted caseInPoint)
    (remission : ∀ c, remitted c → ¬ imposedInFull c) :
    announced caseInPoint ∧ ¬ imposedInFull caseInPoint := ⟨warning, remission caseInPoint mercy⟩

/-- II-II.65.2, ad 2. Aquinas restricts the power he ascribes to historical household rulers by distinguishing them from public office. The model records that distinction within his historical account. -/
theorem the_reply_distinguishes_historical_household_office_from_public_jurisdiction_and_denies_it_unrestricted_scope
    {P : Type}
    (directsHousehold hasFullPublicJurisdiction : P → Prop)
    (householder : P)
    (domestic : directsHousehold householder)
    (publicLimit : ¬ hasFullPublicJurisdiction householder) :
    ¬ (∀ p, directsHousehold p → hasFullPublicJurisdiction p) := fun h => publicLimit (h householder domestic)

/-- II-II.65.2, ad 3. Aquinas distinguishes instruction accepted by the learner from a claim to authority over an unwilling person. -/
theorem voluntary_instruction_is_open_to_those_without_the_specific_office_discussed_in_the_reply
    {P : Type}
    (mayOfferTeaching mayBindLearner holdsCharge : P → Prop)
    (teacher : P)
    (teaching : mayOfferTeaching teacher)
    (noCharge : ¬ holdsCharge teacher)
    (authority : ∀ p, mayBindLearner p → holdsCharge p) :
    mayOfferTeaching teacher ∧ ¬ mayBindLearner teacher := ⟨teaching, fun h => noCharge (authority teacher h)⟩

end Aquinas.BodilyIntegrityCorrectionAndHouseholdAuthorityDisputed
