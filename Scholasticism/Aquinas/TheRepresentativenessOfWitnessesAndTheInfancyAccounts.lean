import Scholasticism.Aquinas.TheTwoAdventsAndTheExtentOfTheFirstWitness

namespace Aquinas.TheRepresentativenessOfWitnessesAndTheInfancyAccounts

/-- III.36.3, arg. 1. The objection applies Matthew 10:5 to the Magi. A prohibition of every Gentile witness during an entire period is stronger than the requirement that the first public recipients be Israelite. -/
theorem an_order_of_priority_in_proclamation_excludes_an_early_gentile_witness_only_if_priority_is_treated_as_an_absolute_embargo
    {P : Type}
    (magus : P)
    (gentile earlyWitness : P → Prop)
    (east : gentile magus)
    (exclusion : ∀ p, gentile p → ¬ earlyWitness p) :
    ¬ earlyWitness magus := exclusion _ east

/-- III.36.3, ad 1. Aquinas distinguishes first and later among the witnesses to one event. The shepherds and Magi prefigure the order of later preaching while both actually share in the manifestation. -/
theorem the_earlier_arrival_of_the_shepherds_preserves_priority_while_the_later_arrival_of_the_magi_preserves_inclusion
    {P : Type}
    (shepherd magus : P)
    (arrives : P → Nat)
    (israeli gentile : P → Prop)
    (groups : israeli shepherd ∧ gentile magus)
    (order : arrives shepherd < arrives magus) :
    (∃ p q, israeli p ∧ gentile q ∧ arrives p < arrives q) ∧ shepherd ≠ magus := ⟨⟨shepherd,magus,groups.1,groups.2,order⟩,fun eq => (Nat.ne_of_lt order) (congrArg arrives eq)⟩

/-- III.36.3, arg. 2. The objection takes the condemned practitioners in Leviticus and the Magi in Matthew to share a disqualifying practice. It also requires divine disclosure to be restricted to those already friends of God. -/
theorem the_prohibition_on_consulting_magicians_would_disqualify_the_gospel_magi_only_after_identifying_their_practice_and_restricting_disclosure_to_friends
    {P : Type}
    (magus : P)
    (condemnedPractice friend chosen : P → Prop)
    (identification : condemnedPractice magus)
    (exclusion : ∀ p, condemnedPractice p → ¬ friend p)
    (restriction : ∀ p, chosen p → friend p) :
    ¬ chosen magus := fun witness => exclusion _ identification (restriction _ witness)

/-- III.36.3, ad 2. Aquinas gives Augustine’s reason for pairing shepherds and Magi in a calling that can reach sinners. He distinguishes an alternative historical interpretation of Magi as learned stargazers. The argument reconstructed here follows the first explanation only. -/
theorem an_invitation_addressed_to_sinners_cannot_be_restricted_to_persons_already_righteous
    {P : Type}
    (magus : P)
    (called righteous : P → Prop)
    (invitation : called magus)
    (condition : ¬ righteous magus) :
    (∃ p, called p ∧ ¬ righteous p) ∧ ¬ (∀ p, called p → righteous p) := ⟨⟨magus,invitation,condition⟩,fun restriction => condition (restriction _ invitation)⟩

/-- III.36.3, arg. 3. The objection moves from the worldwide purpose of liberation and Malachi’s east-to-west language to the distribution of initial manifestations. Regional universality of direct notice is a further premise. -/
theorem a_worldwide_purpose_would_require_witnesses_from_every_region_only_if_each_region_must_have_its_own_immediate_representative
    {R : Type}
    (intendedFor directlyWitnesses : R → Prop)
    (world : ∀ r, intendedFor r)
    (coverage : ∀ r, intendedFor r → directlyWitnesses r) :
    ∀ r, directlyWitnesses r := fun r => coverage _ (world r)

/-- III.36.3, ad 3. Aquinas separates figurative significance from literal geography and permits both a distant and a neighboring point east of Judea. Two places east of a fixed reference, only one distant, refute the inference from direction to remoteness. The model makes no claim about the reported prodigies elsewhere. -/
theorem a_location_east_of_judea_does_not_by_that_description_have_to_be_the_farthest_eastern_location
    {R : Type}
    (near far : R)
    (eastOfJudea distant : R → Prop)
    (neighbor : eastOfJudea near ∧ ¬ distant near)
    (remote : eastOfJudea far ∧ distant far) :
    (∃ r, eastOfJudea r ∧ distant r) ∧ ¬ (∀ r, eastOfJudea r → distant r) := ⟨⟨far,remote⟩,fun all => neighbor.2 (all _ neighbor.1)⟩

/-- III.36.3, arg. 4. The objection moves from lawful priestly ministry of old signs to priority at the Nativity. It assumes that the minister of a sacramental figure receives a primary manifestation of what it signifies. -/
theorem ministering_a_figure_would_require_first_witness_of_its_fulfillment_only_with_a_transfer_from_ritual_office_to_initial_disclosure
    {P : Type}
    (priest : P)
    (ministersFigure firstWitness : P → Prop)
    (office : ministersFigure priest)
    (transfer : ∀ p, ministersFigure p → firstWitness p) :
    firstWitness priest := transfer _ office

/-- III.36.3, ad 4. Aquinas cites a contrast between sincere shepherds and the scribes discussed in the passage; he also takes shepherds as signs of future teachers. A person suitable by sincerity need not hold the particular office invoked by the objection. -/
theorem pastoral_sincerity_can_supply_a_reason_for_selecting_a_witness_apart_from_holding_a_priestly_office
    {P : Type}
    (shepherd : P)
    (sincere priest fitWitness : P → Prop)
    (character : sincere shepherd)
    (field : ¬ priest shepherd)
    (reason : ∀ p, sincere p → fitWitness p) :
    fitWitness shepherd ∧ ¬ (∀ p, fitWitness p → priest p) := ⟨reason _ character,fun all => field (all _ (reason _ character))⟩

/-- III.36.3, arg. 5. The objection takes the child’s age and his mother’s virginity as grounds for choosing like witnesses. Its exclusion of the aged depends on age likeness as a necessary condition. -/
theorem a_rule_choosing_witnesses_by_likeness_of_age_would_prefer_young_witnesses_to_simeon_and_anna
    {P : Type}
    (elder : P)
    (resemblesAge fitWitness : P → Prop)
    (aged : ¬ resemblesAge elder)
    (likeness : ∀ p, fitWitness p → resemblesAge p) :
    ¬ fitWitness elder := fun fit => aged (likeness _ fit)

/-- III.36.3, ad 5. Ambrose gives the righteousness of the elders as a reason for crediting their witness. This supplies a criterion independent of the proposed likeness of age. -/
theorem the_righteousness_of_simeon_and_anna_can_ground_credible_testimony_despite_their_difference_in_age_from_the_child
    {P : Type}
    (elder child : P)
    (just credible : P → Prop)
    (sameAge : P → P → Prop)
    (justice : just elder)
    (credit : ∀ p, just p → credible p)
    (age : ¬ sameAge elder child) :
    credible elder ∧ ¬ (∀ p, credible p → sameAge p child) := ⟨credit _ justice,fun universal => age (universal _ (credit _ justice))⟩

/-- III.36.3, s. c.. The counterauthority invokes John 13:18 on knowing those chosen, together with wisdom as the principle of fitting choice. The conclusion about the witnesses depends on ascribing their selection to that wisdom. -/
theorem the_known_election_of_these_witnesses_is_assessed_under_the_premise_that_divine_wisdom_orders_its_acts_fittingly
    {P : Type}
    (selected wiselyChosen fitting : P → Prop)
    (knowledge : ∀ p, selected p → wiselyChosen p)
    (wisdom : ∀ p, wiselyChosen p → fitting p) :
    ∀ p, selected p → fitting p := fun p chosen => wisdom p (knowledge p chosen)

/-- III.36.3, co.. The shepherds and Magi represent differing peoples, while Anna contributes a further distinction named in the article. The inference is representative; witnesses from each of two peoples and another absent person are consistent. Universal personal attendance is excluded. -/
theorem the_presence_of_witnesses_from_distinct_groups_does_not_entail_that_all_members_of_each_group_witnessed_the_nativity
    {P : Type}
    (shepherd magus anna absent : P)
    (israelite gentile woman saw : P → Prop)
    (first : israelite shepherd ∧ saw shepherd)
    (second : gentile magus ∧ saw magus)
    (third : woman anna ∧ saw anna)
    (away : ¬ saw absent) :
    ((∃ p, israelite p ∧ saw p) ∧ (∃ p, gentile p ∧ saw p)) ∧ (∃ p, woman p ∧ saw p) ∧ ¬ (∀ p, saw p) := ⟨Aquinas.Tertia.representatives_of_distinct_groups_can_foreshadow_a_universal_scope P shepherd magus israelite gentile saw first second,⟨anna,third⟩,fun all => away (all _)⟩

/-- III.36.4, arg. 1. The objection invokes Aristotle on direct causation and contrasts it with the sign of the star or angels. A ranking of causal modes alone does not decide which mode should be used at this stage. -/
theorem the_superiority_of_a_direct_cause_would_require_direct_self_manifestation_first_only_if_its_priority_in_value_always_decided_the_order_of_use
    {M : Type}
    (direct mediated : M)
    (preferable : M → M → Prop)
    (inUse : M → Prop)
    (order : preferable direct mediated)
    (external : inUse mediated)
    (principle : ∀ a b, preferable a b → inUse b → inUse a) :
    inUse direct := principle _ _ order external

/-- III.36.4, ad 1. Aquinas orders modes of manifestation by progress from a less complete disclosure to a later more complete one. The personal disclosure belongs to the later stage, which leaves room for testimony by other creatures at the earlier stage. -/
theorem the_later_perfection_of_self_manifestation_is_compatible_with_an_earlier_phase_of_mediated_manifestation
    {T : Type}
    (early later : T)
    (mediated personal : T → Prop)
    (first : mediated early ∧ ¬ personal early)
    (last : personal later) :
    (mediated early ∧ personal later) ∧ early ≠ later := ⟨⟨first.1,last⟩,fun eq => first.2 (eq ▸ last)⟩

/-- III.36.4, arg. 2. The objection argues from the fullness of wisdom and divine purpose to immediate display. Its application of Sirach assumes that being hidden at a time means being wasted at that time. -/
theorem calling_hidden_wisdom_useless_excludes_a_period_of_silence_only_if_its_use_must_be_public_at_each_instant
    {T : Type}
    (infancy : T)
    (full hidden wasted : T → Prop)
    (gift : full infancy)
    (purpose : ∀ t, full t → ¬ wasted t)
    (criterion : ∀ t, hidden t → wasted t) :
    ¬ hidden infancy := fun quiet => purpose _ gift (criterion _ quiet)

/-- III.36.4, ad 2. Sirach also describes someone who remains silent while knowing a suitable time. If a gift is disclosed at that later time, its earlier concealment does not establish that the gift is never used. -/
theorem the_existence_of_an_appropriate_later_disclosure_refutes_the_inference_from_present_silence_to_a_wasted_gift
    {T : Type}
    (first later : T)
    (publicAt suitable : T → Prop)
    (silence : ¬ publicAt first)
    (disclosure : publicAt later ∧ suitable later) :
    (¬ publicAt first ∧ (∃ t, suitable t ∧ publicAt t)) ∧ ¬ (∀ t, ¬ publicAt t) := ⟨⟨silence,⟨later,disclosure.2,disclosure.1⟩⟩,fun never => never _ disclosure.1⟩

/-- III.36.4, arg. 3. The objector relies on the infancy narrative for miracles publicly performed by the child. The deduction distinguishes the narrative report, its acceptance as historical testimony, and the inference to a self-disclosure. -/
theorem a_report_of_childhood_miracles_becomes_evidence_for_self_manifestation_only_with_a_warrant_for_the_report
    {E : Type}
    (childhood : E)
    (reported works publiclyDisclosed : E → Prop)
    (story : reported childhood)
    (credit : ∀ e, reported e → works e)
    (witness : ∀ e, works e → publiclyDisclosed e) :
    publiclyDisclosed childhood := witness _ (credit _ story)

/-- III.36.4, ad 3. Aquinas sets the apocryphon against John 2:11 as interpreted by Chrysostom. Once Cana is taken to be the first such sign, and childhood earlier, an earlier example is excluded. The proof concerns the supplied interpretation of first. -/
theorem treating_cana_as_the_first_of_jesuss_signs_excludes_an_earlier_childhood_sign_under_the_same_description
    {T : Type}
    (childhood cana : T)
    (earlier : T → T → Prop)
    (sign : T → Prop)
    (order : earlier childhood cana)
    (beginning : sign cana ∧ (∀ t, earlier t cana → ¬ sign t)) :
    sign cana ∧ ¬ sign childhood := ⟨beginning.1,beginning.2 _ order⟩

/-- III.36.4, s. c.. Leo’s description of what the Magi encountered gives an ordinary infant appearance. Aquinas adds the premise concerning ordinary infants and their public self-disclosure; the conclusion depends on that premise about appearance and behavior. -/
theorem leos_description_of_an_infant_with_the_ordinary_outward_appearance_of_infancy_supports_the_absence_of_public_self_announcement
    {P : Type}
    (child : P)
    (infantAppearance publiclyAnnounces : P → Prop)
    (leo : infantAppearance child)
    (expectation : ∀ p, infantAppearance p → ¬ publiclyAnnounces p) :
    ¬ publiclyAnnounces child := expectation _ leo

end Aquinas.TheRepresentativenessOfWitnessesAndTheInfancyAccounts
