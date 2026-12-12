import Scholasticism.Aquinas.InstrumentalOperationAndThePresenceOfGrace
import Scholasticism.Aquinas.MoralCauseOfGrace
import Scholasticism.Aquinas.TheFiveEffectsOfGraceAndTheNineGiftsOfService

namespace Aquinas.ThePrincipalGiverAndThePreparationOfTheRecipient

/-- I-II.112.1, arg. 1. The objection infers from the name of the incarnate person to causal power of the assumed nature. The transfer to each nature needs a premise. -/
theorem johns_attribution_of_grace_to_jesus_christ_does_not_specify_a_created_nature_as_an_independent_principal
    {N P : Type}
    (humanity : N)
    (christ : P)
    (possesses : P → N → Prop)
    (givesGrace : P → Prop)
    (principallyCauses : N → Prop)
    (john : givesGrace christ)
    (incarnation : possesses christ humanity)
    (transfer : ∀ p n, givesGrace p → possesses p n → principallyCauses n) :
    principallyCauses humanity := transfer christ humanity john incarnation

/-- I-II.112.1, ad 1. Aquinas reads John 1:17 through the Damascene distinction of an instrument and the principal agent. The humanity really acts, with borrowed causal power. -/
theorem the_humanity_as_an_organ_can_be_salutary_through_the_power_of_the_divinity_to_which_it_is_united
    {N A : Type}
    (humanity divinity : N)
    (deed : A)
    (performs empoweredBy : N → A → Prop)
    (derivesPower : N → N → Prop)
    (salutary : A → Prop)
    (humanAction : performs humanity deed)
    (union : derivesPower humanity divinity)
    (strength : empoweredBy divinity deed)
    (instrument : ∀ n d a, performs n a → derivesPower n d → empoweredBy d a → salutary a) :
    performs humanity deed ∧ salutary deed := ⟨humanAction,instrument humanity divinity deed humanAction union strength⟩

/-- I-II.112.1, arg. 2. The objection distinguishes sacramental signs of the New Law which cause grace, then treats that causation as unrestricted agency. -/
theorem a_visible_element_can_have_a_real_causal_role_without_settling_whether_it_is_a_principal_cause
    {G : Type}
    (rite : G)
    (visible causes principallyCauses : G → Prop)
    (sign : visible rite ∧ causes rite)
    (unqualified : ∀ g, visible g → causes g → principallyCauses g) :
    principallyCauses rite := unqualified rite sign.1 sign.2

/-- I-II.112.1, ad 2. Aquinas reads water and Spirit together. The later sacramental analysis supplies an ordinary washing as a counterexample to the sufficiency of the material action. -/
theorem the_washing_in_john_three_can_be_instrumental_without_making_every_visible_washing_a_principal_source_of_grace
    {U : Type}
    (sacramental ordinary : U)
    (washes underSpirit cleanses : U → Prop)
    (baptism : washes sacramental ∧ underSpirit sacramental)
    (instrument : ∀ u, washes u → underSpirit u → cleanses u)
    (other : washes ordinary ∧ ¬ cleanses ordinary) :
    (underSpirit sacramental ∧ cleanses sacramental) ∧ ¬ (∀ u, washes u → cleanses u) := by
  have washing := Aquinas.InstrumentalOperationAndThePresenceOfGrace.the_proper_operation_of_an_instrument_is_required_for_the_further_operation_under_the_principal sacramental ordinary washes underSpirit cleanses baptism instrument other
  exact ⟨⟨baptism.2,washing.1⟩,washing.2⟩

/-- I-II.112.1, arg. 3. The Dionysian threefold ministry names purification, illumination and perfection. The objection equates its operation with imparting justifying grace. -/
theorem equating_all_angelic_illumination_with_justification_would_exclude_the_distinction_between_instruction_and_infusion
    {A P : Type}
    (angel : A)
    (learner : P)
    (illuminates justifies : A → P → Prop)
    (hierarchy : illuminates angel learner)
    (singleSense : ∀ a p, illuminates a p → justifies a p) :
    justifies angel learner := singleSense angel learner hierarchy

/-- I-II.112.1, ad 3. The three Dionysian terms may concern reception of divine knowledge. The claim about the sole principal cause of justification concerns a different effect. -/
theorem angelic_instruction_can_impart_knowledge_to_a_lower_intellect_without_principally_justifying_its_recipient
    {A P : Type}
    (angel god : A)
    (learner : P)
    (instructs receivesTeaching principalJustifier : A → P → Prop)
    (lower : instructs angel learner)
    (doctrine : ∀ a p, instructs a p → receivesTeaching a p)
    (exclusive : ∀ a p, principalJustifier a p → a = god)
    (creature : angel ≠ god) :
    receivesTeaching angel learner ∧ ¬ principalJustifier angel learner := ⟨doctrine angel learner lower,fun h => creature (exclusive angel learner h)⟩

/-- I-II.112.1, s. c.. Psalm 83:12 attributes both gifts to God; the bare attribution does not itself contain a uniqueness quantifier. -/
theorem the_psalm_assigns_both_grace_and_glory_to_the_lord_while_exclusivity_of_principal_causation_requires_a_further_premise
    {A G : Type}
    (lord : A)
    (grace glory : G)
    (gives : A → G → Prop)
    (principal : A → G → Prop)
    (psalm : gives lord grace ∧ gives lord glory)
    (restriction : ∀ a, principal a grace → a = lord) :
    (gives lord grace ∧ gives lord glory) ∧ ¬ (∃ a, principal a grace ∧ a ≠ lord) := ⟨psalm,fun ⟨a,h⟩ => h.2 (restriction a h.1)⟩

/-- I-II.112.1, co.. The metaphysical argument restricts the causal power of a nature acting of itself. Instrumental cooperation with God is separately admitted. -/
theorem a_creaturely_instrument_and_the_principal_source_of_participation_in_divine_life_have_different_powers
    {A : Type}
    (instrument : A)
    (created canCommunicate principal serves : A → Prop)
    (nature : created instrument)
    (limit : ∀ a, created a → ¬ canCommunicate a)
    (proportion : ∀ a, principal a → canCommunicate a)
    (service : serves instrument) :
    (serves instrument ∧ ¬ principal instrument) ∧ ¬ (∀ a, serves a → principal a) := by
  have n := Aquinas.MoralCauseOfGrace.no_created_agent_principally_causes_participation_in_divine_nature created canCommunicate principal instrument nature limit proportion
  exact ⟨⟨service,n⟩,fun all => n (all instrument service)⟩

/-- I-II.112.2, arg. 1. Romans 4:4 distinguishes wages owed from gift. The objection identifies any action in the subject with antecedent meritorious work. -/
theorem preparation_would_make_grace_a_wage_only_if_every_preparatory_operation_earned_what_it_prepares_to_receive
    {P : Type}
    (disciple : P)
    (prepares deservesGift gratuitouslyReceives : P → Prop)
    (work : prepares disciple)
    (meritRule : ∀ p, prepares p → deservesGift p)
    (wages : ∀ p, deservesGift p → ¬ gratuitouslyReceives p) :
    ¬ gratuitouslyReceives disciple := wages disciple (meritRule disciple work)

/-- I-II.112.2, ad 1. Aquinas distinguishes objects and stages of merit. The grace already given cannot be an antecedent wage of the concurrent act. -/
theorem preparation_concurrent_with_grace_may_merit_future_glory_while_earlier_incomplete_preparation_has_no_such_merit
    {S G : Type}
    (earlier infusion : S)
    (grace glory : G)
    (has merits : S → G → Prop)
    (before : ¬ has earlier grace)
    (requirement : ∀ s g, merits s g → has s grace)
    (concurrence : has infusion grace ∧ merits infusion glory)
    (firstGift : ¬ merits infusion grace) :
    (¬ merits earlier grace ∧ ¬ merits earlier glory) ∧ (has infusion grace ∧ merits infusion glory ∧ ¬ merits infusion grace) := ⟨⟨fun h => before (requirement earlier grace h),fun h => before (requirement earlier glory h)⟩,concurrence.1,concurrence.2,firstGift⟩

/-- I-II.112.2, arg. 2. Acts 9 describes Saul’s hostility at the start of the journey. The objector infers a lack of preparation at the instant of divine giving. -/
theorem pauls_earlier_hostility_is_a_counterexample_to_preparation_only_if_it_still_excludes_disposition_at_the_instant_of_reception
    {P : Type}
    (paul : P)
    (hostileBefore preparedAtGift recipient : P → Prop)
    (journey : hostileBefore paul)
    (conversion : recipient paul)
    (persistence : ∀ p, hostileBefore p → ¬ preparedAtGift p) :
    ¬ (∀ p, recipient p → preparedAtGift p) := fun all => persistence paul journey (all paul conversion)

/-- I-II.112.2, ad 2. The sudden change of Acts 9 is interpreted through the hearing, learning and coming of John 6:45. The sinner may be moved and disposed in the instant of reception. -/
theorem a_rapid_change_from_hostility_to_learning_can_supply_preparation_at_reception_without_an_earlier_period_of_conversion
    {P : Type}
    (paul : P)
    (hostileBefore learnsAtGift comes disposed : P → Prop)
    (road : hostileBefore paul ∧ learnsAtGift paul)
    (hearing : ∀ p, learnsAtGift p → comes p)
    (preparation : ∀ p, comes p → disposed p) :
    (hostileBefore paul ∧ disposed paul) ∧ ¬ (∀ p, hostileBefore p → ¬ disposed p) := by
  have d := preparation paul (hearing paul road.2)
  exact ⟨⟨road.1,d⟩,fun all => all paul road.1 d⟩

/-- I-II.112.2, arg. 3. The objection moves from infinite causal power to the absence of every disposition. It assumes any such disposition had to be independently present already. -/
theorem the_analogy_with_creation_excludes_a_disposition_supplied_independently_only_if_preparing_and_presupposing_are_distinguished
    {A : Type}
    (giver : A)
    (needsIndependentMatter needsDisposition : A → Prop)
    (creation : ¬ needsIndependentMatter giver)
    (bridge : ∀ a, needsDisposition a → needsIndependentMatter a) :
    ¬ needsDisposition giver := fun h => creation (bridge giver h)

/-- I-II.112.2, ad 3. A proper disposition need not be supplied by another cause before the divine action. God can cause it in the recipient along with the gift. -/
theorem the_agent_can_produce_the_very_disposition_required_by_the_form_conferred
    {P : Type}
    (disciple : P)
    (receives disposed preparedByGiver suppliedIndependently : P → Prop)
    (gift : receives disciple)
    (form : ∀ p, receives p → disposed p)
    (source : ∀ p, receives p → preparedByGiver p)
    (priority : ∀ p, preparedByGiver p → ¬ suppliedIndependently p) :
    (disposed disciple ∧ preparedByGiver disciple) ∧ ¬ suppliedIndependently disciple := by
  have g := source disciple gift
  exact ⟨⟨form disciple gift,g⟩,priority disciple g⟩

/-- I-II.112.2, s. c.. The summons of Amos 4:12 and 1 Samuel 7:3 is directed to Israel. It calls for a real preparation while leaving its divine origin for the main answer. -/
theorem the_prophetic_commands_to_prepare_ones_heart_address_a_recipient_whose_preparation_can_be_an_act_of_will
    {P : Type}
    (hearer : P)
    (summoned owesPreparation autonomous : P → Prop)
    (prophets : summoned hearer)
    (imperative : ∀ p, summoned p → owesPreparation p)
    (aided : ¬ autonomous hearer) :
    owesPreparation hearer ∧ ¬ (∀ p, owesPreparation p → autonomous p) := by
  have o := imperative hearer prophets
  exact ⟨o,fun all => aided (all hearer o)⟩

/-- I-II.112.2, co.. The gift as a habit and the divine aid by which a person is prepared are considered in different orders. Aquinas attributes the same preparation to the free subject and to the mover. -/
theorem the_disposition_required_by_an_abiding_gift_can_be_a_free_act_originating_in_a_prior_divine_movement
    {P : Type}
    (disciple : P)
    (receivesHabit prepares free turns moved initiatedWithoutMotion : P → Prop)
    (gift : receivesHabit disciple)
    (fitting : ∀ p, receivesHabit p → prepares p)
    (decision : ∀ p, prepares p → free p)
    (conversion : ∀ p, prepares p → turns p)
    (initiative : ∀ p, turns p → moved p)
    (exclusion : ∀ p, moved p → ¬ initiatedWithoutMotion p) :
    (free disciple ∧ moved disciple) ∧ ¬ initiatedWithoutMotion disciple := by
  have fm := Aquinas.MoralCauseOfGrace.preparation_can_be_both_free_and_divinely_moved prepares free turns moved disciple (fitting disciple gift) decision conversion initiative
  exact ⟨fm,exclusion disciple fm.2⟩

/-- I-II.112.3, arg. 1. The gloss on Romans 5 is read as imposing a necessity from justice. Its attribution of injustice to refusal is the decisive premise. -/
theorem reception_of_the_one_who_takes_refuge_follows_if_a_refusal_would_contradict_divine_justice
    {P : Type}
    (seeker : P)
    (flees received refusalUnjust : P → Prop)
    (flight : flees seeker)
    (criterion : ∀ p, flees p → ¬ received p → refusalUnjust p)
    (justice : ¬ refusalUnjust seeker) :
    received seeker := Classical.byContradiction (fun n => justice (criterion seeker flight n))

/-- I-II.112.3, ad 1. One interpretation takes a flight after the giving of grace, under the justice God has established; the other takes a flight before the gift but already proceeding from God. -/
theorem the_gloss_permits_a_meritorious_flight_already_formed_by_grace_and_an_earlier_flight_infallibly_moved_by_god
    {P : Type}
    (seeker : P)
    (priorGrace intended received : P → Prop)
    (readings : priorGrace seeker ∨ intended seeker)
    (establishedOrder : ∀ p, priorGrace p → received p)
    (efficacy : ∀ p, intended p → received p) :
    received seeker := readings.elim (establishedOrder seeker) (efficacy seeker)

/-- I-II.112.3, arg. 2. Anselm describes refusal of offered perseverance. Treating this refusal as a necessary condition of every failure of reception adds the objector’s converse. -/
theorem the_demons_refusal_implies_that_acceptance_suffices_only_if_refusal_exhausts_all_explanations_of_nongiving
    {P : Type}
    (willingPerson : P)
    (refuses receives : P → Prop)
    (acceptance : ¬ refuses willingPerson)
    (completeExplanation : ∀ p, ¬ receives p → refuses p) :
    receives willingPerson := Classical.byContradiction (fun n => acceptance (completeExplanation willingPerson n))

/-- I-II.112.3, ad 2. Hosea 13:9 distinguishes Israel’s perdition and the Lord’s help. The causal attributions have different directions, as in Anselm’s distinction of receiving and refusing. -/
theorem one_can_be_responsible_for_refusing_an_offered_gift_without_being_the_first_cause_of_the_gift_when_it_is_received
    {P : Type}
    (refusing receptive : P)
    (withholdsAssent lacksGift receives givenByGod : P → Prop)
    (refusal : withholdsAssent refusing)
    (obstacle : ∀ p, withholdsAssent p → lacksGift p)
    (reception : receives receptive)
    (generosity : ∀ p, receives p → givenByGod p) :
    (withholdsAssent refusing ∧ lacksGift refusing) ∧ (receives receptive ∧ givenByGod receptive) := ⟨⟨refusal,obstacle refusing refusal⟩,reception,generosity receptive reception⟩

/-- I-II.112.3, arg. 3. The objector combines the diffusive nature of good from Dionysius with an analogy of natural generation; that analogy must preserve the agent’s mode of operation. -/
theorem the_analogy_of_a_form_following_prepared_matter_yields_necessity_only_with_a_rule_transferring_necessity_to_free_bestowal
    {S : Type}
    (matter person : S)
    (disposed receives : S → Prop)
    (natural : disposed matter → receives matter)
    (transfer : (disposed matter → receives matter) → (disposed person → receives person))
    (prepared : disposed person) :
    receives person := transfer natural prepared

/-- I-II.112.3, ad 3. Even an appropriate material disposition reaches the further determination through the agent’s power. This blocks a demand grounded in bare preparation. -/
theorem a_material_disposition_does_not_independently_produce_form_even_in_the_natural_analogy
    {S : Type}
    (subject : S)
    (disposed receives byActivePower : S → Prop)
    (ready : disposed subject)
    (form : receives subject)
    (cause : ∀ s, receives s → byActivePower s) :
    (disposed subject ∧ byActivePower subject) ∧ ¬ (receives subject ∧ ¬ byActivePower subject) := ⟨⟨ready,cause subject form⟩,fun h => h.2 (cause subject h.1)⟩

/-- I-II.112.3, s. c.. Jeremiah 18 describes a potter making another vessel. The analogy illustrates the agent’s control over the form under discussion. -/
theorem jeremiahs_potter_analogy_distinguishes_prepared_clay_from_an_entitlement_to_this_particular_form
    {S F : Type}
    (clay : S)
    (intended alternate : F)
    (disposedFor receives : S → F → Prop)
    (material : disposedFor clay intended)
    (chosen : receives clay alternate)
    (different : intended ≠ alternate)
    (determinate : ∀ s f h, receives s f → receives s h → f = h) :
    disposedFor clay intended ∧ ¬ receives clay intended := ⟨material,fun h => different (determinate clay intended alternate h chosen)⟩

/-- I-II.112.3, co.. Divine intention, natural proportion of the preparer and coercion concern different relations. John 6:45 is read under the first. -/
theorem the_infallibility_of_the_intended_gift_is_compatible_with_a_free_act_and_does_not_turn_bare_human_preparation_into_a_claim
    {P : Type}
    (disciple : P)
    (intended receives free coerced entitledByOwnPowers : P → Prop)
    (purpose : intended disciple)
    (efficacy : ∀ p, intended p → receives p)
    (humanAct : free disciple)
    (repugnance : ∀ p, coerced p → ¬ free p)
    (exceeds : ¬ entitledByOwnPowers disciple) :
    (receives disciple ∧ ¬ coerced disciple) ∧ ¬ entitledByOwnPowers disciple := ⟨Aquinas.MoralCauseOfGrace.an_infallibly_intended_gift_need_not_be_coerced intended receives free coerced disciple purpose efficacy humanAct repugnance,exceeds⟩

end Aquinas.ThePrincipalGiverAndThePreparationOfTheRecipient
