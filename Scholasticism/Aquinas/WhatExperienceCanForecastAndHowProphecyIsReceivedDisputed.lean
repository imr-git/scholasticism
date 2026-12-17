import Scholasticism.Aquinas.SourcesOfProphecy
import Scholasticism.Aquinas.SpiritualMinistry
import Scholasticism.Aquinas.TheProphetsCommunityConditionalWarningsAndTheScopeOfNecessityDisputed

namespace Aquinas.WhatExperienceCanForecastAndHowProphecyIsReceivedDisputed

/-- II-II.172.1, arg. 1. Gregory and Augustine discuss foreseeing things when less occupied with outward sense. An inference from observed causes can yield anticipation. If observations agree across two genuine alternatives with different outcomes, their agreement cannot give infallible knowledge of the event in itself. -/
theorem a_natural_capacity_to_notice_signs_does_not_identify_the_particular_future_among_histories_sharing_those_signs
    {W E : Type}
    (observed : W → E)
    (outcome : W → Bool)
    (one other : W)
    (same : observed one = observed other)
    (differs : outcome one ≠ outcome other) :
    ¬ Aquinas.SignsAndForeknowledge.determinedBy observed outcome := Aquinas.SourcesOfProphecy.natural_observation_cannot_guarantee_a_contingent_outcome_when_the_causes_underdescribe_it observed outcome one other same differs

/-- II-II.172.1, arg. 2. The objection assumes that greater waking alertness must include whatever a sleeper perceives. Aquinas grants a better exercise of judgment when awake and less distraction from slight impressions in sleep. The two comparisons can run in opposite directions. -/
theorem keener_waking_judgment_does_not_entail_greater_sensitivity_to_every_slight_impression
    {S : Type}
    (strongerJudgment moreReceptive : S → S → Prop)
    (awake asleep : S)
    (reason : strongerJudgment awake asleep)
    (impression : moreReceptive asleep awake)
    (order : ∀ a b, moreReceptive a b → ¬ moreReceptive b a) :
    ¬ (∀ a b, strongerJudgment a b → moreReceptive a b) := fun h => order _ _ impression (h _ _ reason)

/-- II-II.172.1, arg. 3. The objector cites ants gathering in anticipation of rain and fish reacting to weather. In Aquinas’s reading the response may be prompted by a present cause. A successful response under one cue does not establish direct apprehension of a future event in itself. -/
theorem an_animals_response_to_signs_of_weather_does_not_establish_knowledge_of_an_event_apart_from_its_causes
    {A : Type}
    (respondsToCue anticipates byVision : A → Prop)
    (gathering : A)
    (animal : respondsToCue gathering ∧ anticipates gathering)
    (source : ¬ byVision gathering) :
    (∃ a, respondsToCue a ∧ anticipates a) ∧ ¬ (∀ a, anticipates a → byVision a) := ⟨⟨gathering,animal⟩,fun h => source (h _ animal.2)⟩

/-- II-II.172.1, arg. 4. Proverbs links loss of vision with harm to a people. The objection imports a maxim about nature providing necessities. The contested step is whether the necessity for worship and right government falls wholly within the range of unaided nature. -/
theorem a_need_for_prophetic_guidance_in_worship_does_not_imply_that_nature_supplies_it_without_grace
    {G : Type}
    (needed naturalEnd suppliedByNature : G → Prop)
    (guidance : G)
    (worship : needed guidance)
    (provision : ∀ g, needed g → naturalEnd g → suppliedByNature g)
    (insufficiency : ¬ suppliedByNature guidance) :
    ¬ naturalEnd guidance ∧ ¬ (∀ g, needed g → suppliedByNature g) := ⟨fun h => insufficiency (provision _ worship h),fun h => insufficiency (h _ worship)⟩

/-- II-II.172.1, s. c.. Second Peter assigns the initiative of prophecy to the Holy Spirit while human speakers utter the words. Given the passage’s denial that the prophecy originated by human choice, the reality of human utterance need not make that choice its initiating cause. -/
theorem peters_account_of_inspired_speech_denies_a_prophecy_originating_simply_in_the_prophets_own_will
    {U : Type}
    (spokenByPerson movedBySpirit initiatedByChoice : U → Prop)
    (utterance : U)
    (peter : spokenByPerson utterance ∧ movedBySpirit utterance)
    (initiative : ¬ initiatedByChoice utterance) :
    (∃ u, spokenByPerson u ∧ movedBySpirit u) ∧ ¬ (∀ u, spokenByPerson u → initiatedByChoice u) := ⟨⟨utterance,peter⟩,fun h => initiative (h _ peter.1)⟩

/-- II-II.172.1, ad 1. The reply allows perception of a slight natural impression and a revelation from a higher source. Gregory distinguishes anticipation through the soul’s subtlety from prophecy. Withdrawal from the senses is common to the two explanatory cases and therefore need not identify the source. -/
theorem gregorys_two_explanations_leave_the_source_of_an_anticipation_underdetermined_by_withdrawal_from_external_sense
    {A : Type}
    (withdrawn naturalCue higherSource : A → Prop)
    (natural prophetic : A)
    (one : withdrawn natural ∧ naturalCue natural ∧ ¬ higherSource natural)
    (other : withdrawn prophetic ∧ higherSource prophetic) :
    (∃ a, withdrawn a ∧ higherSource a) ∧ ¬ (∀ a, withdrawn a → higherSource a) := ⟨⟨prophetic,other⟩,fun h => one.2.2 (h _ one.1)⟩

/-- II-II.172.1, ad 2. Aquinas refers back to divination and assigns sleep less competition from outward sensory occupation while reserving stronger judgment for waking reason. The answer depends on separating those capacities, so a reversal on one scale leaves the other comparison intact. -/
theorem gregorys_and_aristotles_discussion_of_sleep_compares_impression_and_judgment_on_two_distinct_scales
    {S : Type}
    (strongerJudgment moreReceptive : S → S → Prop)
    (awake asleep : S)
    (reason : strongerJudgment awake asleep)
    (impression : moreReceptive asleep awake)
    (order : ∀ a b, moreReceptive a b → ¬ moreReceptive b a) :
    ¬ (∀ a b, strongerJudgment a b → moreReceptive a b) := keener_waking_judgment_does_not_entail_greater_sensitivity_to_every_slight_impression strongerJudgment moreReceptive awake asleep reason impression order

/-- II-II.172.1, ad 3. The reply locates animal anticipation in the present influence of causes and gives human reason a different way of anticipating through them. The restriction to furnished causal signs leaves open the particular effect when the signs permit alternative outcomes. -/
theorem the_natural_impressions_to_which_aquinas_attributes_an_animals_behavior_do_not_determine_every_future_outcome
    {W E : Type}
    (observed : W → E)
    (outcome : W → Bool)
    (one other : W)
    (same : observed one = observed other)
    (differs : outcome one ≠ outcome other) :
    ¬ Aquinas.SignsAndForeknowledge.determinedBy observed outcome := Aquinas.SourcesOfProphecy.natural_observation_cannot_guarantee_a_contingent_outcome_when_the_causes_underdescribe_it observed outcome one other same differs

/-- II-II.172.1, ad 4. The reply stresses worship as an end for which Aquinas judges nature insufficient and grace requisite. The earlier logical distinction between necessity and natural sufficiency explains why the maxim about necessary things cannot by itself supply prophetic knowledge. -/
theorem a_peoples_need_for_direction_in_worship_can_extend_beyond_natures_unassisted_capacity
    {G : Type}
    (needed naturalEnd suppliedByNature : G → Prop)
    (guidance : G)
    (worship : needed guidance)
    (provision : ∀ g, needed g → naturalEnd g → suppliedByNature g)
    (shortfall : ¬ suppliedByNature guidance) :
    ¬ naturalEnd guidance ∧ ¬ (∀ g, needed g → suppliedByNature g) := a_need_for_prophetic_guidance_in_worship_does_not_imply_that_nature_supplies_it_without_grace needed naturalEnd suppliedByNature guidance worship provision shortfall

/-- II-II.172.2, arg. 1. Wisdom 7 joins friendship and prophecy under one source. The objector transfers immediacy from the gift of charity to the effect in the intellect. Common origin of two gifts does not entail identical mediation. -/
theorem one_divine_wisdom_can_make_friends_and_prophets_without_producing_both_effects_in_the_same_manner
    {G S : Type}
    (origin : G → S)
    (mediated : G → Prop)
    (charity prophecy : G)
    (god : S)
    (source : origin charity = god ∧ origin prophecy = god)
    (methods : ¬ mediated charity ∧ mediated prophecy) :
    origin charity = origin prophecy ∧ ¬ (∀ x y, origin x = origin y → (mediated x ↔ mediated y)) := ⟨source.1.trans source.2.symm,fun h => methods.1 ((h _ _ (source.1.trans source.2.symm)).2 methods.2)⟩

/-- II-II.172.2, arg. 2. Paul assigns different gifts to one Spirit. The objection needs to make divine origin incompatible with angelic transmission. The article’s premise drawn from Dionysius allows the two relations to one gift. -/
theorem assigning_the_charism_to_the_holy_spirit_does_not_exclude_a_created_minister_of_the_same_gift
    {G A : Type}
    (divine prophetic : G → Prop)
    (transmits : A → G → Prop)
    (gift : G)
    (given : prophetic gift)
    (firstCause : ∀ g, prophetic g → divine g)
    (mediation : ∀ g, divine g → ∃ a, transmits a g) :
    divine gift ∧ ∃ a, transmits a gift := Aquinas.SourcesOfProphecy.angelic_mediation_preserves_the_divine_source_of_prophecy divine prophetic transmits gift given firstCause mediation

/-- II-II.172.2, arg. 3. Cassiodorus names prophecy for divine revelation. A name derived from the first cause can remain applicable whether or not there is a minister. The premise that human and angelic mediation would exclude that name is the disputed inference. -/
theorem calling_a_revelation_divine_identifies_its_principal_source_without_denominating_it_from_every_intermediate_minister
    {G A : Type}
    (divine prophetic : G → Prop)
    (transmits : A → G → Prop)
    (gift : G)
    (given : prophetic gift)
    (source : ∀ g, prophetic g → divine g)
    (orderOfGiving : ∀ g, divine g → ∃ a, transmits a g) :
    divine gift ∧ ∃ a, transmits a gift := assigning_the_charism_to_the_holy_spirit_does_not_exclude_a_created_minister_of_the_same_gift divine prophetic transmits gift given source orderOfGiving

/-- II-II.172.2, s. c.. Dionysius attributes the ancient fathers’ divine visions to the mediation of heavenly powers. Under Aquinas’s premise that these visions were prophetic, the text supplies an actual instance and refutes the exclusion of every intermediary. -/
theorem dionysiuss_testimony_to_divine_visions_received_through_heavenly_powers_supplies_a_case_of_mediation
    {V A : Type}
    (divine prophetic : V → Prop)
    (mediatedBy : V → A → Prop)
    (vision : V)
    (angel : A)
    (fathers : divine vision ∧ mediatedBy vision angel)
    (classification : prophetic vision) :
    (∃ v a, divine v ∧ prophetic v ∧ mediatedBy v a) ∧ ¬ (∀ v, prophetic v → ∀ a, ¬ mediatedBy v a) := ⟨⟨vision,angel,fathers.1,classification,fathers.2⟩,fun h => h _ classification _ fathers.2⟩

/-- II-II.172.2, ad 1. The reply distinguishes charity as perfection of the will from prophecy as perfection of the intellect. The earlier treatment of angelic influence describes an intellectual presentation adapted to a human recipient. Aquinas separately reserves inward movement of the will to God. -/
theorem the_divine_friending_of_the_will_and_the_ministry_of_an_angel_to_the_intellect_have_distinct_recipients
    {P C : Type}
    (human : P)
    (mystery : C)
    (strengthened : P → Prop)
    (sensible receives : P → C → Prop)
    (immediatelyMovesWill : Prop)
    (strength : strengthened human)
    (presentation : sensible human mystery)
    (humanMode : ∀ p c, strengthened p → sensible p c → receives p c)
    (reserved : ¬ immediatelyMovesWill) :
    receives human mystery ∧ ¬ immediatelyMovesWill := ⟨Aquinas.Prima.human_illumination_requires_a_mode_proportioned_to_human_reception P C human mystery strengthened sensible receives strength presentation humanMode,reserved⟩

/-- II-II.172.2, ad 2. Aquinas answers that divine agency as first principle remains with the Holy Spirit when the gift is administered through an angel. Under the specified hierarchy the proposition about the source and the existential claim about a minister follow together. -/
theorem pauls_attribution_of_the_charisms_to_the_spirit_specifies_a_first_principle
    {G A : Type}
    (divine prophetic : G → Prop)
    (transmits : A → G → Prop)
    (gift : G)
    (given : prophetic gift)
    (firstCause : ∀ g, prophetic g → divine g)
    (orderOfGiving : ∀ g, divine g → ∃ a, transmits a g) :
    divine gift ∧ ∃ a, transmits a gift := assigning_the_charism_to_the_holy_spirit_does_not_exclude_a_created_minister_of_the_same_gift divine prophetic transmits gift given firstCause orderOfGiving

/-- II-II.172.2, ad 3. The reply treats a minister as an instrument acting in a principal agent’s power. A transmission carried out by a minister can thus be truly ascribed to the source, and the ascription does not identify the minister with the principal. -/
theorem an_instrumental_act_can_be_ascribed_to_the_principal_agent_in_whose_power_the_instrument_acts
    {A G : Type}
    (acts : A → G → Prop)
    (serves : A → A → Prop)
    (attributed : G → A → Prop)
    (angel god : A)
    (message : G)
    (ministry : acts angel message ∧ serves angel god)
    (relation : ∀ a g p, acts a g → serves a p → attributed g p)
    (distinction : angel ≠ god) :
    attributed message god ∧ (∃ a, acts a message ∧ a ≠ god) := ⟨relation _ _ _ ministry.1 ministry.2,⟨angel,ministry.1,distinction⟩⟩

/-- II-II.172.3, arg. 1. Jerome says that sailors and herdsmen draw comparisons from their experience, and explains the roar in Amos by the prophet’s pastoral background. An image can depend on the source of a comparison while the truth expressed by it comes from a further source. -/
theorem the_source_of_amoss_pastoral_imagery_does_not_determine_the_source_of_his_prophetic_message
    {U I C : Type}
    (image : U → I)
    (message : U → C)
    (shepherd sailor : U)
    (forms : image shepherd ≠ image sailor)
    (content : message shepherd = message sailor) :
    ¬ (∀ x y, message x = message y → image x = image y) := fun h => forms (h _ _ content)

/-- II-II.172.3, arg. 2. The objection reasons from prior disposition for natural learning to a fortiori necessity for higher contemplation. The body allows God to give the disposition at the same time as the revelation. The case excludes the proposed need for prior natural preparation while retaining an appropriate condition at reception. -/
theorem the_inference_from_an_acquired_science_to_a_prophecy_requires_the_same_constraint_on_their_causes
    {P : Type}
    (prior ready receives : P → Prop)
    (recipient : P)
    (novel : ¬ prior recipient)
    (prepared : ready recipient)
    (bestowed : receives recipient) :
    ∃ p, receives p ∧ ready p ∧ ¬ prior p := Aquinas.SourcesOfProphecy.a_disposition_given_together_with_a_gift_need_not_preexist_it prior ready receives recipient novel prepared bestowed

/-- II-II.172.3, arg. 3. Jerome’s example concerns a temporary preoccupation. Aquinas grants that a serious impediment can obstruct actual prophecy while present but denies that such an impediment is beyond divine removal. The inference fails across times. -/
theorem a_condition_that_blocks_reception_while_it_lasts_need_not_prevent_reception_after_its_removal
    {T : Type}
    (impeded receives : T → Prop)
    (before after : T)
    (initial : impeded before)
    (rule : ∀ t, impeded t → ¬ receives t)
    (later : receives after) :
    ¬ receives before ∧ ¬ impeded after ∧ before ≠ after := by
  have barred := rule _ initial
  exact ⟨barred,fun h => rule _ h later,fun h => barred (h ▸ later)⟩

/-- II-II.172.3, s. c.. Gregory speaks of a young musician becoming a psalmist and the herdsman who gathered sycamores becoming a prophet. Paul assigns the distribution of gifts to one Spirit. A previously untrained recipient provides a concrete case where a gift coincides with the preparation for its exercise. -/
theorem gregorys_psalmist_and_gatherer_of_sycamores_show_why_prior_profession_is_an_inadequate_criterion_of_prophecy
    {P : Type}
    (priorPreparation ready receives : P → Prop)
    (herdsman : P)
    (prior : ¬ priorPreparation herdsman)
    (divinePreparation : ready herdsman)
    (distributed : receives herdsman) :
    ∃ p, receives p ∧ ready p ∧ ¬ priorPreparation p := the_inference_from_an_acquired_science_to_a_prophecy_requires_the_same_constraint_on_their_causes priorPreparation ready receives herdsman prior divinePreparation distributed

/-- II-II.172.3, ad 1. The reply says that God need not alter the prophet’s characteristic choice of familiar images. If two images express the same matter, retaining a particular image gives no argument that divine inspiration must replace the recipient’s experience. -/
theorem changing_the_similitude_need_not_change_the_truth_disclosed_in_prophecy
    {U I C : Type}
    (image : U → I)
    (message : U → C)
    (pastoral maritime : U)
    (forms : image pastoral ≠ image maritime)
    (meaning : message pastoral = message maritime) :
    ¬ (∀ x y, message x = message y → image x = image y) := the_source_of_amoss_pastoral_imagery_does_not_determine_the_source_of_his_prophetic_message image message pastoral maritime forms meaning

/-- II-II.172.3, ad 2. Aquinas says natural causes require suitable matter beforehand, while the universal divine cause can produce the disposition with the effect. One such case gives an exception to the generalization while retaining disposition as a condition at reception. -/
theorem the_natural_requirement_of_disposed_matter_cannot_be_extended_to_every_gift_when_its_cause_can_also_dispose_the_recipient
    {P : Type}
    (prior ready receives : P → Prop)
    (prophet : P)
    (novel : ¬ prior prophet)
    (readiness : ready prophet)
    (gift : receives prophet) :
    ¬ (∀ p, receives p → prior p) ∧ (∃ p, receives p ∧ ready p ∧ ¬ prior p) := by
  have caseGiven := the_inference_from_an_acquired_science_to_a_prophecy_requires_the_same_constraint_on_their_causes prior ready receives prophet novel readiness gift
  exact ⟨fun h => novel (h _ gift),caseGiven⟩

/-- II-II.172.3, ad 3. The reply treats certain preoccupations as obstacles to the present exercise of prophecy. Aquinas’s theological premise is God’s power to remove a hindrance. A formerly impeded recipient can therefore receive without both conditions being asserted at one time. -/
theorem an_antecedent_impediment_may_be_removed_before_the_actual_reception_it_would_prevent
    {T : Type}
    (impeded receives : T → Prop)
    (before after : T)
    (initial : impeded before)
    (rule : ∀ t, impeded t → ¬ receives t)
    (later : receives after) :
    ¬ receives before ∧ ¬ impeded after ∧ before ≠ after := a_condition_that_blocks_reception_while_it_lasts_need_not_prevent_reception_after_its_removal impeded receives before after initial rule later

end Aquinas.WhatExperienceCanForecastAndHowProphecyIsReceivedDisputed
