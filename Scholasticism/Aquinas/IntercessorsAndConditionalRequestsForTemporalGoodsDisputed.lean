import Scholasticism.Aquinas.PetitionPracticalReasonAndAnUnchangedDispositionDisputed

namespace Aquinas.IntercessorsAndConditionalRequestsForTemporalGoodsDisputed

/-- II-II.83.4, arg. 1. The objector combines the act’s classification as worship with worship being due to God alone. Its restriction on every addressee requires equating invocation with such worship. -/
theorem the_objection_from_divine_worship_requires_every_addressee_of_a_prayer_to_be_its_object_of_worship
    {P : Type}
    (invoked worshipped : P → Prop)
    (god : P)
    (identification : ∀ p, invoked p → worshipped p)
    (reserved : ∀ p, worshipped p → p = god) :
    ∀ p, invoked p → p = god := fun p h => reserved p (identification p h)

/-- II-II.83.4, arg. 2. The objector cites Augustine on the dead lacking ordinary knowledge of the living. A restriction excluding received knowledge would be needed to conclude complete ignorance of an inward request. -/
theorem the_argument_about_a_hidden_petition_needs_all_knowledge_of_it_to_be_natural_knowledge
    {P : Type}
    (naturallyKnows knowsPetition : P → Prop)
    (departed : P)
    (augustine : ¬ naturallyKnows departed)
    (restriction : ∀ p, knowsPetition p → naturallyKnows p) :
    ¬ knowsPetition departed := fun h => augustine (restriction departed h)

/-- II-II.83.4, arg. 3. The objection compares those united by grace in earthly life or purgatory with the saints in heaven. Under the cited practice, union by grace alone does not suffice for invocation. -/
theorem union_by_grace_alone_does_not_pick_out_the_saints_addressed_in_prayer
    {P : Type}
    (unitedByGrace invokedInPrayer : P → Prop)
    (pilgrim : P)
    (grace : unitedByGrace pilgrim)
    (practice : ¬ invokedInPrayer pilgrim) :
    ¬ (∀ p, unitedByGrace p → invokedInPrayer p) := fun h => practice (h pilgrim grace)

/-- II-II.83.4, s. c.. The contrary interprets Job 5 as authorizing an appeal to a holy one. Its scriptural instance concerns an addressee of appeal. -/
theorem job_is_cited_for_an_appeal_to_one_of_the_holy_ones
    {P : Type}
    (holyOne mayAppealTo : P → Prop)
    (addressee : P)
    (job : holyOne addressee)
    (reading : ∀ p, holyOne p → mayAppealTo p) :
    ∃ p, holyOne p ∧ mayAppealTo p := ⟨addressee, job, reading addressee job⟩

/-- II-II.83.4, ad 1. Aquinas’s distinction of addresses, one to grant and one to intercede, answers the appeal to worship of God alone. -/
theorem a_saint_asked_to_intercede_need_not_be_treated_as_the_source_of_the_requested_grace
    {P : Type}
    (intercedes grantsGrace : P → Prop)
    (saint god : P)
    (intercession : intercedes saint)
    (distinctive : saint ≠ god)
    (divineGift : ∀ p, grantsGrace p → p = god) :
    ∃ p, intercedes p ∧ ¬ grantsGrace p := Aquinas.PetitionAndPrayer.an_intercessor_can_be_invoked_without_being_the_giver_of_grace intercedes grantsGrace saint god intercession distinctive divineGift

/-- II-II.83.4, ad 2. Aquinas distinguishes natural cognition from the knowledge Gregory says is manifested in the Word. The result is conditional on the attributed premise about that manifestation. -/
theorem a_petition_unknown_by_natural_power_can_be_made_known_to_the_blessed_in_the_word
    {P R : Type}
    (naturallyKnows shownInWord knowsRequest : P → R → Prop)
    (saint : P)
    (inwardRequest : R)
    (naturalLimit : ¬ naturallyKnows saint inwardRequest)
    (manifestation : shownInWord saint inwardRequest)
    (gregory : ∀ p r, shownInWord p r → knowsRequest p r) :
    knowsRequest saint inwardRequest ∧ ¬ naturallyKnows saint inwardRequest := ⟨gregory saint inwardRequest manifestation, naturalLimit⟩

/-- II-II.83.4, ad 3. The reply distinguishes asking the living in conversation from a petition made to the blessed. The two routes by which a request becomes known can differ. -/
theorem conversation_can_make_a_request_known_to_a_living_person_without_vision_of_the_word
    {P R : Type}
    (hearsSpeech knowsByConversation seesInWord : P → R → Prop)
    (friend : P)
    (request : R)
    (spoken : hearsSpeech friend request)
    (conversation : ∀ p r, hearsSpeech p r → knowsByConversation p r)
    (earthly : ¬ seesInWord friend request) :
    knowsByConversation friend request ∧ ¬ seesInWord friend request := ⟨conversation friend request spoken, earthly⟩

/-- II-II.83.5, arg. 1. The objector combines James on asking amiss with Romans on ignorance of what to ask. The reasoning needs the petitioner to know unaided which object is fitting. -/
theorem uncertainty_about_the_fitting_object_rules_out_a_determinate_petition_only_under_a_knowledge_requirement
    {G : Type}
    (fittingKnownUnaided mayAskDefinitely : G → Prop)
    (good : G)
    (uncertainty : ¬ fittingKnownUnaided good)
    (epistemicTest : ∀ g, mayAskDefinitely g → fittingKnownUnaided g) :
    ¬ mayAskDefinitely good := fun h => uncertainty (epistemicTest good h)

/-- II-II.83.5, arg. 2. The objection contrasts changing God’s will with bringing one’s own will into conformity with it. Its conclusion needs the former description to apply to every determinate petition. -/
theorem asking_definitely_conflicts_with_conformity_only_if_every_such_request_attempts_to_change_the_divine_will
    {A : Type}
    (determinate asksToChangeDivineWill fitting : A → Prop)
    (allRequests : ∀ a, determinate a → asksToChangeDivineWill a)
    (conformity : ∀ a, asksToChangeDivineWill a → ¬ fitting a) :
    ∀ a, determinate a → ¬ fitting a := fun a h => conformity a (allRequests a h)

/-- II-II.83.5, arg. 3. The objector disallows asking for evil and treats an invitation to good as excluding petition. These assumptions exclude every member of the proposed division. -/
theorem the_objection_from_invitation_exhausts_the_goods_to_ask_for_only_if_invitation_makes_asking_pointless
    {G : Type}
    (good evil invited mayAsk : G → Prop)
    (division : ∀ g, evil g ∨ good g)
    (noEvil : ∀ g, evil g → ¬ mayAsk g)
    (gifts : ∀ g, good g → invited g)
    (pointless : ∀ g, invited g → ¬ mayAsk g) :
    ∀ g, ¬ mayAsk g := fun g => (division g).elim (noEvil g) (fun h => pointless g (gifts g h))

/-- II-II.83.5, s. c.. The contrary points to particular petitions taught by Christ in the Lord’s Prayer. One prescribed determinate request contradicts a universal ban. -/
theorem the_prescribed_petitions_in_matthew_and_luke_supply_determinate_things_the_disciple_can_ask
    {G : Type}
    (determinate taughtToAsk mayAsk : G → Prop)
    (bread : G)
    (specific : determinate bread)
    (institution : taughtToAsk bread)
    (authority : ∀ g, taughtToAsk g → mayAsk g) :
    ¬ (∀ g, determinate g → ¬ mayAsk g) := fun h => h bread specific (authority bread institution)

/-- II-II.83.5, ad 1. Aquinas reads the continuation of Romans 8 alongside the confession of ignorance. Inspired holy desire can supply the ground for a right petition. -/
theorem the_spirits_assistance_in_romans_can_supply_right_desire_where_unaided_judgment_is_insufficient
    {P : Type}
    (unaidedKnowledge inspiredHolyDesire asksRightly : P → Prop)
    (person : P)
    (limit : ¬ unaidedKnowledge person)
    (romans : inspiredHolyDesire person)
    (assistance : ∀ p, inspiredHolyDesire p → asksRightly p) :
    asksRightly person ∧ ¬ unaidedKnowledge person := ⟨assistance person romans, limit⟩

/-- II-II.83.5, ad 2. Aquinas reads 1 Timothy 2 as specifying the salvific good God wills. The person who petitions for that good can take the very same good as the object of desire. -/
theorem asking_for_salvation_can_conform_the_petitioners_aim_to_the_revealed_divine_will
    {G : Type}
    (desiredByPetitioner willedByGod : G → Prop)
    (salvation : G)
    (request : desiredByPetitioner salvation)
    (timothy : willedByGod salvation) :
    ∃ g, desiredByPetitioner g ∧ willedByGod g := ⟨salvation, request, timothy⟩

/-- II-II.83.5, ad 3. The reply places devout petition and pious desire among the ways of approaching the offered good. Invitation and a fitting request can thus coincide. -/
theorem prayer_can_be_a_way_of_approaching_the_good_to_which_a_person_is_already_invited
    {G : Type}
    (invitedTo approachedByPrayer fittingRequest : G → Prop)
    (good : G)
    (invitation : invitedTo good)
    (approach : approachedByPrayer good)
    (fitness : ∀ g, invitedTo g → approachedByPrayer g → fittingRequest g) :
    invitedTo good ∧ fittingRequest good := ⟨invitation, fitness good invitation approach⟩

/-- II-II.83.6, arg. 1. The objection reads Matthew 6 as forbidding any search for what is added to the primary good. The inference assumes that petitioning for something necessarily means seeking it principally. -/
theorem seeking_the_kingdom_first_forbids_petition_for_sustenance_only_if_first_means_exclusively
    {G : Type}
    (mayAsk maySeekPrincipally : G → Prop)
    (sustenance : G)
    (priority : ¬ maySeekPrincipally sustenance)
    (identification : ∀ g, mayAsk g → maySeekPrincipally g) :
    ¬ mayAsk sustenance := fun h => priority (identification sustenance h)

/-- II-II.83.6, arg. 2. The objector treats all concern expressed in a request as the solicitude Matthew prohibits. The conclusion requires that identification. -/
theorem the_injunction_against_anxiety_forbids_asking_for_food_only_if_every_such_request_is_anxious
    {A : Type}
    (requestsFood forbiddenAnxiety fitting : A → Prop)
    (prayer : A)
    (food : requestsFood prayer)
    (identification : ∀ a, requestsFood a → forbiddenAnxiety a)
    (injunction : ∀ a, forbiddenAnxiety a → ¬ fitting a) :
    ¬ fitting prayer := injunction prayer (identification prayer food)

/-- II-II.83.6, arg. 3. The objection invokes Paul’s contrast between visible temporal things and unseen eternal things. The exclusion requires attention to the visible thing to be a resting in it. -/
theorem the_visible_good_objection_needs_attention_to_temporal_things_to_detain_the_mind_in_them
    {A : Type}
    (concernsTemporal restsInTemporal turnedToGod : A → Prop)
    (petition : A)
    (matter : concernsTemporal petition)
    (assumption : ∀ a, concernsTemporal a → restsInTemporal a)
    (opposition : ∀ a, restsInTemporal a → ¬ turnedToGod a) :
    ¬ turnedToGod petition := opposition petition (assumption petition matter)

/-- II-II.83.6, arg. 4. The objection adduces temporal or spiritual harm from some temporal goods. Such a counterexample defeats a universal claim about the good’s utility. -/
theorem one_harmful_use_of_a_temporal_good_rules_out_unconditional_utility_in_every_circumstance
    {C : Type}
    (usefulIn : C → Prop)
    (harmfulCircumstance : C)
    (harm : ¬ usefulIn harmfulCircumstance) :
    ¬ (∀ c, usefulIn c) := fun h => harm (h harmfulCircumstance)

/-- II-II.83.6, s. c.. The contrary adduces Proverbs 30 on asking for necessary sustenance. The passage supplies one determinate temporal good which may be asked for. -/
theorem the_request_in_proverbs_is_specified_as_the_necessities_of_life
    {G : Type}
    (temporal scripturallyRequested : G → Prop)
    (necessaryFood : G)
    (bodily : temporal necessaryFood)
    (proverbs : scripturallyRequested necessaryFood) :
    ∃ g, temporal g ∧ scripturallyRequested g := ⟨necessaryFood, bodily, proverbs⟩

/-- II-II.83.6, ad 1. Augustine distinguishes priority of dignity from temporal sequence. The model permits the goods to be sought during the same occasion while the kingdom has higher rank. -/
theorem priority_in_dignity_does_not_require_every_petition_for_the_kingdom_to_precede_all_requests_for_food_in_time
    {G : Type}
    (timeOfSeeking priorityRank : G → Nat)
    (kingdom sustenance : G)
    (sameTime : timeOfSeeking kingdom = timeOfSeeking sustenance)
    (rank : priorityRank kingdom < priorityRank sustenance) :
    priorityRank kingdom < priorityRank sustenance ∧ ¬ (timeOfSeeking kingdom < timeOfSeeking sustenance) := ⟨rank, fun h => Nat.lt_irrefl _ (sameTime ▸ h)⟩

/-- II-II.83.6, ad 2. The reply invokes the earlier distinction of due and disordered care. The laborer’s example extends directly to moderate concern for the bread requested. -/
theorem due_concern_about_bread_does_not_entail_the_disordered_solicitude_prohibited_in_matthew
    {A : Type}
    (caresForTemporal displacesSpiritual : A → Prop)
    (labor : A)
    (bread : caresForTemporal labor)
    (proportion : ¬ displacesSpiritual labor) :
    ¬ (∀ a, caresForTemporal a → displacesSpiritual a) := Aquinas.PatientEnduranceAndCareForTomorrowDisputed.the_laborers_moderate_concern_for_bread_fits_the_earlier_example_of_due_temporal_care caresForTemporal displacesSpiritual labor bread proportion

/-- II-II.83.6, ad 3. Aquinas distinguishes resting in temporal things from intending them in order to beatitude. A request for a material thing can retain a different final object. -/
theorem an_intention_can_take_a_temporal_thing_as_an_instrument_while_retaining_beatitude_as_its_ultimate_end
    {A G : Type}
    (immediateObject finalObject : A → G)
    (petition : A)
    (bread beatitude : G)
    (matter : immediateObject petition = bread)
    (endSought : finalObject petition = beatitude)
    (distinction : bread ≠ beatitude) :
    immediateObject petition ≠ finalObject petition := fun h => distinction (matter.symm.trans (h.trans endSought))

/-- II-II.83.6, ad 4. The reply qualifies the request by the good’s actual service to salvation. The condition excludes requesting it on the same terms in the harmful case. -/
theorem the_condition_about_salvation_can_rule_out_granting_a_requested_temporal_good_in_a_harmful_circumstance
    {C : Type}
    (helpsSalvation conditionRequestsGrant : C → Prop)
    (harmful : C)
    (harm : ¬ helpsSalvation harmful)
    (proviso : ∀ c, conditionRequestsGrant c → helpsSalvation c) :
    ¬ conditionRequestsGrant harmful := fun h => harm (proviso harmful h)

end Aquinas.IntercessorsAndConditionalRequestsForTemporalGoodsDisputed
