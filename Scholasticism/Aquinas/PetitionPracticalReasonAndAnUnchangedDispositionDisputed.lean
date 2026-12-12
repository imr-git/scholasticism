import Scholasticism.Aquinas.AccessibleObjectsOfMeditationAndTheTearsOfReunionDisputed
import Scholasticism.Aquinas.PetitionAndPrayer

namespace Aquinas.PetitionPracticalReasonAndAnUnchangedDispositionDisputed

/-- II-II.83.1, arg. 1. The psalm says that God hears the desire of the poor. Inferring identity of desire and prayer from being heard requires uniqueness under that shared description. -/
theorem the_psalms_heard_desire_yields_identity_with_prayer_only_if_being_heard_identifies_one_act
    {A : Type}
    (heard : A → Prop)
    (desire prayer : A)
    (psalm : heard desire)
    (petition : heard prayer)
    (uniqueness : ∀ a b, heard a → heard b → a = b) :
    desire = prayer := uniqueness desire prayer psalm petition

/-- II-II.83.1, arg. 2. The objector cites Dionysius on prayer uniting the person to God and love as appetitive. Deriving the faculty from the end requires a classification covering every means to that end. -/
theorem an_end_of_union_identifies_the_appetitive_power_only_if_every_act_tending_to_union_is_immediately_appetitive
    {A : Type}
    (directedToUnion appetitive : A → Prop)
    (prayer : A)
    (dionysius : directedToUnion prayer)
    (generalization : ∀ a, directedToUnion a → appetitive a) :
    appetitive prayer := generalization prayer dionysius

/-- II-II.83.1, arg. 3. The objection lists apprehension, judgment and inference. Exclusion from each gives the objection’s conclusion only under an exhaustive division of intellectual acts. -/
theorem the_aristotelian_division_excludes_prayer_from_intellect_only_if_the_three_speculative_operations_exhaust_it
    {A : Type}
    (intellectual simpleApprehension mentalJudgment reasoningStep : A → Prop)
    (petition : A)
    (division : ∀ a, intellectual a → simpleApprehension a ∨ mentalJudgment a ∨ reasoningStep a)
    (first : ¬ simpleApprehension petition)
    (second : ¬ mentalJudgment petition)
    (third : ¬ reasoningStep petition) :
    ¬ intellectual petition := fun h => (division petition h).elim first (fun k => k.elim second third)

/-- II-II.83.1, s. c.. The contrary cites Isidore on praying as speaking. The relevant middle term is meaningful utterance, assigned here to intellect. -/
theorem isidores_equation_of_praying_and_saying_supports_the_intellectual_classification_of_a_petition
    {A : Type}
    (prayer meaningfulSpeech intellectualWork : A → Prop)
    (petition : A)
    (request : prayer petition)
    (isidore : ∀ a, prayer a → meaningfulSpeech a)
    (expression : ∀ a, meaningfulSpeech a → intellectualWork a) :
    intellectualWork petition := expression petition (isidore petition request)

/-- II-II.83.1, ad 1. Aquinas offers two readings. Desire can cause the prayer that interprets it, or God can hear before the cry as in Isaiah 65. The second reading separates hearing from already having asked aloud. -/
theorem isaiahs_reply_before_the_cry_distinguishes_being_heard_from_having_already_voiced_a_petition
    {T : Type}
    (desireHeard cryAlreadyVoiced : T → Prop)
    (priorMoment : T)
    (isaiah : desireHeard priorMoment)
    (beforeCry : ¬ cryAlreadyVoiced priorMoment) :
    ¬ (∀ t, desireHeard t → cryAlreadyVoiced t) := fun h => beforeCry (h priorMoment isaiah)

/-- II-II.83.1, ad 2. Aquinas distinguishes union as the intended good and the mind’s own approach to the one addressed. Both can belong to an act of reason moved by love. -/
theorem union_with_god_can_enter_prayer_through_what_is_asked_and_through_the_petitioners_approach
    {A : Type}
    (asksForUnion approachesGodInMind movedByCharity : A → Prop)
    (petition : A)
    (psalm : asksForUnion petition)
    (ascent : approachesGodInMind petition)
    (love : movedByCharity petition) :
    ∃ a, movedByCharity a ∧ asksForUnion a ∧ approachesGodInMind a := ⟨petition, love, psalm, ascent⟩

/-- II-II.83.1, ad 3. The reply invokes the article’s practical account of ordering without compulsion. A request can thus be an exercise of reason beyond the three speculative acts. -/
theorem the_three_speculative_acts_do_not_exhaust_the_practical_directing_of_another_by_request
    {A : Type}
    (petition ordersAnAct exerciseOfReason imposesNecessity : A → Prop)
    (prayer : A)
    (request : petition prayer)
    (directs : ∀ a, petition a → ordersAnAct a)
    (rational : ∀ a, ordersAnAct a → exerciseOfReason a)
    (freeRecipient : ¬ imposesNecessity prayer) :
    exerciseOfReason prayer ∧ ¬ imposesNecessity prayer := Aquinas.PetitionAndPrayer.a_petition_orders_an_act_without_commanding_the_recipient petition ordersAnAct exerciseOfReason imposesNecessity prayer request directs rational freeRecipient

/-- II-II.83.2, arg. 1. The objection treats informing the recipient of unknown needs as the sole office of petition. Matthew 6 excludes the ignorance that office would require. -/
theorem matthews_omniscience_premise_rules_out_informing_god_of_an_unknown_need
    {N : Type}
    (need knownToGod : N → Prop)
    (petitionsSupplyNewInformation : N → Prop)
    (lack : N)
    (actual : need lack)
    (matthew : ∀ n, need n → knownToGod n)
    (information : ∀ n, petitionsSupplyNewInformation n → ¬ knownToGod n) :
    ¬ petitionsSupplyNewInformation lack := fun h => information lack h (matthew lack actual)

/-- II-II.83.2, arg. 2. The objection invokes the immutability described in 1 Samuel. It excludes efficacy only if obtaining the gift entails a change in the divine disposition. -/
theorem the_immutability_objection_turns_on_making_a_changed_disposition_necessary_for_an_effective_prayer
    {D : Type}
    (before after : D)
    (obtainsGift : Prop)
    (immutability : before = after)
    (alterationRequired : obtainsGift → before ≠ after) :
    ¬ obtainsGift := fun h => alterationRequired h immutability

/-- II-II.83.2, arg. 3. The objection cites Seneca on the cost of entreaty. Its conclusion needs the extra assumption that a most generous giver never makes any good depend on a request. -/
theorem the_senecan_objection_applies_a_preference_for_unsolicited_gifts_to_every_instance_of_liberality
    {G : Type}
    (awaitsRequest fittingGiftOfGenerosity : G → Prop)
    (gift : G)
    (condition : awaitsRequest gift)
    (exclusiveRanking : ∀ g, awaitsRequest g → ¬ fittingGiftOfGenerosity g) :
    ¬ fittingGiftOfGenerosity gift := exclusiveRanking gift condition

/-- II-II.83.2, s. c.. Luke 18 calls for persevering prayer. Aquinas invokes the instruction as warrant for its fittingness. -/
theorem lukes_injunction_to_pray_supplies_a_counterexample_to_a_blanket_prohibition_of_prayer
    {A : Type}
    (commanded fitting : A → Prop)
    (prayer : A)
    (luke : commanded prayer)
    (precept : ∀ a, commanded a → fitting a) :
    ∃ a, commanded a ∧ fitting a := ⟨prayer, luke, precept prayer luke⟩

/-- II-II.83.2, ad 1. Aquinas reassigns the epistemic effect of the petition. The person can come to consider the need for divine aid although that need was known to God beforehand. -/
theorem the_petition_can_draw_the_worshippers_attention_to_a_need_already_known_to_god
    {P N : Type}
    (needs : P → N → Prop)
    (knowsBefore recognizesInPrayer : P → N → Prop)
    (worshipper god : P)
    (aid : N)
    (lack : needs worshipper aid)
    (foreknowledge : knowsBefore god aid)
    (dependence : ∀ p n, needs p n → recognizesInPrayer p n) :
    knowsBefore god aid ∧ recognizesInPrayer worshipper aid := ⟨foreknowledge, dependence worshipper aid lack⟩

/-- II-II.83.2, ad 2. The reply appeals directly to the body’s providential order, in which the petition is among the appointed means. Applying this account preserves the disposition while yielding the gift. -/
theorem receiving_an_ordained_gift_by_prayer_can_fulfill_an_unchanged_divine_disposition
    {C G D : Type}
    (arranges : D → C → G → Prop)
    (occurs : C → Prop)
    (obtained : G → Prop)
    (before after : D)
    (request : C)
    (gift : G)
    (plan : arranges before request gift)
    (stable : before = after)
    (petition : occurs request)
    (causal : ∀ d c g, arranges d c g → occurs c → obtained g) :
    arranges after request gift ∧ obtained gift := Aquinas.PetitionAndPrayer.a_stable_providential_order_can_include_petition_among_its_causes arranges occurs obtained before after request gift plan stable petition causal

/-- II-II.83.2, ad 3. Aquinas says that God gives many things unasked, while asking for others can foster trust and gratitude. The second class does not exclude the first. -/
theorem an_unsolicited_gift_and_a_gift_received_by_asking_can_coexist_within_the_same_givers_liberality
    {G : Type}
    (freelyGiven requested : G → Prop)
    (unsolicited sought : G)
    (first : freelyGiven unsolicited)
    (noRequest : ¬ requested unsolicited)
    (second : freelyGiven sought)
    (prayed : requested sought) :
    (∃ g, freelyGiven g ∧ ¬ requested g) ∧ (∃ g, freelyGiven g ∧ requested g) := ⟨⟨unsolicited, first, noRequest⟩, ⟨sought, second, prayed⟩⟩

/-- II-II.83.3, arg. 1. The objection locates religion in will and prayer in intellect. Its exclusion of prayer requires each act of religion to be immediately elicited in will. -/
theorem the_faculty_objection_assumes_that_a_virtue_can_direct_only_acts_immanent_in_its_own_power
    {A : Type}
    (actOfReligion immanentInWill : A → Prop)
    (prayer : A)
    (intellect : ¬ immanentInWill prayer)
    (proposedScope : ∀ a, actOfReligion a → immanentInWill a) :
    ¬ actOfReligion prayer := fun h => intellect (proposedScope prayer h)

/-- II-II.83.3, arg. 2. The objection assigns prayer to mere willingness while putting worship under a precept. Its reasoning requires an exclusion between wanting to ask and an obligation to ask. -/
theorem the_voluntariness_objection_requires_that_a_petition_for_what_is_willed_cannot_be_prescribed
    {A : Type}
    (merelyOptional prescribed actOfWorship : A → Prop)
    (prayer : A)
    (optional : merelyOptional prayer)
    (separation : ∀ a, merelyOptional a → ¬ prescribed a)
    (command : ∀ a, actOfWorship a → prescribed a) :
    ¬ actOfWorship prayer := fun h => separation prayer optional (command prayer h)

/-- II-II.83.3, arg. 3. The objector contrasts asking to receive something with offering worship. A universal exclusion is needed to carry that contrast to every petition. -/
theorem the_objection_from_receiving_and_offering_assumes_prayer_cannot_do_both
    {A : Type}
    (asksToReceive rendersHonor actOfReligion : A → Prop)
    (prayer : A)
    (receives : asksToReceive prayer)
    (exclusion : ∀ a, asksToReceive a → ¬ rendersHonor a)
    (religion : ∀ a, actOfReligion a → rendersHonor a) :
    ¬ actOfReligion prayer := fun h => exclusion prayer receives (religion prayer h)

/-- II-II.83.3, s. c.. The contrary reads the psalm comparing prayer with incense through the gloss on the old law’s offering. The inference depends on the worship signified in the figure. -/
theorem the_gloss_reads_the_incense_of_the_old_law_as_a_figure_of_prayer
    {A : Type}
    (figures : A → A → Prop)
    (offeredInWorship expressesWorship : A → Prop)
    (incense prayer : A)
    (oldLaw : offeredInWorship incense)
    (gloss : figures incense prayer)
    (spiritualReading : ∀ a b, offeredInWorship a → figures a b → expressesWorship b) :
    expressesWorship prayer := spiritualReading incense prayer oldLaw gloss

/-- II-II.83.3, ad 1. Aquinas applies the account of command to the intellect’s prayer. A power distinct from will can participate in its direction toward reverence. -/
theorem religion_can_direct_an_intellectual_act_through_the_will_that_moves_other_powers
    {P : Type}
    (commanded participatesInReligiousDirection : P → Prop)
    (intellect will : P)
    (distinction : intellect ≠ will)
    (movement : commanded intellect)
    (participation : ∀ p, commanded p → participatesInReligiousDirection p) :
    ∃ p, p ≠ will ∧ participatesInReligiousDirection p := Aquinas.MoralSinSubject.command_extends_voluntariness_to_other_powers commanded participatesInReligiousDirection intellect will distinction movement participation

/-- II-II.83.3, ad 2. The reply puts right desire under charity and asking under religion, citing the instruction to ask in Matthew 7. The two precepts accordingly govern different acts. -/
theorem the_precept_of_charity_can_govern_right_desire_and_the_precept_of_religion_its_expression_as_request
    {A : Type}
    (underCharity underReligion : A → Prop)
    (desire petition : A)
    (charity : underCharity desire)
    (matthew : underReligion petition)
    (distinctActs : desire ≠ petition) :
    ∃ a b, underCharity a ∧ underReligion b ∧ a ≠ b := ⟨desire, petition, charity, matthew, distinctActs⟩

/-- II-II.83.3, ad 3. Aquinas replies that prayer presents the mind to God in reverent submission. The same instance can therefore be a request and an offering. -/
theorem the_petitioner_can_offer_the_mind_itself_while_requesting_a_gift
    {A : Type}
    (requestsGift submitsMind offersMind : A → Prop)
    (prayer : A)
    (request : requestsGift prayer)
    (reverence : submitsMind prayer)
    (presentation : ∀ a, submitsMind a → offersMind a) :
    ∃ a, requestsGift a ∧ offersMind a := ⟨prayer, request, presentation prayer reverence⟩

end Aquinas.PetitionPracticalReasonAndAnUnchangedDispositionDisputed
