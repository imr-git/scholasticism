import Scholasticism.Aquinas.SpeechAndInstruction
import Scholasticism.Aquinas.BodilyRealityGloryAndTheWitnessOfTheScars

namespace Aquinas.ChosenWitnessesAndTheOrderOfTheirEvidence

/-- III.55.1, arg. 1. The objection transfers Paul’s directive about publicly known fault to the reward of publicly known merit. Applied to the public Passion this requires a parallel publicity rule for a future reward. -/
theorem public_merit_requires_a_public_manifestation_only_under_a_corresponding_rule_about_the_reward
    {E : Type}
    (passion : E)
    (publicMerit rewardPublic : E → Prop)
    (passionPublic : publicMerit passion)
    (analogy : ∀ e, publicMerit e → rewardPublic e) :
    rewardPublic passion := analogy _ passionPublic

/-- III.55.1, ad 1. The distinction concerns the order in which the event is known. The publicly suffered Passion belongs to common experience, whereas Aquinas assigns the initial recognition of future glory to chosen recipients. -/
theorem rules_for_public_rewards_in_this_life_do_not_settle_who_sees_a_reward_in_glory
    {E : Type}
    (passion resurrection : E)
    (publiclyVisible orderedToSalvation : E → Prop)
    (passionPublic : publiclyVisible passion)
    (commonGood : orderedToSalvation resurrection)
    (restricted : ¬ publiclyVisible resurrection) :
    passion ≠ resurrection ∧ ¬ (∀ e, orderedToSalvation e → publiclyVisible e) := ⟨fun same => restricted (same ▸ passionPublic),fun all => restricted (all _ commonGood)⟩

/-- III.55.1, arg. 2. Romans 4 assigns the resurrection to common justification. The objection infers that everyone should be a direct recipient. Its added premise excludes mediated communication. -/
theorem a_good_for_all_would_require_universal_firsthand_manifestation_under_an_immediacy_rule
    {P : Type}
    (benefits seesDirectly : P → Prop)
    (common : ∀ p, benefits p)
    (publicity : ∀ p, benefits p → seesDirectly p) :
    ∀ p, seesDirectly p := fun p => publicity p (common p)

/-- III.55.1, ad 2. Aquinas distinguishes immediate appearance from hearing testimony. The article’s preceding theorem yields a firsthand witness and a further believer, who received testimony without having seen. -/
theorem a_general_reception_of_the_resurrection_message_can_extend_beyond_its_immediate_witnesses
    {P : Type}
    (witness hearer : P)
    (saw believes : P → Prop)
    (sight : saw witness)
    (transmission : believes hearer)
    (absent : ¬ saw hearer) :
    (∃ p, saw p) ∧ (∃ p, believes p ∧ ¬ saw p) := Aquinas.Tertia.knowledge_from_chosen_witnesses_can_extend_beyond_their_own_number P witness hearer saw believes sight transmission absent

/-- III.55.1, arg. 3. The objection quotes the Pauline restrictions as Thomas understood them and adds a premise identifying every witness with the public teacher of the assembly. Only under the latter could one conclude that the women were unsuited to be witnesses. -/
theorem the_objection_concerning_women_requires_every_witness_to_hold_the_same_public_office
    {P : Type}
    (mary : P)
    (publicOffice canWitness : P → Prop)
    (historical : ¬ publicOffice mary)
    (identifies : ∀ p, canWitness p → publicOffice p) :
    ¬ canWitness mary := fun h => historical (identifies _ h)

/-- III.55.1, ad 3. Aquinas distinguishes a private announcement to the household of disciples from the public office discussed in II–II.177.2. He also expressly allows the woman with greater charity to surpass a man in glory. The proof uses his historical office distinction and the premise that Mary received the commission. -/
theorem the_womens_mandate_to_tell_the_disciples_does_not_require_the_office_invoked_in_the_objection
    {P : Type}
    (mary : P)
    (privateGift authorized assembly reports : P → Prop)
    (gift : privateGift mary)
    (historical : ¬ authorized mary)
    (office : ∀ p, assembly p → authorized p)
    (commission : reports mary) :
    (∃ p, privateGift p ∧ ¬ assembly p) ∧ reports mary := ⟨Aquinas.SpeechAndInstruction.a_restriction_on_public_office_does_not_entail_incapacity_for_private_instruction privateGift authorized assembly mary gift historical office,commission⟩

/-- III.55.1, s. c.. Peter in Acts 10:40–41 identifies the recipients of manifestation as witnesses appointed in advance. One recipient outside that appointment is correspondingly excluded from the firsthand group. -/
theorem acts_ten_restricts_the_immediate_appearance_to_appointed_witnesses
    {P : Type}
    (one other : P)
    (appointed saw : P → Prop)
    (witness : saw one)
    (acts : ∀ p, saw p → appointed p)
    (outside : ¬ appointed other) :
    (∃ p, saw p ∧ appointed p) ∧ ¬ saw other := ⟨⟨one,witness,acts _ witness⟩,fun h => outside (acts _ h)⟩

/-- III.55.2, arg. 1. The objector infers from the mandate of witness in Acts 4 that the act of rising should itself have been seen. This follows if witnessing an event always requires seeing the transition. -/
theorem the_value_of_eyewitness_evidence_does_not_specify_whether_the_transition_or_its_result_must_be_seen
    {P : Type}
    (apostle : P)
    (witnesses sawTransition : P → Prop)
    (mandate : witnesses apostle)
    (requirement : ∀ p, witnesses p → sawTransition p) :
    sawTransition apostle := requirement _ mandate

/-- III.55.2, ad 1. Thomas distinguishes seeing the transition from later seeing alive the very one already known to have died. That conjunction yields the evidence at issue even when prior angelic testimony was how the disciple first heard. -/
theorem observing_the_living_subject_previously_known_dead_gives_eyewitness_evidence_for_a_transition_one_did_not_see
    {P : Type}
    (disciple : P)
    (knewDeath sawAlive sawTransition hasEvidence : P → Prop)
    (earlier : knewDeath disciple)
    (later : sawAlive disciple)
    (reading : ∀ p, knewDeath p → sawAlive p → hasEvidence p)
    (absent : ¬ sawTransition disciple) :
    hasEvidence disciple ∧ ¬ (∀ p, hasEvidence p → sawTransition p) := by
  have evidence := reading _ earlier later
  exact ⟨evidence,fun all => absent (all _ evidence)⟩

/-- III.55.2, arg. 2. Acts 1 reports that the disciples saw Christ taken up. If every event necessary to their faith had the same visible beginning and end, it could justify the objection’s transfer. -/
theorem seeing_the_ascension_would_require_seeing_the_resurrection_only_on_equal_terms_of_visibility
    {E : Type}
    (ascension rising : E)
    (seen : E → Prop)
    (alike : E → E → Prop)
    (acts : seen ascension)
    (comparison : alike ascension rising)
    (transfer : ∀ a b, alike a b → seen a → seen b) :
    seen rising := transfer _ _ comparison acts

/-- III.55.2, ad 2. Aquinas treats the Ascension’s point of departure as accessible to sight and its celestial terminus as beyond it. The comparison with resurrection therefore cannot transfer visibility of both termini from Acts. -/
theorem seeing_the_departure_from_earth_does_not_mean_seeing_the_arrival_in_heaven
    {E : Type}
    (ascension : E)
    (sawStart sawEnd : E → Prop)
    (acts : sawStart ascension)
    (limit : ¬ sawEnd ascension) :
    sawStart ascension ∧ ¬ (∀ e, sawStart e → sawEnd e) := ⟨acts,fun all => limit (all _ acts)⟩

/-- III.55.2, arg. 3. The disciples see Lazarus’s return. Inferring from a visible figure to the same mode of visibility of Christ’s rising requires an extra principle of correspondence. -/
theorem a_visible_figure_would_require_visible_fulfillment_if_every_feature_transferred
    {E : Type}
    (lazarus christ : E)
    (visible : E → Prop)
    (figures : E → E → Prop)
    (sign : figures lazarus christ)
    (observed : visible lazarus)
    (transfer : ∀ a b, figures a b → visible a → visible b) :
    visible christ := transfer _ _ sign observed

/-- III.55.2, ad 3. Aquinas recalls III.53.3. Lazarus returned to life still subject to death. Christ’s definitive resurrection has a different terminus. That difference defeats the premise that both events returned their subjects to the same condition. -/
theorem lazaruss_return_to_familiar_mortal_life_does_not_furnish_the_same_exemplar_of_visibility
    {P : Type}
    (lazarus christ : P)
    (returns diesAgain definitive : P → Prop)
    (gospel : returns lazarus)
    (laterDeath : diesAgain lazarus)
    (finish : ∀ p, definitive p → ¬ diesAgain p)
    (rising : definitive christ) :
    (returns lazarus ∧ ¬ definitive lazarus) ∧ definitive christ := Aquinas.Tertia.an_earlier_return_to_mortal_life_does_not_defeat_priority_in_immortal_resurrection P lazarus christ returns diesAgain definitive gospel laterDeath finish rising

/-- III.55.2, s. c.. Mark 16 distinguishes appearing to Mary from rising. The angel’s announcement places the event before her knowledge of it. Her receiving the first appearance is therefore compatible with her absence from the transition. -/
theorem the_first_appearance_to_mary_is_distinct_from_her_having_observed_the_resurrection_itself
    {P : Type}
    (mary : P)
    (firstAppearance sawTransition : P → Prop)
    (mark : firstAppearance mary)
    (announcement : ¬ sawTransition mary) :
    firstAppearance mary ∧ ¬ (∀ p, firstAppearance p → sawTransition p) := ⟨mark,fun all => announcement (all _ mark)⟩

/-- III.55.3, arg. 1. The objection cites the disciples’ joy on seeing Christ and invokes confirmation and consolation. Its conclusion assumes both ends always increase with duration of presence. -/
theorem continuous_companionship_follows_if_maximal_amount_of_presence_always_best_serves_both_ends
    {M : Type}
    (continual : M)
    (mostConsoling mostConfirming fitting : M → Prop)
    (comfort : mostConsoling continual)
    (assurance : mostConfirming continual)
    (standard : ∀ m, mostConsoling m → mostConfirming m → fitting m) :
    fitting continual := standard _ comfort assurance

/-- III.55.3, ad 1. Aquinas thinks familiar appearances assure the disciples and that constant presence could suggest mere resumption of ordinary mortal life. This gives a mode that provides evidence without the supposed necessity of uninterrupted presence. -/
theorem frequent_manifestation_can_give_confirmation_without_continual_companionship
    {M : Type}
    (repeated : M)
    (confirms continual : M → Prop)
    (evidence : confirms repeated)
    (intervals : ¬ continual repeated) :
    ¬ (∀ m, confirms m → continual m) := fun all => intervals (all _ evidence)

/-- III.55.3, arg. 2. The objection gives Acts’ forty-day interval and assumes nowhere else was comparably fitting. Only with such a locative exclusivity could one infer an uninterrupted stay with the group. -/
theorem the_location_of_the_assembled_disciples_would_be_required_if_it_were_the_only_fitting_location
    {L : Type}
    (actual gathering : L)
    (fitting : L → Prop)
    (choice : fitting actual)
    (uniqueness : ∀ l, fitting l → l = gathering) :
    actual = gathering := uniqueness _ choice

/-- III.55.3, ad 2. The reply states that Scripture gives no itinerary for the intervals. If two different locations satisfy every reported constraint, those reports alone cannot uniquely determine which location was occupied. The model supplies no new historical location. -/
theorem the_absence_of_a_report_leaves_the_intervening_location_underdetermined
    {L : Type}
    (a b : L)
    (consistent : L → Prop)
    (first : consistent a)
    (other : consistent b)
    (difference : a ≠ b) :
    ¬ (∀ x y, consistent x → consistent y → x = y) := fun only => difference (only _ _ first other)

/-- III.55.3, arg. 3. The objection draws on Augustine’s five appearances on the first day. Turning the first-day count into a daily norm requires an inference from initial instruction to every later stage. -/
theorem the_first_days_frequency_would_extend_to_every_day_only_under_a_uniformity_rule
    {T : Type}
    (first later : T)
    (count : T → Nat)
    (augustine : count first = 5)
    (uniform : count later = count first) :
    count later = 5 := uniform.trans augustine

/-- III.55.3, ad 3. Augustine lists ten Gospel appearances, five initially and five later. Aquinas mentions other testimony and John’s warning that the narrative is selective. A reported event outside a particular list prevents that list from defining the total. -/
theorem an_incomplete_list_of_appearances_does_not_give_the_number_of_all_appearances
    {E : Type}
    (event : E)
    (occurred listed : E → Prop)
    (further : occurred event)
    (selective : ¬ listed event) :
    ¬ (∀ e, occurred e → listed e) := fun all => selective (all _ further)

/-- III.55.3, arg. 4. Matthew 26 names a future meeting in Galilee, whereas John reports Jerusalem appearances. The tension requires reading the promise as excluding an earlier meeting elsewhere. -/
theorem an_earlier_jerusalem_appearance_would_breach_the_galilee_promise_if_it_were_a_promise_of_first_location
    {L : Type}
    (first jerusalem galilee : L)
    (john : first = jerusalem)
    (places : jerusalem ≠ galilee) :
    first ≠ galilee := fun same => places (john.symm.trans same)

/-- III.55.3, ad 4. Aquinas offers differences in time, audience and type of manifestation, as well as a spiritual reading in Augustine. The chronological resolution only needs a promise of a Galilee appearance, without specifying that it is the earliest. -/
theorem a_promised_meeting_in_galilee_can_follow_an_earlier_meeting_in_jerusalem
    {T L : Type}
    (early later : T)
    (jerusalem galilee : L)
    (location : T → L)
    (first : location early = jerusalem)
    (second : location later = galilee)
    (locations : jerusalem ≠ galilee) :
    (∃ t, location t = galilee) ∧ early ≠ later := ⟨⟨later,second⟩,fun same => locations (first.symm.trans ((congrArg location same).trans second))⟩

/-- III.55.3, s. c.. The article reads John’s account of another appearance after eight days as indicating interrupted companionship. The inference needs that narrative reading. Merely listing two dates does not by itself rule out intervening presence. -/
theorem an_interval_without_companionship_would_exclude_continuous_companionship
    {T : Type}
    (interval : T)
    (accompanies : T → Prop)
    (reading : ¬ accompanies interval) :
    ¬ (∀ t, accompanies t) := fun all => reading (all _)

end Aquinas.ChosenWitnessesAndTheOrderOfTheirEvidence
