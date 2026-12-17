import Scholasticism.Aquinas.TheSevenPetitionsAndLukesShorterFormDisputed

namespace Aquinas.WhoCanPetitionAndWhatTheSaintsCanAskDisputed

/-- II-II.83.10, arg. 1. The objector notes that the Son and the Spirit receive. Assigning prayer to the divine persons on that basis requires every mode of reception to entail petition. -/
theorem the_objection_from_divine_reception_needs_receiving_to_entail_praying_under_the_same_description
    {P : Type}
    (receives prays : P → Prop)
    (son spirit : P)
    (first : receives son)
    (second : receives spirit)
    (transfer : ∀ p, receives p → prays p) :
    prays son ∧ prays spirit := ⟨transfer son first, transfer spirit second⟩

/-- II-II.83.10, arg. 2. The objection classifies angels as intellectual and takes rational in a narrower sense. Their worship counters that narrow predicate as a necessary mark. -/
theorem the_angels_in_the_psalm_challenge_an_exclusively_discursive_sense_of_rational
    {P : Type}
    (prays discursiveCreature : P → Prop)
    (angel : P)
    (psalm : prays angel)
    (narrowSense : ¬ discursiveCreature angel) :
    ¬ (∀ p, prays p → discursiveCreature p) := fun h => narrowSense (h angel psalm)

/-- II-II.83.10, arg. 3. The objection reads the calling ravens as an instance of prayer. The step from scriptural description to a rational petition requires a univocal reading. -/
theorem the_psalms_ravens_would_be_strict_petitioners_only_if_every_invocation_in_its_language_were_strict_prayer
    {P : Type}
    (describedAsCalling strictPetitioner rational : P → Prop)
    (raven : P)
    (psalm : describedAsCalling raven)
    (univocalReading : ∀ p, describedAsCalling p → strictPetitioner p)
    (animal : ¬ rational raven) :
    strictPetitioner raven ∧ ¬ rational raven := ⟨univocalReading raven psalm, animal⟩

/-- II-II.83.10, s. c.. The contrary appeals to the already established intellectual character of prayer. The necessary faculty is rationality in the relevant inclusive sense. -/
theorem the_assignment_of_prayer_to_reason_requires_a_rational_agent_for_a_strict_act_of_prayer
    {P : Type}
    (makesPetition exercisesReason rational : P → Prop)
    (orderOfReason : ∀ p, makesPetition p → exercisesReason p)
    (power : ∀ p, exercisesReason p → rational p) :
    ∀ p, makesPetition p → rational p := fun p h => power p (orderOfReason p h)

/-- II-II.83.10, ad 1. The reply supplies two distinct modes of attribution. The Son asks according to his humanity, and the Spirit is said to ask by causing the faithful to ask. -/
theorem the_sons_asking_in_john_can_be_attributed_to_the_assumed_nature_while_the_spirits_intercession_is_causal
    {N P : Type}
    (asksAccordingTo : P → N → Prop)
    (causesToAsk : P → P → Prop)
    (humanity divinity : N)
    (son spirit faithful : P)
    (human : asksAccordingTo son humanity)
    (divine : ¬ asksAccordingTo son divinity)
    (inspiration : causesToAsk spirit faithful) :
    (∃ n, asksAccordingTo son n ∧ n ≠ divinity) ∧ causesToAsk spirit faithful := ⟨⟨humanity, human, fun h => divine (h ▸ human)⟩, inspiration⟩

/-- II-II.83.10, ad 2. The reply distinguishes a broad intellectual capacity and the narrower discursive mode. Under the former angels may be included in rational creatures. -/
theorem an_angel_can_fall_under_the_inclusive_sense_of_rational_without_discursive_inference
    {P : Type}
    (intellectual rationalBroad discursive : P → Prop)
    (angel : P)
    (nature : intellectual angel)
    (inclusion : ∀ p, intellectual p → rationalBroad p)
    (mode : ¬ discursive angel) :
    rationalBroad angel ∧ ¬ discursive angel := ⟨inclusion angel nature, mode⟩

/-- II-II.83.10, ad 3. Aquinas interprets the cry of the young ravens through natural desire for good. That reading does not give them the deliberative act required for strict prayer. -/
theorem the_ravens_natural_desire_can_ground_the_figurative_call_without_a_deliberate_request
    {P : Type}
    (naturalDesire saidToCall deliberates makesStrictPrayer : P → Prop)
    (raven : P)
    (appetite : naturalDesire raven)
    (figure : ∀ p, naturalDesire p → saidToCall p)
    (reason : ∀ p, makesStrictPrayer p → deliberates p)
    (nature : ¬ deliberates raven) :
    saidToCall raven ∧ ¬ makesStrictPrayer raven := ⟨figure raven appetite, fun h => nature (reason raven h)⟩

/-- II-II.83.11, arg. 1. The objection holds that the saints no longer merit for themselves. It excludes intercession only if praying for another requires a new merit for oneself. -/
theorem the_objection_from_the_saints_reaching_their_end_assumes_intercession_requires_new_personal_merit
    {P : Type}
    (canMeritForSelf mayIntercede : P → Prop)
    (saint : P)
    (atEnd : ¬ canMeritForSelf saint)
    (transfer : ∀ p, mayIntercede p → canMeritForSelf p) :
    ¬ mayIntercede saint := fun h => atEnd (transfer saint h)

/-- II-II.83.11, arg. 2. The objection combines conformity to the divine will and infallible fulfillment. The conclusion that prayer is idle adds a rule excluding a prayer from the means to an ordained effect. -/
theorem the_futility_objection_requires_an_ordained_effect_to_exclude_an_ordained_prayer
    {G : Type}
    (willedByGod petitionCanServe : G → Prop)
    (good : G)
    (conformity : willedByGod good)
    (assumedIndependence : ∀ g, willedByGod g → ¬ petitionCanServe g) :
    ¬ petitionCanServe good := assumedIndependence good conformity

/-- II-II.83.11, arg. 3. The objection compares the two states through inability to sin. It needs that one common feature to determine their status as intercessors. -/
theorem the_comparison_with_purgatory_treats_impeccability_as_sufficient_to_identify_the_two_states
    {P : Type}
    (impeccable intercedes : P → Prop)
    (blessed undergoingPurgation : P)
    (first : impeccable blessed)
    (second : impeccable undergoingPurgation)
    (assumption : ∀ p q, impeccable p → impeccable q → (intercedes p ↔ intercedes q))
    (receivingHelp : ¬ intercedes undergoingPurgation) :
    ¬ intercedes blessed := fun h => receivingHelp ((assumption blessed undergoingPurgation first second).mp h)

/-- II-II.83.11, arg. 4. The objector ranks saints by the efficacy of their prayer. Restricting intercession to the highest needs the added rule that every legitimate addressee has maximal rank. -/
theorem a_ranking_of_intercessors_excludes_petitions_to_a_lesser_saint_only_under_a_maximizing_requirement
    {P : Type}
    (hasMaximalRank permittedAddressee : P → Prop)
    (lesserSaint : P)
    (rank : ¬ hasMaximalRank lesserSaint)
    (maximization : ∀ p, permittedAddressee p → hasMaximalRank p) :
    ¬ permittedAddressee lesserSaint := fun h => rank (maximization lesserSaint h)

/-- II-II.83.11, arg. 5. The objector distinguishes the separated soul from the whole Peter. Concluding that the usual name cannot be employed requires a strict identity condition for its liturgical use. -/
theorem the_objection_about_peters_name_requires_a_name_to_refer_only_under_the_description_of_the_present_agent
    {P : Type}
    (calledPeterInPrayer : P → Prop)
    (separatedSoul wholePerson : P)
    (distinction : separatedSoul ≠ wholePerson)
    (namingRule : ∀ p, calledPeterInPrayer p → p = wholePerson) :
    ¬ calledPeterInPrayer separatedSoul := fun h => distinction (namingRule separatedSoul h)

/-- II-II.83.11, s. c.. Aquinas cites 2 Maccabees 15 on Jeremiah’s prayer for the people and holy city. The named case supplies an instance of the cited intercession. -/
theorem the_passage_in_second_maccabees_identifies_jeremiah_as_one_praying_for_the_people
    {P : Type}
    (isProphet praysForPeople : P → Prop)
    (jeremiah : P)
    (prophet : isProphet jeremiah)
    (maccabees : praysForPeople jeremiah) :
    ∃ p, isProphet p ∧ praysForPeople p := ⟨jeremiah, prophet, maccabees⟩

/-- II-II.83.11, ad 1. Aquinas identifies bodily glory as still awaited, and consummated beatitude as lacking to pilgrims. These give distinguishable objects for prayer within the reply. -/
theorem the_saints_can_have_a_remaining_object_of_petition_while_already_enjoying_beatitude
    {P G : Type}
    (awaits : P → G → Prop)
    (saint pilgrim : P)
    (bodilyGlory consummation : G)
    (resurrection : awaits saint bodilyGlory)
    (wayfarer : awaits pilgrim consummation) :
    (∃ g, awaits saint g) ∧ (∃ g, awaits pilgrim g) := ⟨⟨bodilyGlory, resurrection⟩, ⟨consummation, wayfarer⟩⟩

/-- II-II.83.11, ad 2. Aquinas applies the account of providence given earlier in this question. The saints ask for what they take to be ordained to occur through their prayers. -/
theorem the_saints_prayer_can_be_one_of_the_means_through_which_an_unchanged_divine_will_is_fulfilled
    {C G D : Type}
    (arranges : D → C → G → Prop)
    (occurs : C → Prop)
    (obtained : G → Prop)
    (before after : D)
    (intercession : C)
    (gift : G)
    (plan : arranges before intercession gift)
    (unchanged : before = after)
    (prayer : occurs intercession)
    (causal : ∀ d c g, arranges d c g → occurs c → obtained g) :
    arranges after intercession gift ∧ obtained gift := Aquinas.PetitionAndPrayer.a_stable_providential_order_can_include_petition_among_its_causes arranges occurs obtained before after intercession gift plan unchanged prayer causal

/-- II-II.83.11, ad 3. Aquinas distinguishes the aspect under which those in purgatory are superior from the aspect under which they need the prayers of others. -/
theorem superiority_in_impeccability_and_need_of_assistance_can_belong_to_the_same_person_under_different_respects
    {P : Type}
    (impeccable undergoingPurification needsPrayers : P → Prop)
    (person : P)
    (security : impeccable person)
    (suffering : undergoingPurification person)
    (support : ∀ p, undergoingPurification p → needsPrayers p) :
    impeccable person ∧ needsPrayers person := ⟨security, support person suffering⟩

/-- II-II.83.11, ad 4. Aquinas offers two explanations for cases in which the invocation of a lesser saint is more effective. A difference tied to the petitioner’s devotion is enough to defeat an invariant ranking. -/
theorem the_devotion_of_the_person_asking_can_prevent_a_ranking_by_saintly_rank_alone
    {P : Type}
    (saintlyRank efficacyOfInvocation : P → Nat)
    (lesser greater : P)
    (rank : saintlyRank lesser < saintlyRank greater)
    (reversed : efficacyOfInvocation greater < efficacyOfInvocation lesser) :
    ¬ (∀ p q, saintlyRank p < saintlyRank q → efficacyOfInvocation p < efficacyOfInvocation q) := fun h => (Nat.lt_asymm reversed) (h lesser greater rank)

/-- II-II.83.11, ad 5. The reply appeals to familiar names from earthly life and to the resurrection faith expressed by naming Abraham. The name can preserve both connections in invocation. -/
theorem the_same_known_name_can_recall_the_living_person_and_express_hope_for_the_resurrection
    {N P : Type}
    (knownNameOf usedToInvoke anticipatesResurrectionOf : N → P → Prop)
    (nameOfPeter : N)
    (peter : P)
    (familiar : knownNameOf nameOfPeter peter)
    (practice : usedToInvoke nameOfPeter peter)
    (faith : anticipatesResurrectionOf nameOfPeter peter) :
    ∃ n, knownNameOf n peter ∧ usedToInvoke n peter ∧ anticipatesResurrectionOf n peter := ⟨nameOfPeter, familiar, practice, faith⟩

end Aquinas.WhoCanPetitionAndWhatTheSaintsCanAskDisputed
