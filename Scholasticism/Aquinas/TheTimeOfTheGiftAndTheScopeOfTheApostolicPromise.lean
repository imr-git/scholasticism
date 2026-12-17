import Scholasticism.Aquinas.TheGiftWrittenOnTheHeartAndTheLetterOfTheGospel

namespace Aquinas.TheTimeOfTheGiftAndTheScopeOfTheApostolicPromise

/-- I-II.106.3, arg. 1. The objection adds a temporal premise to the impartiality and universal need asserted in Romans 2 and 3. -/
theorem universal_need_and_impartiality_imply_immediate_promulgation_only_if_every_need_must_receive_the_same_help_at_its_first_moment
    {P T : Type}
    (earlier later : P)
    (first : T)
    (needs : P → Prop)
    (mustReceive : P → T → Prop)
    (romans : needs earlier ∧ needs later)
    (temporal : ∀ p, needs p → mustReceive p first) :
    mustReceive earlier first ∧ mustReceive later first := ⟨temporal earlier romans.1,temporal later romans.2⟩

/-- I-II.106.3, ad 1. Aquinas distinguishes mercy giving an unowed gift and justice in its absence, appealing to the fall. The inference concerns a debt of strict justice rather than a complete account of election. -/
theorem a_gratuitous_restoration_to_one_and_the_absence_of_an_entitlement_in_another_do_not_imply_an_infringement_of_what_was_owed
    {P : Type}
    (recipient other : P)
    (fallen restored owedRestoration deniedWhatIsDue : P → Prop)
    (standing : fallen recipient ∧ fallen other)
    (grace : restored recipient)
    (gratuitous : ∀ p, fallen p → ¬ owedRestoration p)
    (justice : ∀ p, deniedWhatIsDue p → owedRestoration p) :
    (restored recipient ∧ ¬ owedRestoration recipient) ∧ ¬ deniedWhatIsDue other := ⟨⟨grace,gratuitous recipient standing.1⟩,fun h => gratuitous other standing.2 (justice other h)⟩

/-- I-II.106.3, arg. 2. Matthew 28, Mark 16 and First Timothy 2 are cited for a universal mission. The objector proposes to treat a difference of historical periods like a difference of places. -/
theorem a_commission_to_every_place_does_not_range_over_every_time_without_a_rule_linking_the_two_quantifiers
    {P T : Type}
    (now earlier : T)
    (initialPlace : P)
    (proclaimed : P → T → Prop)
    (commission : ∀ p, proclaimed p now)
    (parity : ∀ p t, proclaimed p now → proclaimed p t) :
    proclaimed initialPlace earlier := parity initialPlace earlier (commission initialPlace)

/-- I-II.106.3, ad 2. Aquinas distinguishes geographic universality from succession in the common human state and refers to his treatment of earlier believers in article 1. -/
theorem the_mission_can_reach_every_place_in_a_later_period_and_an_earlier_believer_can_belong_to_the_covenant_without_an_earlier_universal_promulgation
    {P N : Type}
    (prophet : P)
    (village : N)
    (prior receivesSpirit explicitFaith implicitFaith member : P → Prop)
    (missionNow missionThen : N → Prop)
    (history : prior prophet)
    (grace : receivesSpirit prophet)
    (mediation : ∀ p, receivesSpirit p → explicitFaith p ∨ implicitFaith p)
    (participation : ∀ p, explicitFaith p ∨ implicitFaith p → member p)
    (hidden : ¬ explicitFaith prophet)
    (allNations : ∀ n, missionNow n)
    (earlierScope : ¬ missionThen village) :
    (prior prophet ∧ member prophet) ∧ (missionNow village ∧ ¬ missionThen village) ∧ ¬ (∀ n, missionNow n → missionThen n) := by
  have earlier := Aquinas.TheGiftWrittenOnTheHeartAndTheLetterOfTheGospel.an_earlier_recipient_of_grace_can_belong_to_the_new_covenant_through_implicit_faith_before_its_historical_promulgation prophet prior receivesSpirit explicitFaith implicitFaith member history grace mediation participation hidden
  exact ⟨⟨earlier.1.1,earlier.1.2.2⟩,⟨allNations village,earlierScope⟩,fun all => earlierScope (all village (allNations village))⟩

/-- I-II.106.3, arg. 3. Genesis 1 supplies the original provision of material goods. The greater value of spiritual salvation would fix its public provision at the same time only with the objection’s transfer principle. -/
theorem the_order_from_bodily_to_spiritual_provision_requires_a_transfer_from_greater_value_to_identical_timing
    {G : Type}
    (life salvation : G)
    (providedFromStart : G → Prop)
    (worthMore : G → G → Prop)
    (genesis : providedFromStart life)
    (comparison : worthMore salvation life)
    (transfer : ∀ x y, worthMore x y → providedFromStart y → providedFromStart x) :
    providedFromStart salvation := transfer salvation life comparison genesis

/-- I-II.106.3, ad 3. The reply distinguishes what is necessary for continuing human nature and the gift ordered to supernatural salvation. This prevents a simple inference from natural provision to identical possession of grace. -/
theorem nature_can_survive_a_fault_even_when_the_grace_to_which_the_spiritual_good_belongs_has_been_lost
    {P : Type}
    (fallen : P)
    (retainsNature retainsGrace needsNaturalSupport needsRestoration : P → Prop)
    (loss : retainsNature fallen ∧ ¬ retainsGrace fallen)
    (provision : ∀ p, retainsNature p → needsNaturalSupport p)
    (remedy : ∀ p, ¬ retainsGrace p → needsRestoration p) :
    (needsNaturalSupport fallen ∧ needsRestoration fallen) ∧ ¬ (∀ p, retainsNature p → retainsGrace p) := ⟨⟨provision fallen loss.1,remedy fallen loss.2⟩,fun all => loss.2 (all fallen loss.1)⟩

/-- I-II.106.3, s. c.. The contrary draws an analogy from First Corinthians 15:46, where the surrounding subject is the risen body. The application to law is a further classificatory step. -/
theorem the_pauline_order_of_what_is_natural_and_spiritual_reaches_the_new_law_only_under_its_classification_as_spiritual
    {L : Type}
    (gospel : L)
    (spiritual firstGiven : L → Prop)
    (classification : spiritual gospel)
    (temporalReading : ∀ x, spiritual x → ¬ firstGiven x) :
    ¬ firstGiven gospel := temporalReading gospel classification

/-- I-II.106.3, co.. John 7 and Romans 8 concern redemption and the abundance of the Spirit; Galatians 3 gives the pedagogue analogy; Romans 5 the recognition of weakness. The last is proved through the earlier account of preparation. -/
theorem redemption_maturation_and_learned_need_supply_distinct_aspects_of_the_order_in_which_the_law_of_grace_is_given
    {P T : Type}
    (people : P)
    (giftTime : T)
    (experiences recognizes disposed : P → Prop)
    (abundant redemptionComplete pedagogyPrecedes : T → Prop)
    (experience : experiences people)
    (recognition : ∀ p, experiences p → recognizes p)
    (preparation : ∀ p, recognizes p → disposed p)
    (gift : abundant giftTime)
    (john : ∀ t, abundant t → redemptionComplete t)
    (maturity : ∀ t, abundant t → pedagogyPrecedes t) :
    disposed people ∧ (redemptionComplete giftTime ∧ pedagogyPrecedes giftTime) := by
  have ready := Aquinas.MoralNewLaw.the_earlier_law_prepares_recognition_of_the_need_for_grace experiences recognizes disposed people experience recognition preparation
  exact ⟨ready,john giftTime gift,maturity giftTime gift⟩

/-- I-II.106.4, arg. 1. First Corinthians 13 contrasts partial knowledge with a coming perfection. The objection assumes this perfection is a new dispensation in the present life. -/
theorem pauls_promise_that_the_partial_will_pass_implies_a_successor_during_history_only_if_the_perfect_state_is_itself_historical
    {S : Type}
    (current perfect : S)
    (incomplete perfected duringHistory : S → Prop)
    (supersedes : S → S → Prop)
    (present : incomplete current)
    (future : perfected perfect)
    (paul : ∀ x y, incomplete x → perfected y → supersedes y x)
    (location : duringHistory perfect) :
    ∃ s, supersedes s current ∧ duringHistory s := ⟨perfect,paul current perfect present future,location⟩

/-- I-II.106.4, ad 1. Aquinas appeals to Dionysius and the mirror/face-to-face comparison of 1 Corinthians 13. The distinction concerns the realm in which the successor is realized. -/
theorem the_perfect_state_that_removes_the_mirror_of_faith_is_the_heavenly_homeland_and_so_is_not_a_third_earthly_dispensation
    {S : Type}
    (homeland : S)
    (faceToFace duringHistory surpassesFaith : S → Prop)
    (vision : faceToFace homeland)
    (comparison : ∀ s, faceToFace s → surpassesFaith s)
    (consummation : ∀ s, faceToFace s → ¬ duringHistory s) :
    (surpassesFaith homeland ∧ ¬ duringHistory homeland) ∧ ¬ (∀ s, surpassesFaith s → duringHistory s) := by
  have endState := comparison homeland vision
  have n := consummation homeland vision
  exact ⟨⟨endState,n⟩,fun all => n (all homeland endState)⟩

/-- I-II.106.4, arg. 2. John 16:13 promises teaching of all truth. The objection assumes an unrestricted domain and takes present ignorance as evidence that the promise remains outstanding. -/
theorem the_promise_of_all_truth_would_entail_a_future_dispensation_only_if_fulfillment_required_knowledge_of_every_future_event
    {F : Type}
    (date : F)
    (known : F → Prop)
    (fulfilled : Prop)
    (unknown : ¬ known date)
    (unrestricted : fulfilled → (∀ f, known f)) :
    ¬ fulfilled := fun h => unknown (unrestricted h date)

/-- I-II.106.4, ad 2. Acts 1:5–8 promises the Spirit soon and reserves the times to the Father. Acts 2 narrates fulfillment. The scope of instruction concerns faith and action necessary to salvation. -/
theorem the_spirits_teaching_about_salvation_can_be_complete_while_the_times_reserved_in_acts_one_remain_unknown
    {F : Type}
    (day : F)
    (necessary taught known : F → Prop)
    (promisedGiftGiven : Prop)
    (pentecost : promisedGiftGiven)
    (john : ∀ f, necessary f → taught f)
    (testimony : ∀ f, taught f → known f)
    (times : ¬ known day) :
    (promisedGiftGiven ∧ (∀ f, necessary f → known f)) ∧ ¬ necessary day ∧ ¬ (∀ f, known f) := by
  have rangeOfTeaching := fun f (h : necessary f) => testimony f (john f h)
  exact ⟨⟨pentecost,rangeOfTeaching⟩,fun h => times (rangeOfTeaching day h),fun all => times (all day)⟩

/-- I-II.106.4, ad 2. The Summa extends its nonreception statement to both groups. In On Fasting 1 and 8 Tertullian defends the New Prophecy and uses Acts 10 for a bestowal of the Spirit. This limits an inference about uniform rejection of the Acts material; it does not decide a whole group’s canon. -/
theorem a_new_prophecy_advocate_can_appeal_to_the_spirit_given_to_cornelius_without_postponing_every_reception_of_the_spirit_to_a_later_teacher
    {P : Type}
    (tertullian : P)
    (defendsNewProphecy usesActsOnCornelius refusesEveryActsWitness : P → Prop)
    (opening : defendsNewProphecy tertullian)
    (cornelius : usesActsOnCornelius tertullian)
    (meaning : ∀ p, refusesEveryActsWitness p → ¬ usesActsOnCornelius p) :
    (defendsNewProphecy tertullian ∧ ¬ refusesEveryActsWitness tertullian) ∧ ¬ (∀ p, defendsNewProphecy p → refusesEveryActsWitness p) := by
  have n := fun (h : refusesEveryActsWitness tertullian) => meaning tertullian h cornelius
  exact ⟨⟨opening,n⟩,fun all => n (all tertullian opening)⟩

/-- I-II.106.4, arg. 3. The objection allocates the early law to the Father and the Gospel to the Son, then posits a separate law of the Spirit. Its inference requires an injective allocation from persons to laws. -/
theorem the_distinction_of_three_divine_persons_yields_three_laws_only_if_each_person_has_an_exclusively_own_legal_dispensation
    {P L : Type}
    (father son spirit : P)
    (lawOf : P → L)
    (persons : spirit ≠ father ∧ spirit ≠ son)
    (allocation : ∀ x y, lawOf x = lawOf y → x = y) :
    lawOf spirit ≠ lawOf father ∧ lawOf spirit ≠ lawOf son := ⟨fun h => persons.1 (allocation spirit father h),fun h => persons.2 (allocation spirit son h)⟩

/-- I-II.106.4, ad 3. John 5:46 places Christ in the earlier scriptural witness; Romans 8:2 names the Spirit of life in Christ. A dispensation may thus stand in relation to more than one Person. -/
theorem moses_writing_about_christ_and_the_pauline_law_of_the_spirit_exclude_an_exclusive_assignment_of_a_dispensation_to_each_divine_person
    {P L : Type}
    (son spirit : P)
    (earlier gospel : L)
    (bearsWitnessTo : L → P → Prop)
    (john : bearsWitnessTo earlier son)
    (romans : bearsWitnessTo gospel son ∧ bearsWitnessTo gospel spirit)
    (persons : son ≠ spirit) :
    (bearsWitnessTo earlier son ∧ bearsWitnessTo gospel spirit) ∧ ¬ (∀ l x y, bearsWitnessTo l x → bearsWitnessTo l y → x = y) := ⟨⟨john,romans.2⟩,fun all => persons (all gospel son spirit romans.1 romans.2)⟩

/-- I-II.106.4, arg. 4. Matthew 24:14 links universal proclamation and the end. The objection assumes that the completed proclamation and the relevant end have already been identified in the same senses. -/
theorem the_delay_of_the_end_after_wide_preaching_challenges_identity_with_the_kingdom_gospel_only_on_an_unqualified_fulfillment_reading
    {G : Type}
    (gospel : G)
    (universallyPreached kingdomGospel : G → Prop)
    (lastEnd : Prop)
    (history : universallyPreached gospel)
    (prophecy : ∀ g, kingdomGospel g → universallyPreached g → lastEnd)
    (interval : ¬ lastEnd) :
    ¬ kingdomGospel gospel := fun h => interval (prophecy gospel h history)

/-- I-II.106.4, ad 4. Chrysostom’s account is related to the fall of Jerusalem. Augustine writes to Hesychius of peoples in his own time to whom the Gospel had not yet reached. Aquinas distinguishes dissemination of news from establishment of the Church in each people. -/
theorem knowledge_of_the_proclamation_and_the_establishment_of_a_church_in_each_nation_are_two_different_universal_conditions
    {N : Type}
    (distant : N)
    (news localChurch : N → Prop)
    (jerusalemEnded finalEnd : Prop)
    (widespread : ∀ n, news n)
    (witness : ¬ localChurch distant)
    (oneEnd : jerusalemEnded)
    (awaiting : ¬ finalEnd) :
    ((∀ n, news n) ∧ ¬ (∀ n, localChurch n)) ∧ (jerusalemEnded ∧ ¬ finalEnd) ∧ ¬ (∀ n, news n → localChurch n) := ⟨⟨widespread,fun all => witness (all distant)⟩,⟨oneEnd,awaiting⟩,fun all => witness (all distant (widespread distant))⟩

/-- I-II.106.4, s. c.. Matthew 24:34 is interpreted as a spiritual generation. Chrysostom distinguishes survival of that generation from the destruction of Jerusalem or a limited human lifetime. -/
theorem chrysostoms_reading_of_generation_as_the_faithful_makes_a_promise_about_continuity_of_faith_compatible_with_the_death_of_an_individual_generation
    {T : Type}
    (earlier later : T)
    (believers contemporaries : T → Prop)
    (promise : ∀ t, believers t)
    (generations : contemporaries earlier ∧ ¬ contemporaries later) :
    (believers earlier ∧ believers later ∧ ¬ contemporaries later) ∧ ¬ (∀ t, believers t → contemporaries t) := ⟨⟨promise earlier,promise later,generations.2⟩,fun all => generations.2 (all later (promise later))⟩

/-- I-II.106.4, co.. Hebrews 10 supplies the new and living way. The argument distinguishes the absence of any closer law of this life from real variations in the degree of grace under a single law. -/
theorem the_immediate_way_to_the_final_end_and_the_different_degrees_of_participating_in_it_answer_two_meanings_of_a_successor_state
    {S L D : Type}
    (first later : S)
    (gospel : L)
    (lawOf : S → L)
    (degree : S → D)
    (immediate : L → Prop)
    (closer : L → L → Prop)
    (lawFirst : lawOf first = gospel)
    (lawLater : lawOf later = gospel)
    (measure : degree first ≠ degree later)
    (hebrews : immediate gospel)
    (nearness : ∀ l x, immediate l → ¬ closer x l) :
    ¬ (∀ x y, degree x ≠ degree y → lawOf x ≠ lawOf y) ∧ ¬ (∃ x, closer x gospel) := by
  have varied := Aquinas.MoralNewLaw.variation_in_participation_does_not_imply_a_successor_law lawOf degree first later (lawFirst.trans lawLater.symm) measure
  exact ⟨varied,fun ⟨x,h⟩ => nearness gospel x hebrews h⟩

end Aquinas.TheTimeOfTheGiftAndTheScopeOfTheApostolicPromise
