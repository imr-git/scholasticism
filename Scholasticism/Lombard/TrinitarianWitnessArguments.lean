import Scholasticism.Lombard.EndsOfLoveArguments
namespace Lombard

/-- I.2.1 §§1–2. Augustine retracts an overextended condition for knowing truth. -/
theorem ordinary_truth_does_not_require_purity_for_divine_vision {Mind Judgment : Type}
    (impure : Mind)
    (truth : Judgment)
    (knows : Mind → Judgment → Prop)
    (pure contemplates : Mind → Prop)
    (knower : knows impure truth)
    (unclean : ¬ pure impure)
    (vision : ∀ m, contemplates m → pure m) :
    ¬ contemplates impure ∧ ¬ (∀ m t, knows m t → pure m) := by
  exact ⟨fun h => unclean (vision impure h), fun h => unclean (h impure truth knower)⟩

/-- I.2.2 §1. Generation would become reflexive if its personal subjects were identified. -/
theorem begetting_distinguishes_the_two_personal_subjects {Person : Type}
    (father son : Person)
    (begets : Person → Person → Prop)
    (origin : begets father son)
    (irreflexive : ∀ p, ¬ begets p p) :
    father ≠ son := by
  intro identical
  exact irreflexive son (identical ▸ origin)

/-- I.2.2 §1, I.2.3 §3. Membership in the common nature yields pairwise essential sameness. -/
theorem common_nature_excludes_another_divinity_for_any_pair {Person Nature : Type}
    (divine : Person → Prop)
    (nature : Person → Nature)
    (godhead : Nature)
    (unity : ∀ p, divine p → nature p = godhead) :
    ∀ a b, divine a → divine b → nature a = nature b := by
  intro a b ha hb
  exact (unity a ha).trans (unity b hb).symm

/-- I.2.4 §4. For each pair of the named persons, the omitted person defeats exhaustion. -/
theorem a_third_person_excludes_exhaustion_by_any_chosen_pair {Person : Type}
    (father son spirit : Person)
    (divine : Person → Prop)
    (f : divine father)
    (s : divine son)
    (h : divine spirit)
    (fs : father ≠ son)
    (fh : father ≠ spirit)
    (sh : son ≠ spirit) :
    (∃ p, divine p ∧ p ≠ father ∧ p ≠ son) ∧ (∃ p, divine p ∧ p ≠ father ∧ p ≠ spirit) ∧ (∃ p, divine p ∧ p ≠ son ∧ p ≠ spirit) := by
  exact ⟨⟨spirit, h, Ne.symm fh, Ne.symm sh⟩, ⟨son, s, Ne.symm fs, sh⟩, ⟨father, f, fs, fh⟩⟩

/-- I.2.4 §6. Ambrose draws two distinct negative conclusions from recent and alien. -/
theorem neither_a_later_person_nor_an_alien_divinity {Person : Type}
    (p : Person)
    (later recent differentDivinity alien : Person → Prop)
    (noRecent : ¬ recent p)
    (noAlien : ¬ alien p)
    (date : ∀ x, later x → recent x)
    (foreignness : ∀ x, differentDivinity x → alien x) :
    ¬ later p ∧ ¬ differentDivinity p := by
  exact ⟨fun h => noRecent (date p h), fun h => noAlien (foreignness p h)⟩

/-- I.2.4 §8. The Sapiential chronology would produce self-priority if the speaker were a creature. -/
theorem priority_to_every_creature_excludes_being_a_creature {Being : Type}
    (wisdom : Being)
    (creature : Being → Prop)
    (prior : Being → Being → Prop)
    (beforeAll : ∀ x, creature x → prior wisdom x)
    (irreflexive : ∀ x, ¬ prior x x) :
    ¬ creature wisdom := by
  exact fun h => irreflexive wisdom (beforeAll wisdom h)

/-- I.2.5 §3. The personal relation apud and common nature are different predicates. -/
theorem the_words_with_god_and_god_distinguish_person_and_nature {Person Nature : Type}
    (word father : Person)
    (withAnother : Person → Person → Prop)
    (nature : Person → Nature)
    (godhead : Nature)
    (withGod : withAnother word father)
    (withDistinct : ∀ p, ¬ withAnother p p)
    (isGod : nature word = godhead)
    (fatherGod : nature father = godhead) :
    word ≠ father ∧ nature word = nature father := by
  constructor
  · intro heq
    exact withDistinct father (heq ▸ withGod)
  · exact isGod.trans fatherGod.symm

/-- I.2 c.4 §8, SCTA pll1d2c4-d1e3932. Micah joins an origin from Bethlehem to one from days of eternity. -/
theorem a_temporal_birth_and_an_eternal_origin_can_belong_to_the_same_person_in_different_respects {Person Origin : Type}
    (word : Person)
    (fromBethlehem eternalBirth : Origin)
    (belongs : Origin → Person → Prop)
    (temporal : Origin → Prop)
    (birth : belongs fromBethlehem word)
    (generation : belongs eternalBirth word)
    (time : temporal fromBethlehem)
    (eternal : ¬ temporal eternalBirth) :
    ∃ p, belongs fromBethlehem p ∧ belongs eternalBirth p ∧ fromBethlehem ≠ eternalBirth := by
  refine ⟨word, birth, generation, ?_⟩
  intro same
  exact eternal (same ▸ time)

/-- I.2 c.5 §4, SCTA pll1d2c5-d1e3634. Augustine interprets from, through, and in by the three persons and the singular doxology by their one Godhead. -/
theorem distinct_appropriations_do_not_multiply_the_recipient_of_glory {Person Nature : Type}
    (father son spirit : Person)
    (recipient : Nature)
    (nature : Person → Nature)
    (first : nature father = recipient)
    (second : nature son = recipient)
    (third : nature spirit = recipient) :
    nature father = nature son ∧ nature son = nature spirit := by
  exact ⟨first.trans second.symm, second.trans third.symm⟩

/-- I.2 c.4 §5. Lombard reads the Hebrew plural in Genesis as referring to plurality of persons. SCTA pll1d2c4-d1e3726. -/
theorem the_plural_in_genesis_can_be_read_of_persons_while_the_creator_is_one {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (deity : Nature)
    (signified : Person → Prop)
    (fatherRef : signified father)
    (sonRef : signified son)
    (persons : father ≠ son)
    (oneGod : ∀ p, signified p → nature p = deity) :
    (∃ p q, signified p ∧ signified q ∧ p ≠ q) ∧ ¬ (∃ p q, signified p ∧ signified q ∧ nature p ≠ nature q) := by
  refine ⟨⟨father, son, fatherRef, sonRef, persons⟩, ?_⟩
  rintro ⟨p, q, hp, hq, distinct⟩
  exact distinct ((oneGod p hp).trans (oneGod q hq).symm)

/-- I.2. Galatians 4:6 and Romans 8:11 name the Spirit of the Son and the Spirit of him who raised Jesus. SCTA pll1d2c5-d1e3622. SCTA pll1d2c5-d1e3608. -/
theorem the_two_pauline_titles_name_one_spirit_in_relation_to_distinct_persons {Person : Type}
    (father son spirit raiser : Person)
    (begets spiritOf raises : Person → Person → Prop)
    (generation : begets father son)
    (personalOrigin : ∀ p, ¬ begets p p)
    (galatians : spiritOf spirit son)
    (romans : raises raiser son ∧ spiritOf spirit raiser)
    (identification : raiser = father) :
    raises father son ∧ (spiritOf spirit father ∧ spiritOf spirit son) ∧ father ≠ son ∧ ¬ (∀ p q, spiritOf spirit p → spiritOf spirit q → p = q) := by
  have distinct := begetting_distinguishes_the_two_personal_subjects father son begets generation personalOrigin
  subst raiser
  exact ⟨romans.1, ⟨romans.2, galatians⟩, distinct, fun unique => distinct (unique father son romans.2 galatians)⟩

/-- I.2. Augustine’s stated order first establishes what faith holds from Scripture and then employs reasons and suitable likenesses in its defense and for the instruction of readers. Compare pll1d2c5-d1e3677. SCTA pll1d2c3-d1e3473. -/
theorem scriptural_warrant_for_a_doctrine_does_not_depend_on_every_hearer_finding_its_defense {Claim Reader : Type}
    (article : Claim)
    (questioner learner : Reader)
    (scripturallyAttested heldInFaith : Claim → Prop)
    (graspsDefense : Reader → Claim → Prop)
    (authority : scripturallyAttested article)
    (warrant : ∀ x, scripturallyAttested x → heldInFaith x)
    (limited : ¬ graspsDefense questioner article)
    (instruction : graspsDefense learner article) :
    heldInFaith article ∧ (∃ r, graspsDefense r article) ∧ ¬ (∀ x, heldInFaith x → (∀ r, graspsDefense r x)) ∧ learner ≠ questioner := by
  have established := warrant article authority
  exact ⟨established, ⟨learner, instruction⟩, fun universal => limited (universal article established questioner), fun same => limited (same ▸ instruction)⟩

/-- I.2. Lombard reads the address in Psalm 2:7 as eternal generation. Isaiah 53:8 is adduced for its ineffability. The SCTA inline locator instead gives Psalm 2:3. Compare pll1d2c4-d1e3890. SCTA pll1d2c4-d1e3876. -/
theorem the_psalms_predication_of_generation_and_isaiahs_question_do_not_require_a_temporal_beginning_or_exhaustive_explanation {Person Time Reader : Type}
    (father son : Person)
    (begets : Person → Person → Prop)
    (existsAt : Person → Time → Prop)
    (begins : Person → Prop)
    (exhaustivelyExplains : Reader → Person → Person → Prop)
    (address : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (eternal : ∀ t, existsAt son t)
    (temporal : ∀ p, begins p → ∃ t, ¬ existsAt p t)
    (ineffable : ∀ r, ¬ exhaustivelyExplains r father son) :
    father ≠ son ∧ ¬ begins son ∧ (begets father son ∧ ¬ (∃ r, exhaustivelyExplains r father son)) := by
  have persons := begetting_distinguishes_the_two_personal_subjects father son begets address noSelf
  refine ⟨persons, ?_, address, fun ⟨r, explains⟩ => ineffable r explains⟩
  rintro beginning
  obtain ⟨time, absent⟩ := temporal son beginning
  exact absent (eternal time)

/-- I.2. In the Latin wording quoted here, Father, Word and Spirit bear witness and are one. The essential conclusion uses Lombard’s reading of that final unity. SCTA pll1d2c5-d1e3576. -/
theorem the_three_heavenly_witnesses_support_essential_unity_on_lombards_stated_reading {Person Nature Witnessed : Type}
    (father word spirit : Person)
    (testifies : Person → Witnessed)
    (nature : Person → Nature)
    (godhead : Nature)
    (divine : Person → Prop)
    (distinct : father ≠ word)
    (witness : testifies father = testifies word ∧ testifies word = testifies spirit)
    (three : divine father ∧ divine word ∧ divine spirit)
    (unity : ∀ p, divine p → nature p = godhead) :
    (nature father = nature word ∧ nature word = nature spirit) ∧ testifies father = testifies spirit ∧ (∃ mark : Person → Person, testifies father = testifies word ∧ mark father ≠ mark word) := by
  have common := common_nature_excludes_another_divinity_for_any_pair divine nature godhead unity
  exact ⟨⟨common father word three.1 three.2.1, common word spirit three.2.1 three.2.2⟩, witness.1.trans witness.2, ⟨fun p => p, witness.1, distinct⟩⟩

/-- I.2. Augustine retracts an unspecified purity condition. His counterexample concerns an ordinary truth. A different necessary condition can hold for a specified object known by a specified mode. SCTA pll1d2c1-d1e3493. -/
theorem the_counterexample_to_undifferentiated_knowledge_leaves_open_a_purity_condition_for_its_specified_object_and_mode {Mind Judgment Mode : Type}
    (impure : Mind)
    (ordinary highest : Judgment)
    (natural vision : Mode)
    (knows : Mind → Judgment → Mode → Prop)
    (pure : Mind → Prop)
    (instanceOfKnowledge : knows impure ordinary natural)
    (unclean : ¬ pure impure)
    (scopedVision : ∀ m, knows m highest vision → pure m) :
    (∀ m, knows m highest vision → pure m) ∧ ¬ (∀ m t s, knows m t s → pure m) ∧ ¬ (ordinary = highest ∧ natural = vision) := by
  have restricted := ordinary_truth_does_not_require_purity_for_divine_vision impure ordinary (fun m t => knows m t natural) pure (fun m => knows m highest vision) instanceOfKnowledge unclean scopedVision
  refine ⟨scopedVision, fun all => restricted.2 (fun m t h => all m t natural h), ?_⟩
  rintro ⟨sameObject, sameMode⟩
  exact restricted.1 (sameMode ▸ sameObject ▸ instanceOfKnowledge)

/-- I.2. Lombard gives three comparisons from Augustine as reasons for his practical direction to the teacher and reader. The comparison of each consideration can begin with a different matter. SCTA pll1d2c1-d1e3511. -/
theorem danger_of_error_difficulty_of_inquiry_and_fruit_of_discovery_give_distinct_reasons_for_care_in_teaching_the_trinity {Topic : Type}
    (trinity dangerExample difficultExample fruitfulExample : Topic)
    (danger difficulty fruit : Topic → Nat)
    (caution attention search : Topic → Prop)
    (risk : ∀ t, danger t ≤ danger trinity)
    (labor : ∀ t, difficulty t ≤ difficulty trinity)
    (reward : ∀ t, fruit t ≤ fruit trinity)
    (benchmarks : caution dangerExample ∧ attention difficultExample ∧ search fruitfulExample)
    (care : ∀ x y, caution x → danger x ≤ danger y → caution y)
    (study : ∀ x y, attention x → difficulty x ≤ difficulty y → attention y)
    (pursuit : ∀ x y, search x → fruit x ≤ fruit y → search y) :
    caution trinity ∧ attention trinity ∧ search trinity := by
  exact ⟨care _ _ benchmarks.1 (risk _), study _ _ benchmarks.2.1 (labor _), pursuit _ _ benchmarks.2.2 (reward _)⟩

/-- I.2. Augustine assigns the reader both acts of correction. The reader returns when the reader recognizes a personal error and calls the author back when the reader recognizes an error in the author. SCTA pll1d2c1-d1e3524. -/
theorem augustines_reader_may_have_to_correct_his_own_assertion_on_one_question_and_call_back_the_author_on_another {Person Claim : Type}
    (reader writer : Person)
    (first second : Claim)
    (asserts seesError : Person → Claim → Prop)
    (callsForCorrectionOf : Person → Person → Claim → Prop)
    (distinct : reader ≠ writer)
    (firstError : asserts reader first ∧ seesError reader first)
    (secondError : asserts writer second ∧ seesError reader second)
    (correction : ∀ x p, asserts x p → seesError reader p → callsForCorrectionOf reader x p) :
    (callsForCorrectionOf reader reader first ∧ callsForCorrectionOf reader writer second) ∧ ¬ (∀ p x, callsForCorrectionOf reader x p → x = reader) ∧ ¬ (∀ p x, callsForCorrectionOf reader x p → x = writer) := by
  have reviseSelf := correction reader first firstError.1 firstError.2
  have recallWriter := correction writer second secondError.1 secondError.2
  exact ⟨⟨reviseSelf, recallWriter⟩, fun fixed => distinct (fixed second writer recallWriter).symm, fun fixed => distinct (fixed first reader reviseSelf)⟩

/-- I.2. The second retraction corrects verbal agreement for the begetter and begotten while preserving the singular essential predicate by John 10:30. SCTA pll1d2c2-d1e3492. -/
theorem the_plural_verb_counts_the_two_subjects_of_generation_while_the_singular_predicate_names_their_one_nature {Person Nature : Type}
    (father son : Person)
    (begets : Person → Person → Prop)
    (divine named : Person → Prop)
    (nature : Person → Nature)
    (godhead : Nature)
    (origin : begets father son)
    (irreflexive : ∀ p, ¬ begets p p)
    (both : divine father ∧ divine son)
    (unity : ∀ p, divine p → nature p = godhead)
    (subjects : ∀ p, named p ↔ p = father ∨ p = son) :
    (∃ p q, named p ∧ named q ∧ p ≠ q) ∧ (∀ p q, named p → named q → nature p = nature q) ∧ ¬ (∃ p, ∀ q, named q → q = p) := by
  have apart := begetting_distinguishes_the_two_personal_subjects father son begets origin irreflexive
  have shared := common_nature_excludes_another_divinity_for_any_pair divine nature godhead unity
  have visible : ∀ p, named p → divine p := by
    intro p h
    rcases (subjects p).1 h with rfl | rfl
    · exact both.1
    · exact both.2
  have f := (subjects father).2 (Or.inl rfl)
  have s := (subjects son).2 (Or.inr rfl)
  refine ⟨⟨father, son, f, s, apart⟩, fun p q hp hq => shared p q (visible p hp) (visible q hq), ?_⟩
  rintro ⟨p, only⟩
  exact apart ((only father f).trans (only son s).symm)

/-- I.2. Augustine and Lombard’s own Psalter identify firming the heavens with giving them firm strength, then reinstate the Father as the one working through the Word and the Spirit. SCTA pll1d2c4-d1e3825. -/
theorem the_two_phrases_about_the_strength_of_the_heavens_can_name_one_work_of_father_son_and_spirit {Person Work : Type}
    (father son spirit : Person)
    (firming givingStrength : Work)
    (performs : Person → Work → Prop)
    (worksThrough : Person → Person → Work → Prop)
    (word : performs son firming)
    (breath : performs spirit givingStrength)
    (oneEffect : firming = givingStrength)
    (mediation : worksThrough father son firming)
    (throughSpirit : worksThrough father spirit givingStrength)
    (agency : ∀ x y e, worksThrough x y e → performs x e)
    (distinction : son ≠ spirit) :
    (performs father firming ∧ performs son firming ∧ performs spirit firming) ∧ (worksThrough father son firming ∧ worksThrough father spirit firming) ∧ ¬ (∀ x y e, performs x e → performs y e → x = y) := by
  have shared : performs spirit firming := oneEffect.symm ▸ breath
  have throughBoth : worksThrough father spirit firming := oneEffect.symm ▸ throughSpirit
  exact ⟨⟨agency father son firming mediation,word,shared⟩,⟨mediation,throughBoth⟩,fun unique => distinction (unique son spirit firming word shared)⟩

/-- I.2. The Psalter’s whole-strength reading excludes a division between a stock of independently acquired strength and a supplementary gift from God. SCTA pll1d2c4-d1e3825. -/
theorem attributing_all_their_strength_to_the_spirit_excludes_the_reading_of_a_merely_supplementary_gift {Strength : Type}
    (manifest received independentlySupplied : Strength → Prop)
    (sample : Strength)
    (actual : manifest sample)
    (allStrength : ∀ x, manifest x → received x)
    (own : ∀ x, independentlySupplied x → manifest x)
    (independence : ∀ x, independentlySupplied x → ¬ received x) :
    received sample ∧ ¬ (∃ x, independentlySupplied x) ∧ ¬ (∃ x, manifest x ∧ ¬ received x) := by
  have none : ¬ (∃ x, independentlySupplied x) := by
    rintro ⟨x,hx⟩
    exact independence x hx (allStrength x (own x hx))
  exact ⟨allStrength sample actual,none,fun ⟨x,hx,missing⟩ => missing (allStrength x hx)⟩

/-- I.2. The Psalmist’s question about flight is answered by the worlds encompassed by divine presence. The gloss makes Wisdom 1:7 the universal premise, and Psalm 138:8 tests two extremes. SCTA pll1d2c4-d1e3964. -/
theorem a_fugitive_cannot_escape_the_spirit_by_moving_to_any_place_within_the_world_the_spirit_fills {Person Place : Type}
    (fugitive : Person)
    (heaven depths : Place)
    (withinWorld present : Place → Prop)
    (reachable escapesAt : Person → Place → Prop)
    (heights : withinWorld heaven)
    (depth : withinWorld depths)
    (filled : ∀ l, withinWorld l → present l)
    (travel : ∀ p l, reachable p l → withinWorld l)
    (evasion : ∀ p l, escapesAt p l → reachable p l ∧ ¬ present l) :
    (present heaven ∧ present depths) ∧ ¬ (∃ l, escapesAt fugitive l) ∧ (∀ l, reachable fugitive l → present l) := by
  have everywhere : ∀ l, reachable fugitive l → present l := fun l reached => filled l (travel fugitive l reached)
  exact ⟨⟨filled heaven heights,filled depths depth⟩,fun ⟨l,h⟩ => (evasion fugitive l h).2 (everywhere l (evasion fugitive l h).1),everywhere⟩

/-- I.2. Wisdom speaks of the Spirit of discipline fleeing deceit while the same chapter calls the Spirit world-filling. A change of moral communion can therefore differ from absence at a spatial location. SCTA pll1d2c4-d1e3982. -/
theorem the_spirits_flight_from_deceit_is_compatible_with_inescapable_presence_at_the_deceivers_location {Person Place : Type}
    (deceiver : Person)
    (heaven depths dwelling : Place)
    (withinWorld present : Place → Prop)
    (reachable escapesAt : Person → Place → Prop)
    (deceitful enjoysDiscipline : Person → Prop)
    (heights : withinWorld heaven)
    (depth : withinWorld depths)
    (filled : ∀ l, withinWorld l → present l)
    (travel : ∀ p l, reachable p l → withinWorld l)
    (evasion : ∀ p l, escapesAt p l → reachable p l ∧ ¬ present l)
    (home : reachable deceiver dwelling)
    (deceit : deceitful deceiver)
    (incompatible : ∀ p, deceitful p → ¬ enjoysDiscipline p) :
    (present dwelling ∧ ¬ enjoysDiscipline deceiver) ∧ ¬ (∃ l, escapesAt deceiver l) ∧ ¬ (∀ p l, reachable p l → present l → enjoysDiscipline p) := by
  have flight := a_fugitive_cannot_escape_the_spirit_by_moving_to_any_place_within_the_world_the_spirit_fills deceiver heaven depths withinWorld present reachable escapesAt heights depth filled travel evasion
  have here := flight.2.2 dwelling home
  have lacks := incompatible deceiver deceit
  exact ⟨⟨here,lacks⟩,flight.2.1,fun transfer => lacks (transfer deceiver dwelling home here)⟩

/-- I.2. Augustine distinguishes bodily elevation from the common eminence of the divine nature. Naming the Holy Spirit in the sentence is compatible with the latter predicate belonging also to Father and Son. SCTA pll1d2c4-d1e3949. -/
theorem being_borne_above_the_waters_can_express_a_divine_eminence_shared_by_the_three_without_locating_the_spirit_as_a_body {Person Nature : Type}
    (father son spirit : Person)
    (divine bodilyAbove : Person → Prop)
    (nature : Person → Nature)
    (godhead : Nature)
    (eminent : Nature → Prop)
    (persons : divine father ∧ divine son ∧ divine spirit)
    (unity : ∀ p, divine p → nature p = godhead)
    (supreme : eminent (nature spirit))
    (incorporeal : ∀ p, divine p → ¬ bodilyAbove p) :
    (eminent (nature father) ∧ eminent (nature son) ∧ eminent (nature spirit)) ∧ (¬ bodilyAbove father ∧ ¬ bodilyAbove son ∧ ¬ bodilyAbove spirit) := by
  have shared := common_nature_excludes_another_divinity_for_any_pair divine nature godhead unity
  have fatherOne := shared father spirit persons.1 persons.2.2
  have sonOne := shared son spirit persons.2.1 persons.2.2
  exact ⟨⟨fatherOne.symm ▸ supreme,sonOne.symm ▸ supreme,supreme⟩,incorporeal father persons.1,incorporeal son persons.2.1,incorporeal spirit persons.2.2⟩

/-- I.2. Augustine gives a linguistic reason for mentioning the unfinished creature first and excludes a needed substrate as the reason for the Spirit’s superiority. SCTA pll1d2c4-d1e3949. -/
theorem mentioning_the_waters_before_the_spirit_in_the_sentence_gives_a_term_of_comparison_without_making_it_the_spirits_support {Reality : Type}
    (spirit waters : Reality)
    (mentioned : Reality → Nat)
    (above needs : Reality → Reality → Prop)
    (selfSufficient : Reality → Prop)
    (narration : mentioned waters < mentioned spirit)
    (exceeds : above spirit waters)
    (fullness : selfSufficient spirit)
    (independent : ∀ x y, selfSufficient x → ¬ needs x y) :
    (mentioned waters < mentioned spirit ∧ above spirit waters ∧ ¬ needs spirit waters) ∧ ¬ (∀ x y, mentioned y < mentioned x → above x y → needs x y) := by
  have free := independent spirit waters fullness
  exact ⟨⟨narration,exceeds,free⟩,fun rule => free (rule spirit waters narration exceeds)⟩

/-- I.2. The Master includes Isaiah 61:1 under special testimonies about the Spirit, then attributes a different reading of the same expression to Hilary. The heading and the reported reading cannot by themselves establish a fixed personal reference across these uses. SCTA pll1d2c4-d1e3999. -/
theorem the_heading_on_the_holy_spirit_and_hilarys_reading_of_the_anointer_do_not_give_isaiahs_title_one_unvarying_referent {Reading Person : Type}
    (catalog hilary : Reading)
    (father holySpirit : Person)
    (referent : Reading → Person)
    (prophetic : referent catalog = holySpirit)
    (anointer : referent hilary = father)
    (personal : father ≠ holySpirit) :
    catalog ≠ hilary ∧ referent catalog ≠ referent hilary ∧ ¬ (∃ p, ∀ r, referent r = p) := by
  have different : referent catalog ≠ referent hilary := fun same => personal (anointer.symm.trans (same.symm.trans prophetic))
  exact ⟨fun same => different (congrArg referent same),different,fun ⟨p,uniform⟩ => different ((uniform catalog).trans (uniform hilary).symm)⟩

/-- I.2. The phrase spoken by the serpent is a proposed parallel to the preceding argument. Two occurrences in the same Hebrew verse acquire different number in the Greek rendering, so a fixed rule from the noun’s form to number of referents will not suffice. SCTA pll1d2c4-d1e3755. -/
theorem the_serpents_two_uses_of_elohim_do_not_force_one_grammatical_number_for_both_renderings {Occurrence Form Number : Type}
    (first comparison : Occurrence)
    (elohim : Form)
    (singular plural : Number)
    (head : Occurrence → Form)
    (rendered : Occurrence → Number)
    (renderingRule : Form → Number)
    (firstWord : head first = elohim)
    (comparisonHead : head comparison = elohim)
    (knows : rendered first = singular)
    (asGods : rendered comparison = plural)
    (different : singular ≠ plural) :
    (head first = head comparison ∧ rendered first ≠ rendered comparison) ∧ ¬ (∀ x, rendered x = renderingRule (head x)) := by
  have common := firstWord.trans comparisonHead.symm
  have split : rendered first ≠ rendered comparison := fun same => different (knows.symm.trans (same.trans asGods))
  refine ⟨⟨common,split⟩,?_⟩
  intro uniform
  exact split ((uniform first).trans ((congrArg renderingRule common).trans (uniform comparison).symm))

/-- I.2. The prophetic image by which Lombard makes the two Testaments present together is available from the wording he follows. The Vulgate years wording does not by itself supply the two animals. SCTA pll1d2c5-d1e3476. -/
theorem the_two_animals_supply_a_textual_ground_for_the_figure_only_in_the_witness_that_names_them {Witness : Type}
    (greek vulgate : Witness)
    (namesTwoAnimals usesAnimalFigure : Witness → Prop)
    (living : namesTwoAnimals greek)
    (years : ¬ namesTwoAnimals vulgate)
    (reading : usesAnimalFigure greek)
    (literalBasis : ∀ w, usesAnimalFigure w → namesTwoAnimals w) :
    (usesAnimalFigure greek ∧ ¬ usesAnimalFigure vulgate) ∧ greek ≠ vulgate := by
  have absent : ¬ usesAnimalFigure vulgate := fun use => years (literalBasis vulgate use)
  exact ⟨⟨reading,absent⟩,fun same => years (same ▸ living)⟩

/-- I.2. In the second figure two distinct scriptural witnesses deliver one truth, as the two arms of the tongs together deliver one coal. The distinction of witnesses consequently gives no basis for inferring a distinction of what they here attest. SCTA pll1d2c5-d1e3476. -/
theorem the_two_arms_can_signify_distinct_testaments_while_the_coal_signifies_the_one_truth_they_jointly_deliver {Arm Testament Content : Type}
    (left right : Arm)
    (old newBook : Testament)
    (coal : Content)
    (signifies : Arm → Testament)
    (delivers : Testament → Content)
    (first : signifies left = old)
    (second : signifies right = newBook)
    (books : old ≠ newBook)
    (oldWitness : delivers old = coal)
    (newWitness : delivers newBook = coal) :
    (left ≠ right ∧ delivers (signifies left) = delivers (signifies right)) ∧ ¬ (∀ p q, delivers p = delivers q → p = q) := by
  have arms : left ≠ right := fun same => books (first.symm.trans ((congrArg signifies same).trans second))
  have common := oldWitness.trans newWitness.symm
  exact ⟨⟨arms,(congrArg delivers first).trans (common.trans (congrArg delivers second).symm)⟩,fun unique => books (unique old newBook common)⟩

/-- I.2. The second scriptural image supplies a route to the agreement of Old and New independently of the disputed wording of the first image. SCTA pll1d2c5-d1e3476. -/
theorem the_one_coal_and_two_arms_allow_the_comparison_of_the_testaments_to_survive_a_different_text_of_habakkuk {Witness Arm Testament Content : Type}
    (vulgate : Witness)
    (left right : Arm)
    (old newBook : Testament)
    (coal : Content)
    (namesAnimals byAnimals : Witness → Prop)
    (signifies : Arm → Testament)
    (delivers : Testament → Content)
    (years : ¬ namesAnimals vulgate)
    (ground : ∀ w, byAnimals w → namesAnimals w)
    (first : signifies left = old)
    (second : signifies right = newBook)
    (books : old ≠ newBook)
    (oldWitness : delivers old = coal)
    (newWitness : delivers newBook = coal) :
    ¬ byAnimals vulgate ∧ left ≠ right ∧ delivers (signifies left) = delivers (signifies right) := by
  have tongs := the_two_arms_can_signify_distinct_testaments_while_the_coal_signifies_the_one_truth_they_jointly_deliver left right old newBook coal signifies delivers first second books oldWitness newWitness
  exact ⟨fun use => years (ground vulgate use),tongs.1.1,tongs.1.2⟩

/-- I.2. The Master and the witness P of Ambrose directly call God and Lord a name of nature. Faller’s main text says majesty. The reference to power and the conclusion from one divine name to one divine power agree. SCTA pll1d2c4-d1e3503. -/
theorem the_two_readings_of_the_divine_title_agree_about_power_while_the_direct_designation_of_nature_varies {Witness Reading : Type}
    (master critical : Witness)
    (nature majesty power : Reading)
    (first second : Witness → Reading)
    (supports : Reading → Prop)
    (names : first master = nature ∧ first critical = majesty)
    (difference : nature ≠ majesty)
    (agreement : second master = power ∧ second critical = power)
    (common : supports power) :
    (first master ≠ first critical ∧ second master = second critical) ∧ (supports (second master) ∧ supports (second critical)) ∧ ¬ (∀ w, first w = nature) := by
  have change : first master ≠ first critical := fun eq => difference (names.1.symm.trans (eq.trans names.2))
  exact ⟨⟨change,agreement.1.trans agreement.2.symm⟩,⟨agreement.1 ▸ common,agreement.2 ▸ common⟩,fun all => difference ((all critical).symm.trans names.2)⟩

/-- I.2. Deuteronomy confesses one God, while the Decalogue prohibits worshipping other gods. The latter constrains worship without independently ruling out every other object which a people might falsely worship. SCTA pll1d2c4-d1e3491. -/
theorem the_prohibition_of_other_gods_and_the_profession_of_one_god_have_different_force {Being : Type}
    (lord idol : Being)
    (divine worshipped permitted : Being → Prop)
    (shema : ∀ x, divine x ↔ x = lord)
    (decalogue : ∀ x, permitted x → x = lord)
    (other : idol ≠ lord)
    (practice : worshipped idol) :
    (¬ divine idol ∧ ¬ permitted idol) ∧ (∀ x, divine x → x = lord) ∧ ¬ (∀ x, worshipped x → divine x) := by
  have falseGod : ¬ divine idol := fun given => other ((shema idol).1 given)
  exact ⟨⟨falseGod,fun allowed => other (decalogue idol allowed)⟩,fun x hx => (shema x).1 hx,fun all => falseGod (all idol practice)⟩

/-- I.2. The Master reads the first person singular of Exodus 3, the singular title in the Song of the Sea and David’s singular Lord in Psalm 67 as pointing to one divine nature. This reading does not exclude the personal plural he subsequently finds in Genesis. See pll1d2c4-d1e3549 and pll1d2c4-d1e3770. SCTA pll1d2c4-d1e3528. -/
theorem the_singular_self_designation_and_title_can_bear_on_one_nature_despite_the_personal_plural_in_another_passage {Person Nature Text : Type}
    (father son : Person)
    (godhead : Nature)
    (exodus song psalm : Text)
    (divine : Person → Prop)
    (nature : Person → Nature)
    (singular : Text → Prop)
    (designates : Text → Nature)
    (persons : divine father ∧ divine son)
    (distinct : father ≠ son)
    (unity : ∀ p, divine p → nature p = godhead)
    (forms : singular exodus ∧ singular song ∧ singular psalm)
    (reading : ∀ t, singular t → designates t = godhead) :
    (designates exodus = designates song ∧ designates song = designates psalm) ∧ nature father = nature son ∧ ¬ (∀ p q, divine p → divine q → p = q) := by
  have common := common_nature_excludes_another_divinity_for_any_pair divine nature godhead unity father son persons.1 persons.2
  exact ⟨⟨(reading exodus forms.1).trans (reading song forms.2.1).symm,(reading song forms.2.1).trans (reading psalm forms.2.2).symm⟩,common,fun all => distinct (all father son persons.1 persons.2)⟩

/-- I.2. Hilary excludes solitude from the companionship of the creative speakers, and excludes diversity of divinity from the common image according to which they work. See pll1d2c4-d1e3628. SCTA pll1d2c4-d1e3659. -/
theorem hilarys_appeal_to_a_companion_and_to_a_common_image_excludes_solitude_and_an_alien_nature_by_different_premises {Person Nature Image : Type}
    (speaker other : Person)
    (model : Image)
    (partners : Person → Person → Prop)
    (exemplar : Person → Image)
    (nature : Person → Nature)
    (withAnother : partners speaker other)
    (noOwnPartner : ∀ p, ¬ partners p p)
    (one : exemplar speaker = model ∧ exemplar other = model)
    (noAlien : ∀ p q, exemplar p = exemplar q → nature p = nature q) :
    (speaker ≠ other ∧ nature speaker = nature other) ∧ ¬ (∀ p q, nature p = nature q → p = q) ∧ ¬ (∀ p q, partners p q → exemplar p ≠ exemplar q) := by
  have different : speaker ≠ other := fun eq => noOwnPartner other (eq ▸ withAnother)
  have same := one.1.trans one.2.symm
  have sameNature := noAlien speaker other same
  exact ⟨⟨different,sameNature⟩,fun all => different (all speaker other sameNature),fun all => all speaker other withAnother same⟩

/-- I.2. Naming plurality, the Master says, removes solitude without adding a fourth thing. The three named persons exclude all three possible pair-exhaustions. See pll1d2c4-d1e3708. SCTA pll1d2c4-d1e3700. -/
theorem removing_solitude_does_not_require_positing_a_fourth_bearer_in_addition_to_the_three_persons {Person : Type}
    (father son spirit : Person)
    (divine : Person → Prop)
    (three : ∀ p, divine p ↔ p = father ∨ p = son ∨ p = spirit)
    (fs : father ≠ son)
    (fh : father ≠ spirit)
    (sh : son ≠ spirit) :
    (∃ p, divine p ∧ p ≠ father ∧ p ≠ son) ∧ (∃ p, divine p ∧ p ≠ father ∧ p ≠ spirit) ∧ (∃ p, divine p ∧ p ≠ son ∧ p ≠ spirit) ∧ ¬ (∃ p, divine p ∧ p ≠ father ∧ p ≠ son ∧ p ≠ spirit) := by
  have fp := (three father).2 (Or.inl rfl)
  have sp := (three son).2 (Or.inr (Or.inl rfl))
  have hp := (three spirit).2 (Or.inr (Or.inr rfl))
  have omissions := a_third_person_excludes_exhaustion_by_any_chosen_pair father son spirit divine fp sp hp fs fh sh
  refine ⟨omissions.1,omissions.2.1,omissions.2.2,?_⟩
  rintro ⟨p,given,nf,ns,nh⟩
  rcases (three p).1 given with eq | eq | eq
  · exact nf eq
  · exact ns eq
  · exact nh eq

/-- I.2. The psalm’s three occurrences of God and Isaiah’s three acclamations of holiness each receive a distinct singular close. Lombard interprets both patterns as a plurality of persons together with one God. See pll1d2c4-d1e3854. SCTA pll1d2c4-d1e3837. -/
theorem the_three_acclamations_in_the_psalm_and_in_isaiah_have_different_singular_endings_and_one_referent_on_this_reading {Poem Person Nature : Type}
    (psalm isaiah : Poem)
    (father son spirit : Person)
    (divinity : Nature)
    (acclaims : Poem → Person → Prop)
    (closing : Poem → Nature)
    (nature : Person → Nature)
    (psalter : acclaims psalm father ∧ acclaims psalm son ∧ acclaims psalm spirit)
    (seraph : acclaims isaiah father ∧ acclaims isaiah son ∧ acclaims isaiah spirit)
    (ends : closing psalm = divinity ∧ closing isaiah = divinity)
    (reading : ∀ song p, acclaims song p → nature p = closing song)
    (distinct : father ≠ son) :
    (closing psalm = closing isaiah ∧ nature father = nature son ∧ nature son = nature spirit) ∧ (∃ p q, acclaims isaiah p ∧ acclaims isaiah q ∧ p ≠ q) ∧ (∃ p, acclaims psalm p ∧ acclaims isaiah p ∧ nature p = divinity) := by
  have fNature := reading psalm father psalter.1
  have sNature := reading psalm son psalter.2.1
  have hNature := reading psalm spirit psalter.2.2
  exact ⟨⟨ends.1.trans ends.2.symm,fNature.trans sNature.symm,sNature.trans hNature.symm⟩,⟨father,son,seraph.1,seraph.2.1,distinct⟩,⟨spirit,psalter.2.2,seraph.2.2,hNature.trans ends.1⟩⟩

/-- I.2. Ambrose applies the two inferences to the Son, whose birth from the Father excludes alien divinity. The Master extends them to the Spirit under procession from the Father. SCTA pll1d2c4-d1e3795. -/
theorem lombard_extends_the_psalms_exclusion_of_recency_and_foreignness_to_the_spirit_by_adding_a_different_personal_origin {Person : Type}
    (son spirit : Person)
    (born proceeds later recent different alien : Person → Prop)
    (origins : born son ∧ proceeds spirit)
    (kinship : ∀ p, (born p ∨ proceeds p) → ¬ alien p)
    (psalm : ¬ recent son ∧ ¬ recent spirit)
    (date : ∀ p, later p → recent p)
    (foreign : ∀ p, different p → alien p) :
    (¬ later son ∧ ¬ different son) ∧ (¬ later spirit ∧ ¬ different spirit) ∧ (¬ alien son ∧ ¬ alien spirit) := by
  have filial := kinship son (Or.inl origins.1)
  have missionOrigin := kinship spirit (Or.inr origins.2)
  exact ⟨neither_a_later_person_nor_an_alien_divinity son later recent different alien psalm.1 filial date foreign,neither_a_later_person_nor_an_alien_divinity spirit later recent different alien psalm.2 missionOrigin date foreign,filial,missionOrigin⟩

/-- I.2. In Proverbs 8 Wisdom precedes the works and is present with the Father when they are ordered. Sirach adds the firstborn saying. The Master interprets conception and birth as generation and takes the union of preexistence and accompaniment to attest eternal presence with the Father. See pll1d2c4-d1e3920. SCTA pll1d2c4-d1e3906. -/
theorem wisdoms_presence_in_the_making_of_every_creature_is_distinct_from_her_eternal_generation_from_the_father {Being : Type}
    (wisdom father heavens : Being)
    (creature : Being → Prop)
    (prior orders withFather generatedFrom : Being → Being → Prop)
    (saying : ∀ x, creature x → prior wisdom x)
    (noSelf : ∀ x, ¬ prior x x)
    (works : creature heavens)
    (companion : ∀ x, creature x → orders wisdom x ∧ withFather wisdom father)
    (birth : generatedFrom wisdom father)
    (noBirthOfSelf : ∀ x, ¬ generatedFrom x x) :
    (¬ creature wisdom ∧ prior wisdom heavens ∧ orders wisdom heavens) ∧ (withFather wisdom father ∧ generatedFrom wisdom father ∧ wisdom ≠ father) := by
  have beyond := priority_to_every_creature_excludes_being_a_creature wisdom creature prior saying noSelf
  have work := companion heavens works
  exact ⟨⟨beyond,saying heavens works,work.1⟩,work.2,birth,fun eq => noBirthOfSelf father (eq ▸ birth)⟩

/-- I.2. Being with the Father and being God distinguish personal and essential predication. The Master further reads in the beginning was as affirming that the Word was already with the Father at every proposed origin of a created work. SCTA pll1d2c5-d1e3596. -/
theorem johns_initial_verb_and_its_personal_complement_supply_distinct_grounds_for_eternal_presence_and_personal_distinction {Person Nature Beg : Type}
    (word father : Person)
    (inPrinciple : Beg → Prop)
    (withAt : Person → Person → Beg → Prop)
    (withAnother : Person → Person → Prop)
    (nature : Person → Nature)
    (godhead : Nature)
    (origins : ∀ b, inPrinciple b → withAt word father b)
    (withGod : withAnother word father)
    (personal : ∀ p, ¬ withAnother p p)
    (same : nature word = godhead ∧ nature father = godhead) :
    (word ≠ father ∧ nature word = nature father) ∧ ¬ (∃ b, inPrinciple b ∧ ¬ withAt word father b) := by
  have personalAndEssential := the_words_with_god_and_god_distinguish_person_and_nature word father withAnother nature godhead withGod personal same.1 same.2
  exact ⟨personalAndEssential,fun missed => by
    obtain ⟨b,beginning,absent⟩ := missed
    exact absent (origins b beginning)⟩

/-- I.2. Romans 11:36 repeats singular forms through the three prepositions. The initial quotation has ipsi gloria in both witnesses. SCTA repeats ipsis in the concluding contrast; Magister and Quaracchi preserve sed ipsi. SCTA pll1d2c5-d1e3634. -/
theorem the_singular_reading_of_pauls_doxology_survives_in_the_quotation_even_when_the_repeated_final_pronoun_is_plural {Witness Person Nature : Type}
    (magister scta : Witness)
    (father son spirit : Person)
    (deity : Nature)
    (quoteSingular glossSingular : Witness → Prop)
    (nature : Person → Nature)
    (quotations : quoteSingular magister ∧ quoteSingular scta)
    (comment : glossSingular magister ∧ ¬ glossSingular scta)
    (reading : nature father = deity ∧ nature son = deity ∧ nature spirit = deity) :
    (nature father = nature son ∧ nature son = nature spirit) ∧ (∃ w, quoteSingular w ∧ ¬ glossSingular w) ∧ (∃ w, quoteSingular w ∧ glossSingular w) ∧ magister ≠ scta := by
  have common := distinct_appropriations_do_not_multiply_the_recipient_of_glory father son spirit deity nature reading.1 reading.2.1 reading.2.2
  exact ⟨common,⟨scta,quotations.2,comment.2⟩,⟨magister,quotations.1,comment.1⟩,fun eq => comment.2 (eq ▸ comment.1)⟩

/-- I.2. Ambrose’s perfect Father and perfect Son preserve personal distinction in generation. Faller’s main text names power in the first clause and nature in its conclusion, with the addition et naturae attested in m. The Master has both terms at the first clause. SCTA pll1d2c5-d1e3535. -/
theorem the_perfection_of_the_one_begotten_and_the_unity_of_nature_do_not_entail_that_the_persons_are_confused {Person Nature Power : Type}
    (father son : Person)
    (nature : Person → Nature)
    (power : Person → Power)
    (begets : Person → Person → Prop)
    (perfect : Person → Prop)
    (generation : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (fatherPerfect : perfect father)
    (likeness : ∀ p q, begets p q → perfect p → perfect q)
    (onePower : power father = power son)
    (oneNature : nature father = nature son) :
    (perfect father ∧ perfect son ∧ father ≠ son) ∧ (power father = power son ∧ nature father = nature son) ∧ ¬ (∀ p q, perfect p → perfect q → nature p = nature q → p = q) := by
  have other := begetting_distinguishes_the_two_personal_subjects father son begets generation noSelf
  have filial := likeness father son generation fatherPerfect
  exact ⟨⟨fatherPerfect,filial,other⟩,⟨onePower,oneNature⟩,fun all => other (all father son fatherPerfect filial oneNature)⟩

/-- I.2. The invitation to the reader includes two non-adversarial cases before the two corrections. Shared certainty permits proceeding together and shared difficulty calls for joint inquiry. SCTA pll1d2c1-d1e3524. -/
theorem shared_certainty_and_shared_hesitation_call_for_different_actions_within_the_same_inquiry {Person Claim : Type}
    (reader author : Person)
    (settled doubtful : Claim)
    (certain hesitates : Person → Claim → Prop)
    (proceed inquire : Claim → Prop)
    (known : certain reader settled ∧ certain author settled)
    (openCase : hesitates reader doubtful ∧ hesitates author doubtful)
    (assertion : ∀ c, certain reader c → certain author c → proceed c)
    (investigation : ∀ c, hesitates reader c → hesitates author c → inquire c)
    (opposed : ∀ p c, hesitates p c → ¬ certain p c) :
    (proceed settled ∧ inquire doubtful) ∧ settled ≠ doubtful ∧ ¬ (∀ c, hesitates reader c → certain author c) := by
  have openQuestion := opposed author doubtful openCase.2
  have distinct : settled ≠ doubtful := fun eq => openQuestion (eq ▸ known.2)
  exact ⟨⟨assertion settled known.1 known.2,investigation doubtful openCase.1 openCase.2⟩,distinct,fun all => openQuestion (all doubtful openCase.1)⟩

/-- I.2. The profession names the Spirit as neither Father nor Son while retaining equality with both in the one essence. Personal otherness and essential sameness answer different questions. See pll1d2c2-d1e3473. SCTA pll1d2c2-d1e3517. -/
theorem the_inseparable_equality_of_the_spirit_with_father_and_son_is_compatible_with_distinguishing_him_from_each {Person Nature : Type}
    (father son spirit : Person)
    (divine : Person → Prop)
    (nature : Person → Nature)
    (deity : Nature)
    (begets : Person → Person → Prop)
    (allThree : divine father ∧ divine son ∧ divine spirit)
    (one : ∀ p, divine p → nature p = deity)
    (generation : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (spiritProper : spirit ≠ father ∧ spirit ≠ son) :
    (father ≠ son ∧ spirit ≠ father ∧ spirit ≠ son) ∧ (nature spirit = nature father ∧ nature spirit = nature son) ∧ ¬ (∀ p q, divine p → divine q → nature p = nature q → p = q) := by
  have common := common_nature_excludes_another_divinity_for_any_pair divine nature deity one
  have fs := begetting_distinguishes_the_two_personal_subjects father son begets generation noSelf
  have sf := common spirit father allThree.2.2 allThree.1
  exact ⟨⟨fs,spiritProper⟩,⟨sf,common spirit son allThree.2.2 allThree.2.1⟩,fun exhaust => spiritProper.1 (exhaust spirit father allThree.2.2 allThree.1 sf)⟩

/-- I.2. Brady and Magister require that scriptural faith first be demonstrated. SCTA describes it as demonstrated. The latter can be read retrospectively while the imperatives and the chapter’s order still distinguish evidence from subsequent defence. SCTA pll1d2c3-d1e3473. -/
theorem the_two_verbal_forms_in_the_rule_for_teaching_specify_the_same_priority_with_different_claims_about_its_completion {Witness Stage : Type}
    (magister scta : Witness)
    (scripture defence : Stage)
    (precedes : Stage → Stage → Prop)
    (requiresStage reportsCompleted : Witness → Stage → Prop)
    (prescribesOrder : Witness → Stage → Stage → Prop)
    (duty : requiresStage magister scripture)
    (past : reportsCompleted scta scripture)
    (distinction : ¬ reportsCompleted magister scripture)
    (plan : precedes scripture defence)
    (shared : ∀ w, (requiresStage w scripture ∨ reportsCompleted w scripture) → precedes scripture defence → prescribesOrder w scripture defence) :
    (prescribesOrder magister scripture defence ∧ prescribesOrder scta scripture defence) ∧ (reportsCompleted scta scripture ∧ ¬ reportsCompleted magister scripture) ∧ magister ≠ scta := by
  have planned := shared magister (Or.inl duty) plan
  have retrospective := shared scta (Or.inr past) plan
  exact ⟨⟨planned,retrospective⟩,⟨past,distinction⟩,fun eq => distinction (eq ▸ past)⟩

/-- I.2. The author assigns the Latin names God and beginning to Father and Son. The further appeal to the Hebrew nominal plural is an additional reading. The creator’s singular action is predicated under a common nature. SCTA pll1d2c4-d1e3726. -/
theorem the_personal_readings_of_god_and_beginning_in_genesis_do_not_require_the_verb_of_creation_to_be_plural {Person Nature Expression : Type}
    (father son : Person)
    (god beginning : Expression)
    (signifies : Expression → Person)
    (nature : Person → Nature)
    (actsWith : Person → Person → Prop)
    (personal : father ≠ son)
    (titles : signifies god = father ∧ signifies beginning = son)
    (shared : nature father = nature son)
    (creative : actsWith father son) :
    (signifies god ≠ signifies beginning ∧ nature (signifies god) = nature (signifies beginning)) ∧ actsWith (signifies god) (signifies beginning) ∧ god ≠ beginning := by
  have distinct : signifies god ≠ signifies beginning := fun same => personal (titles.1.symm.trans (same.trans titles.2))
  have sameNature : nature (signifies god) = nature (signifies beginning) := by rw [titles.1,titles.2]; exact shared
  have act : actsWith (signifies god) (signifies beginning) := by rw [titles.1,titles.2]; exact creative
  exact ⟨⟨distinct,sameNature⟩,act,fun equal => distinct (congrArg signifies equal)⟩

/-- I.2. The Master writes our hearts in Galatians 4:6. The ordinary Vulgate reading gives your hearts. The 1916 note recognizes the first-person wording in patristic witnesses. This variation changes the expressed addressees without changing the Spirit’s relation to the Son or the sending. SCTA pll1d2c5-d1e3608. -/
theorem changing_our_hearts_to_your_hearts_in_the_galatians_witness_changes_the_recipients_without_changing_the_spirit_sent {Text Person Group : Type}
    (master vulgate : Text)
    (son spirit : Person)
    (ours yours : Group)
    (recipient : Text → Group)
    (sent : Person → Group → Prop)
    (spiritOf : Person → Person → Prop)
    (forms : recipient master = ours ∧ recipient vulgate = yours)
    (distinct : ours ≠ yours)
    (mission : ∀ t, sent spirit (recipient t))
    (title : spiritOf spirit son) :
    (sent spirit ours ∧ sent spirit yours ∧ spiritOf spirit son) ∧ recipient master ≠ recipient vulgate ∧ ¬ (∀ t, recipient t = ours) := by
  have first := mission master
  have second := mission vulgate
  rw [forms.1] at first
  rw [forms.2] at second
  exact ⟨⟨first,second,title⟩,(fun eq => distinct (forms.1.symm.trans (eq.trans forms.2))),fun all => distinct ((all vulgate).symm.trans forms.2)⟩

end Lombard
