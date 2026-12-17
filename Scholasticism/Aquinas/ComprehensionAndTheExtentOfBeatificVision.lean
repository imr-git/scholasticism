import Scholasticism.Aquinas.KnowledgeInChrist

namespace Aquinas.ComprehensionAndTheExtentOfBeatificVision

/-- III.10.1, arg. 1. Isidore includes the assumed man. The objection identifies the mode of knowledge held in common with the comprehension proper to the Trinity. -/
theorem isidores_exception_entails_comprehension_if_it_communicates_the_mode_of_divine_self_knowledge
    {P K : Type}
    (assumed : P)
    (trinitarian : K)
    (knowsBy : P → K → Prop)
    (comprehensive : K → Prop)
    (shared : knowsBy assumed trinitarian)
    (reading : comprehensive trinitarian) :
    ∃ k, knowsBy assumed k ∧ comprehensive k := ⟨trinitarian,shared,reading⟩

/-- III.10.1, ad 1. Christ is set alongside the Trinity with respect to excellence surpassing that of every other creature. Created vision can meet this comparison and fall short of comprehension. -/
theorem a_unique_excellence_among_created_knowers_can_ground_isidores_exception_without_comprehension
    {S : Type}
    (christ : S)
    (created sees comprehends unlimited singledOut : S → Prop)
    (surpasses : S → S → Prop)
    (soul : created christ)
    (vision : sees christ)
    (limited : ∀ s, created s → ¬ unlimited s)
    (adequacy : ∀ s, comprehends s → unlimited s)
    (excellence : ∀ s, created s → s ≠ christ → surpasses christ s)
    (reading : (∀ s, created s → s ≠ christ → surpasses christ s) → singledOut christ) :
    singledOut christ ∧ sees christ ∧ ¬ comprehends christ := ⟨reading excellence,Aquinas.KnowledgeInChrist.seeing_the_essence_without_comprehending_it christ created sees comprehends unlimited soul vision limited adequacy⟩

/-- III.10.1, arg. 2. Damascene supplies union of the whole divine nature. The objection transfers wholeness to sight and treats it as adequacy to all the object’s visibility. -/
theorem whole_divinity_in_personal_union_gives_comprehension_only_if_seeing_the_whole_exhausts_its_visibility
    (whollyUnited seenWhole adequate comprehends : Prop)
    (damascene : whollyUnited)
    (stronger : whollyUnited → seenWhole)
    (transfer : seenWhole → adequate)
    (rule : adequate → comprehends) :
    comprehends := rule (transfer (stronger damascene))

/-- III.10.1, ad 2. Augustine answers Volusianus with the continuing governance of what lies beyond the assumed body. Union with the whole divine nature is compatible with power extending beyond this union. -/
theorem continued_divine_governance_excludes_confinement_of_the_word_to_the_assumed_body
    {O : Type}
    (world : O)
    (governs outsideBody : O → Prop)
    (whollyUnited confined : Prop)
    (union : whollyUnited)
    (cosmos : governs world ∧ outsideBody world)
    (confinement : confined → ∀ x, outsideBody x → ¬ governs x) :
    (whollyUnited ∧ ¬ confined) ∧ ¬ (whollyUnited → confined) := by
  have h : ¬ confined := fun c => confinement c _ cosmos.2 cosmos.1
  exact ⟨⟨union,h⟩,fun all => h (all union)⟩

/-- III.10.1, arg. 3. The objection proceeds from comprehension by nature to a predication by grace. Attributing this to the created soul needs a separate interpretive premise. -/
theorem transferring_a_divine_predicate_to_the_son_of_man_requires_another_step_to_reach_his_soul
    {P : Type}
    (sonOfGod sonOfMan : P)
    (byNature byGrace humanSoulComprehends : P → Prop)
    (divine : byNature sonOfGod)
    (transfer : byNature sonOfGod → byGrace sonOfMan)
    (reading : ∀ p, byGrace p → humanSoulComprehends p) :
    humanSoulComprehends sonOfMan := reading _ (transfer divine)

/-- III.10.1, ad 3. Augustine is read of the grace of union. Creation and comprehension truly predicated of the Son of Man can be grounded in divinity. -/
theorem personal_identity_permits_predicating_comprehension_and_creation_of_the_son_of_man_on_the_divine_ground
    {P : Type}
    (sonOfGod sonOfMan : P)
    (creates comprehends divineGround soulGround : P → Prop)
    (identity : sonOfMan = sonOfGod)
    (divine : creates sonOfGod ∧ comprehends sonOfGod ∧ divineGround sonOfGod)
    (finiteSoul : ¬ soulGround sonOfMan) :
    (creates sonOfMan ∧ comprehends sonOfMan ∧ divineGround sonOfMan) ∧ ¬ soulGround sonOfMan := ⟨identity ▸ divine,finiteSoul⟩

/-- III.10.1, s. c.. Aquinas applies the maxim from the Eighty-three Questions to adequacy between the object and the knower. Infinite excess defeats relative finiteness. -/
theorem augustines_boundedness_test_excludes_comprehension_of_an_essence_infinitely_exceeding_the_created_soul
    {O S : Type}
    (god : O)
    (soul : S)
    (exceeds boundedFor comprehendedBy : O → S → Prop)
    (infinite : exceeds god soul)
    (excess : ∀ x s, exceeds x s → ¬ boundedFor x s)
    (maxim : ∀ x s, comprehendedBy x s → boundedFor x s) :
    ¬ comprehendedBy god soul := fun h => excess _ _ infinite (maxim _ _ h)

/-- III.10.2, arg. 1. Mark 13 refutes universal knowledge of actual occurrences if the statement predicates ignorance of the relevant knower according to the relevant mode. -/
theorem taking_marks_exception_as_ignorance_by_the_human_soul_would_exhibit_an_actual_unknown
    {E : Type}
    (day : E)
    (actual knowsInWord : E → Prop)
    (markSaying : Prop)
    (text : markSaying)
    (future : actual day)
    (reading : markSaying → ¬ knowsInWord day) :
    ¬ (∀ e, actual e → knowsInWord e) := fun all => reading text (all _ future)

/-- III.10.2, ad 1. John attributes creation of all things to the Word, including times. Acts gives a refusal to disclose. The argument here treats the Word’s knowledge, to which Aquinas adds further readings. -/
theorem making_all_times_and_declining_to_disclose_the_hour_are_consistent_with_knowledge_of_the_hour
    {T : Type}
    (hour : T)
    (time made knows discloses : T → Prop)
    (future : time hour)
    (john : ∀ t, time t → made t)
    (maker : ∀ t, made t → knows t)
    (acts : ¬ discloses hour) :
    (knows hour ∧ ¬ discloses hour) ∧ ¬ (∀ t, ¬ discloses t → ¬ knows t) := by
  have h := maker _ (john _ future)
  exact ⟨⟨h,acts⟩,fun all => all _ acts h⟩

/-- III.10.2, arg. 2. Comprehending the principle gives more for God to know. An inference that an actual thing escapes the soul has to place the extra object among actualities. -/
theorem a_larger_range_known_in_the_principle_exhibits_an_unknown_actuality_only_if_the_extra_object_is_actual
    {O : Type}
    (actual godsKnowledge soulsKnowledge : O → Prop)
    (greater : ∃ x, godsKnowledge x ∧ ¬ soulsKnowledge x)
    (rangeRule : ∀ x, godsKnowledge x → ¬ soulsKnowledge x → actual x) :
    ∃ x, actual x ∧ ¬ soulsKnowledge x := by
  obtain ⟨x,d,h⟩ := greater
  exact ⟨x,rangeRule _ d h,h⟩

/-- III.10.2, arg. 3. The objection counts objects to measure knowledge. Its reductio assumes that coincidence of range exhausts equality between two acts. -/
theorem equality_of_extension_equates_the_two_acts_if_every_cognitive_difference_is_extensional
    {O : Type}
    (divine human : O → Prop)
    (equalActs : Prop)
    (different : ¬ equalActs)
    (extensional : (∀ x, divine x ↔ human x) → equalActs) :
    ¬ (∀ x, divine x ↔ human x) := fun h => different (extensional h)

/-- III.10.2, ad 3. Agreement on the actual objects of vision holds alongside the superiority of uncreated light. Unequal clarity distinguishes the acts. -/
theorem equality_in_the_objects_of_vision_leaves_room_for_unequal_clarity_in_the_acts
    {O A D : Type}
    (god soul : A)
    (actual : O → Prop)
    (knows : A → O → Prop)
    (clarity : A → D)
    (vision : ∀ x, actual x → (knows god x ↔ knows soul x))
    (lights : clarity god ≠ clarity soul) :
    (∀ x, actual x → (knows god x ↔ knows soul x)) ∧ god ≠ soul := ⟨vision,fun e => lights (congrArg clarity e)⟩

/-- III.10.2, s. c.. Revelation identifies the Lamb as slain. The gloss reads wisdom as cognition of all things. The inference here leaves the extension of all to the body of the article. -/
theorem the_slain_lamb_identifies_the_recipient_of_the_universal_knowledge_described_in_the_gloss
    {P O : Type}
    (christ : P)
    (slainLamb receivesWisdom : P → Prop)
    (inScope : O → Prop)
    (knows : P → O → Prop)
    (lamb : slainLamb christ)
    (revelation : ∀ p, slainLamb p → receivesWisdom p)
    (gloss : ∀ p x, receivesWisdom p → inScope x → knows p x) :
    receivesWisdom christ ∧ (∀ x, inScope x → knows christ x) := ⟨revelation _ lamb,fun x h => gloss christ x (revelation christ lamb) h⟩

/-- III.10.3, arg. 1. Aristotle’s definition concerns taking quantity successively. To transfer it to knowing, the objection has to treat apprehension as a stage in just such a succession. -/
theorem a_successively_measured_quantity_cannot_be_exhausted_at_a_stage_leaving_something_untaken
    {S O : Type}
    (taken : S → O → Prop)
    (exhausts : S → Prop)
    (outside : ∀ s, ∃ x, ¬ taken s x)
    (completed : ∀ s, exhausts s → ∀ x, taken s x) :
    ¬ (∃ s, exhausts s) := fun ⟨s,h⟩ => (outside s).elim fun x rest => rest (completed _ h x)

/-- III.10.3, ad 1. The knowing intellect apprehends the possible effects in the power from which they proceed. Every finite bound is exceeded by an indexed case known in that one principle. -/
theorem one_known_power_discloses_cases_beyond_each_finite_stage_without_successive_traversal
    (knowsPower : Prop)
    (knows : Nat → Prop)
    (source : knowsPower)
    (intelligibility : ∀ n, knowsPower → knows n) :
    (∀ n, knows n) ∧ (∀ b, ∃ n, b < n ∧ knows n) := Aquinas.KnowledgeInChrist.knowing_potentialities_through_a_single_power knowsPower knows source intelligibility

/-- III.10.3, arg. 2. The objection transfers infinity in the range of known results to the capacity of the knower. The reply examines in what respect infinity is predicated. -/
theorem an_infinite_range_excludes_a_created_knower_if_it_entails_an_infinite_capacity
    (infiniteRange infiniteCapacity createdSoul : Prop)
    (created : createdSoul)
    (limit : createdSoul → ¬ infiniteCapacity)
    (transfer : infiniteRange → infiniteCapacity) :
    ¬ infiniteRange := fun h => limit created (transfer h)

/-- III.10.3, ad 2. Aquinas first compares length and breadth, then considers an inexhaustible multitude of individuals of one species. Their numerical indexes can increase while what they are remains within one species. -/
theorem one_intelligible_species_can_characterize_every_member_of_an_unbounded_indexed_family
    {P K : Type}
    (person : Nat → P)
    (kind : P → K)
    (species : K)
    (human : ∀ n, kind (person n) = species) :
    ∀ b, ∃ n, b < n ∧ kind (person n) = species := fun b => ⟨b+1,Nat.lt_succ_self _,human _⟩

/-- III.10.3, arg. 3. Aquinas tests the objection that nothing can exceed what is infinite. The objection needs infinity in one order to exhaust everything grasped in another. -/
theorem the_exclusion_of_an_infinite_subrange_from_a_larger_divine_range_requires_an_absolute_maximality_principle
    {O : Type}
    (divine human : O → Prop)
    (humanRangeInfinite : Prop)
    (wider : ∃ x, divine x ∧ ¬ human x)
    (maximal : humanRangeInfinite → ∀ x, divine x → human x) :
    ¬ humanRangeInfinite := fun h => wider.elim fun x d => d.2 (maximal h x d.1)

/-- III.10.3, s. c.. First John speaks of propitiation for the whole world. The additional grounds of the inference are its inexhaustible possible scope and the soul’s knowledge of its own power. -/
theorem knowing_ones_power_of_propitiation_discloses_possible_cases_beyond_each_proposed_bound
    {G : Type}
    (possibleCleansing known : G → Prop)
    (beyond : G → Nat → Prop)
    (world : ∀ b, ∃ g, possibleCleansing g ∧ beyond g b)
    (selfKnowledge : ∀ g, possibleCleansing g → known g) :
    ∀ b, ∃ g, known g ∧ beyond g b := fun b => (world b).elim fun g possible => ⟨g,selfKnowledge _ possible.1,possible.2⟩

/-- III.10.4, arg. 1. The analogy of dialectic and demonstration compares different media. A stronger rule is needed for the equality claimed among the blessed. -/
theorem sharing_the_immediate_medium_equates_vision_if_its_perfection_depends_entirely_on_that_medium
    {S M D : Type}
    (christ blessed : S)
    (medium : S → M)
    (grade : S → D)
    (immediacy : medium christ = medium blessed)
    (mediumAlone : ∀ s t, medium s = medium t → grade s = grade t) :
    grade christ = grade blessed := mediumAlone _ _ immediacy

/-- III.10.4, arg. 2. The objection extends Dionysius’s ordering of an angel above a rational soul to the act of seeing the divine essence. -/
theorem the_angelic_order_of_natural_power_ranks_beatific_vision_only_if_the_same_order_governs_the_gift
    {S : Type}
    (angel soul : S)
    (naturallyAbove seesAbove : S → S → Prop)
    (hierarchy : naturallyAbove angel soul)
    (naturalMeasure : ∀ x y, naturallyAbove x y → ¬ seesAbove y x) :
    ¬ seesAbove soul angel := naturalMeasure _ _ hierarchy

/-- III.10.4, ad 2. The angel ranks higher by nature. An act above the capacity of both is measured by a gift of grace and can reverse that ordering. -/
theorem supernatural_vision_can_reverse_the_order_of_angelic_and_human_natural_powers
    {S : Type}
    (angel soul : S)
    (naturallyAbove graceAbove seesAbove : S → S → Prop)
    (nature : naturallyAbove angel soul)
    (grace : graceAbove soul angel)
    (received : ∀ x y, graceAbove x y → seesAbove x y) :
    (naturallyAbove angel soul ∧ seesAbove soul angel) ∧ ¬ (∀ x y, naturallyAbove x y → ¬ seesAbove y x) := by
  have h := received _ _ grace
  exact ⟨⟨nature,h⟩,fun all => all _ _ nature h⟩

/-- III.10.4, arg. 3. The difference between created and divine vision leaves room for a higher grade. An actual superior creature must be found to refute precedence among actual creatures. -/
theorem an_intermediate_possible_grade_defeats_actual_supremacy_only_if_another_creature_realizes_it
    {D S : Type}
    (other : S → Prop)
    (between : D → Prop)
    (realizes : S → D → Prop)
    (surpasses : S → Prop)
    (room : ∃ d, between d)
    (realized : ∀ d, between d → ∃ s, other s ∧ realizes s d)
    (rank : ∀ s d, realizes s d → between d → surpasses s) :
    ∃ s, other s ∧ surpasses s := by
  obtain ⟨d,mid⟩ := room
  obtain ⟨s,h,r⟩ := realized _ mid
  exact ⟨s,h,rank _ _ r mid⟩

/-- III.10.4, ad 3. The reply considers an absolutely possible higher degree and a limit determined by the relation to the union with the Word. The scopes are distinguishable. -/
theorem a_higher_degree_considered_absolutely_can_lie_outside_the_measure_of_this_personal_union
    {D : Type}
    (possible higher inThisUnion : D → Prop)
    (power : ∃ d, possible d ∧ higher d)
    (measure : ∀ d, inThisUnion d → ¬ higher d) :
    (∃ d, possible d ∧ higher d ∧ ¬ inThisUnion d) ∧ ¬ (∀ d, possible d → inThisUnion d) := by
  obtain ⟨d,p,h⟩ := power
  have outside : ¬ inThisUnion d := fun u => measure _ u h
  exact ⟨⟨d,p,h,outside⟩,fun all => outside (all _ p)⟩

/-- III.10.4, s. c.. Ephesians 1 speaks of exaltation above every heavenly order. Aquinas supplies the theological premise that a greater rank in heavenly glory entails more perfect knowledge of God. -/
theorem the_order_of_glory_in_ephesians_gives_an_order_of_vision_on_the_comparative_rule_of_heavenly_glory
    {S : Type}
    (christ : S)
    (other : S → Prop)
    (aboveGlory aboveVision : S → S → Prop)
    (ephesians : ∀ s, other s → aboveGlory christ s)
    (measure : ∀ p q, aboveGlory p q → aboveVision p q) :
    ∀ s, other s → aboveGlory christ s ∧ aboveVision christ s := fun s h => ⟨ephesians s h,measure christ s (ephesians s h)⟩

end Aquinas.ComprehensionAndTheExtentOfBeatificVision
