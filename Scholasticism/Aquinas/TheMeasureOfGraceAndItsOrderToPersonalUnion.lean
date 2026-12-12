import Scholasticism.Aquinas.GiftsOfTheHeadAndTheJudgmentOfProphecy

namespace Aquinas.TheMeasureOfGraceAndItsOrderToPersonalUnion

/-- III.7.9, arg. 1. The objection infers from the derivation of virtues from grace to the possession of each specific habit even when its mode presupposes an imperfect recipient. -/
theorem the_absence_of_faith_would_refute_fullness_if_fullness_entailed_every_habit_in_its_wayfarer_mode
    {V : Type}
    (faith hope : V)
    (derived held : V → Prop)
    (full : Prop)
    (virtues : derived faith ∧ derived hope)
    (distribution : ∀ v, full → derived v → held v)
    (earlier : ¬ held faith ∧ ¬ held hope) :
    ¬ full := fun h => earlier.1 (distribution _ h virtues.1)

/-- III.7.9, arg. 2. The objection relies on the case in which grace justifies the ungodly to make prior impiety necessary for its operation in all cases. -/
theorem making_prior_impiety_necessary_for_operating_grace_would_exclude_its_fullness_in_the_sinless_subject
    (full operative onceImpious : Prop)
    (division : full → operative)
    (restricted : operative → onceImpious)
    (sinless : ¬ onceImpious) :
    ¬ full := fun f => sinless (restricted (division f))

/-- III.7.9, arg. 3. James identifies the origin of a perfect gift. A limit excluding fullness would have to follow from a further rule about how creatures receive gifts. -/
theorem the_objection_from_james_makes_descent_from_the_giver_a_restriction_on_the_recipients_measure
    {G : Type}
    (perfectGift fromAbove partialReceipt fullReceipt : G → Prop)
    (james : ∀ g, perfectGift g → fromAbove g)
    (limit : ∀ g, fromAbove g → partialReceipt g)
    (excluded : ∀ g, partialReceipt g → ¬ fullReceipt g) :
    ∀ g, perfectGift g → ¬ fullReceipt g := fun g h => excluded g (limit g (james g h))

/-- III.7.9, s. c.. John 1:14 gives both fullness predicates to the individual whose glory is witnessed. Applying the text to the incarnate person requires identity of the referent. -/
theorem johns_witness_attributes_the_joint_predicates_of_grace_and_truth_to_the_incarnate_word
    {P : Type}
    (witnessed christ : P)
    (grace truth : P → Prop)
    (john : grace witnessed ∧ truth witnessed)
    (wordMadeFlesh : witnessed = christ) :
    grace christ ∧ truth christ := wordMadeFlesh ▸ john

/-- III.7.10, arg. 1. Luke and Acts give examples of people called full of grace in addition to Christ. A common predicate on distinct subjects refutes an exclusive predication in that sense. -/
theorem mary_and_stephen_are_counterexamples_to_uniqueness_if_fullness_is_read_univocally
    {P : Type}
    (christ mary stephen : P)
    (full : P → Prop)
    (luke : full mary)
    (acts : full stephen)
    (virgin : mary ≠ christ)
    (martyr : stephen ≠ christ) :
    (full mary ∧ full stephen ∧ stephen ≠ christ) ∧ ¬ (∀ p, full p → p = christ) := ⟨⟨luke,acts,martyr⟩,fun all => virgin (all _ luke)⟩

/-- III.7.10, arg. 2. Paul prays for others to be filled. If that prayer can be fulfilled of a distinct recipient in the same sense, exclusivity of that shared predicate fails. -/
theorem the_ephesian_prayer_conflicts_with_exclusivity_if_it_is_granted_in_the_very_same_sense_of_fullness
    {P : Type}
    (christ recipient : P)
    (fulfillmentAt : P → Prop)
    (full : P → Prop)
    (other : recipient ≠ christ)
    (possibleFulfillment : fulfillmentAt recipient)
    (sense : ∀ p, fulfillmentAt p → full p) :
    ¬ (∀ p, full p → p = christ) := fun unique => other (unique _ (sense _ possibleFulfillment))

/-- III.7.10, arg. 3. The objection reads Gregory on the shared good of the heavenly homeland. Reversing that correspondence for the individual wayfarer requires its own premise. -/
theorem the_comparison_with_glory_requires_transferring_shared_goods_back_to_each_wayfarers_fullness
    {P : Type}
    (wayfarer blessedFull fullOnWay : P → Prop)
    (destination : ∀ p, wayfarer p → blessedFull p)
    (transport : ∀ p, wayfarer p → blessedFull p → fullOnWay p) :
    ∀ p, wayfarer p → fullOnWay p := fun p h => transport p h (destination p h)

/-- III.7.10, s. c.. The counterauthority qualifies John’s fullness by the Only-Begotten. Uniqueness of the person bearing the latter title is transferable to fullness in that qualified sense. -/
theorem uniqueness_of_fullness_follows_from_unique_sonship_only_when_the_predicate_is_tied_to_that_sonship
    {P : Type}
    (christ : P)
    (onlyBegotten fullAsSon : P → Prop)
    (john : fullAsSon christ)
    (respect : ∀ p, fullAsSon p → onlyBegotten p)
    (uniqueSon : ∀ p, onlyBegotten p → p = christ) :
    fullAsSon christ ∧ (∀ p, fullAsSon p → p = christ) := ⟨john,fun p f => uniqueSon p (respect p f)⟩

/-- III.7.10, ad 3. The reply separates goods shared by all in the homeland or on the way from particular excellences. The shared possession is compatible with a difference of gifts. -/
theorem participating_in_the_common_good_of_glory_does_not_distribute_every_particular_prerogative_to_every_saint
    {P G : Type}
    (one another : P)
    (common special : G)
    (holds : P → G → Prop)
    (communion : ∀ p, holds p common)
    (distinction : holds one special ∧ ¬ holds another special) :
    (holds one common ∧ holds another common) ∧ ¬ (∀ p q g, holds p g → holds q g) := ⟨⟨communion _,communion _⟩,fun equal => distinction.2 (equal _ _ _ distinction.1)⟩

/-- III.7.11, arg. 1. The argument starts from John 3:34 and interprets absence of measure without restriction. The inference to infinite being depends on that interpretation. -/
theorem johns_without_measure_entails_infinity_in_being_only_if_the_two_expressions_have_the_same_scope
    {G : Type}
    (gift : G)
    (withoutMeasure unboundedBeing finiteBeing : G → Prop)
    (john : withoutMeasure gift)
    (reading : ∀ g, withoutMeasure g → unboundedBeing g)
    (opposition : ∀ g, unboundedBeing g → ¬ finiteBeing g) :
    ¬ finiteBeing gift := opposition _ (reading _ john)

/-- III.7.11, arg. 2. First John speaks of the sins of the whole world. The objection moves from that extension to infinite power and then to the infinite essence of the created gift. -/
theorem worldwide_reach_entails_an_infinite_created_essence_only_if_both_transitions_from_effect_to_cause_are_granted
    (universalReach limitlessPower infiniteEssence : Prop)
    (john : universalReach)
    (effects : universalReach → limitlessPower)
    (seat : limitlessPower → infiniteEssence) :
    infiniteEssence := seat (effects john)

/-- III.7.11, arg. 3. The objection supposes that for any two finite degrees an addition to the smaller can reach the larger. Its conclusion about Christ requires the two degrees to belong to that comparison. -/
theorem gregorys_reading_of_job_excludes_an_equal_attainment_and_so_challenges_the_assumed_common_scale
    (finiteInChrist commonScale attainable : Prop)
    (placement : finiteInChrist → commonScale)
    (addition : commonScale → attainable)
    (job : ¬ attainable) :
    ¬ finiteInChrist := fun f => job (addition (placement f))

/-- III.7.11, s. c.. The minor premise places habitual grace among created things. The inference from Wisdom 11 concerns the being of the habit under that classification. -/
theorem wisdoms_number_weight_and_measure_establish_finitude_for_the_created_habit_in_the_soul
    {G : Type}
    (habit : G)
    (created measured finiteBeing : G → Prop)
    (subject : created habit)
    (wisdom : ∀ g, created g → measured g)
    (limit : ∀ g, measured g → finiteBeing g) :
    created habit ∧ finiteBeing habit := ⟨subject,limit _ (wisdom _ subject)⟩

/-- III.7.11, ad 1. Augustine exemplifies measure by one receiving wisdom and another knowledge. In the habitual reading of John a specific gift missing from one recipient can be present in Christ as universal source. -/
theorem the_division_of_gifts_in_augustines_reading_of_measure_concerns_range_rather_than_a_numerical_size_of_the_habit
    {P G : Type}
    (christ other : P)
    (wisdom knowledge : G)
    (has : P → G → Prop)
    (complete : ∀ g, has christ g)
    (distributed : has other wisdom ∧ ¬ has other knowledge) :
    (has christ wisdom ∧ has christ knowledge) ∧ (has other wisdom ∧ ¬ has other knowledge) ∧ other ≠ christ := ⟨⟨complete _,complete _⟩,distributed,fun e => distributed.2 (e ▸ complete knowledge)⟩

/-- III.7.11, ad 2. The reply appeals both to the unrestricted reach attributed to grace and to the divine person with whom the soul is united. Inferring infinite being for the created habit from the effect alone omits these distinctions. -/
theorem the_unbounded_effect_can_have_the_person_as_principal_without_requiring_the_habit_itself_to_be_infinite_in_being
    {P G : Type}
    (word : P)
    (grace : G)
    (united : G → P → Prop)
    (universalRange finiteBeing worldwideEffect : G → Prop)
    (union : united grace word)
    (scope : universalRange grace)
    (subject : finiteBeing grace)
    (agency : ∀ g, united g word → universalRange g → worldwideEffect g) :
    worldwideEffect grace ∧ ¬ (∀ g, worldwideEffect g → ¬ finiteBeing g) := by
  have e := agency _ union scope
  exact ⟨e,fun all => all _ e subject⟩

/-- III.7.12, arg. 1. Every finite mathematical size admits addition. Applying that fact to the habit requires treating an arithmetically larger candidate as a possible state of this subject. -/
theorem the_arithmetic_argument_for_growth_needs_the_next_quantity_to_be_an_admissible_degree_of_this_form
    {D : Type}
    (current : D)
    (larger : D → D → Prop)
    (admissible : D → Prop)
    (addition : ∃ d, larger d current)
    (translation : ∀ d, larger d current → admissible d) :
    ∃ d, larger d current ∧ admissible d := by
  obtain ⟨d,h⟩ := addition
  exact ⟨d,h,translation d h⟩

/-- III.7.12, arg. 2. The objection assigns every increase to divine power in light of 2 Corinthians 9. Its appeal to that power still requires that a greater gift be an increase of this same grace. -/
theorem unlimited_power_to_give_more_issues_in_an_increase_in_this_gift_only_with_identity_of_the_recipient_and_end
    {G : Type}
    (current : G)
    (greater canGive : G → Prop)
    (increases : G → G → Prop)
    (omnipotence : ∃ g, greater g ∧ canGive g)
    (identityOfIncrease : ∀ g, greater g → canGive g → increases g current) :
    ∃ g, increases g current := by
  obtain ⟨g,high,give⟩ := omnipotence
  exact ⟨g,identityOfIncrease g high give⟩

/-- III.7.12, arg. 3. Luke 2:52 describes progress in grace and wisdom with advancing age. The objection must identify this report as increase in an already possessed habitual degree. -/
theorem the_report_of_growth_in_luke_requires_identifying_the_subject_of_growth_with_the_inward_habit
    {T : Type}
    (early later : T)
    (progress increaseOfHabit : T → T → Prop)
    (luke : progress early later)
    (reading : ∀ a b, progress a b → increaseOfHabit a b) :
    ∃ a b, progress a b ∧ increaseOfHabit a b := ⟨early,later,luke,reading _ _ luke⟩

/-- III.7.12, s. c.. John brings fullness together with the Only-Begotten. A rule comparing possible increases of grace to a higher end supplies the bridge to maximality. -/
theorem fullness_relative_to_the_maximal_personal_end_excludes_a_greater_degree_only_under_the_correspondence_to_that_end
    {E G : Type}
    (unionEnd : E)
    (current : G)
    (higher : E → E → Prop)
    (larger : G → G → Prop)
    (highestEnd : ∀ e, ¬ higher e unionEnd)
    (corresponds : ∀ g, larger g current → ∃ e, higher e unionEnd) :
    ¬ (∃ g, larger g current) := fun ⟨g,h⟩ => (corresponds g h).elim fun e high => highestEnd e high

/-- III.7.12, ad 2. The reply distinguishes producing a greater good without qualification from directing the grace for personal union to a greater end. The two comparisons have different domains. -/
theorem divine_power_can_make_something_better_while_no_higher_end_remains_for_this_grace
    {X E : Type}
    (habit other : X)
    (personalUnion : E)
    (better : X → X → Prop)
    (higher : E → E → Prop)
    (couldMake : X → Prop)
    (power : couldMake other ∧ better other habit)
    (unsurpassed : ∀ e, ¬ higher e personalUnion) :
    (∃ x, couldMake x ∧ better x habit) ∧ ¬ (∃ e, higher e personalUnion) := ⟨⟨other,power⟩,fun ⟨e,h⟩ => unsurpassed e h⟩

/-- III.7.13, arg. 1. The objection reads Augustine’s same grace numerically of the grace of union and habitual grace. Strict priority then fails by irreflexivity. -/
theorem identifying_the_two_gifts_numerically_would_preclude_explanatory_priority_between_them
    {G : Type}
    (unionGrace habit : G)
    (before : G → G → Prop)
    (identifies : unionGrace = habit)
    (strict : ∀ g, ¬ before g g) :
    ¬ before unionGrace habit := fun h => strict _ (identifies ▸ h)

/-- III.7.13, arg. 2. The objection assimilates the grant of habitual grace to preparations in the process of generation. That classification is the premise which gives explanatory priority. -/
theorem the_disposition_objection_places_grace_before_union_if_it_is_an_antecedent_disposition_for_that_union
    {G : Type}
    (habit union : G)
    (prepares prior : G → G → Prop)
    (classification : prepares habit union)
    (generation : ∀ x y, prepares x y → prior x y)
    (asymmetric : ∀ x y, prior x y → ¬ prior y x) :
    prior habit union ∧ ¬ prior union habit := by
  have h := generation _ _ classification
  exact ⟨h,asymmetric _ _ h⟩

/-- III.7.13, arg. 3. The first gift is common to other persons; personal union belongs to Christ. The argument adopts an unrestricted priority of common over proper. -/
theorem priority_of_the_common_would_order_the_two_graces_only_under_a_single_rule_extending_across_their_kinds
    {G : Type}
    (habit union : G)
    (common proper : G → Prop)
    (prior : G → G → Prop)
    (shared : common habit)
    (uniqueGift : proper union)
    (extension : ∀ x y, common x → proper y → prior x y) :
    prior habit union := extension _ _ shared uniqueGift

/-- III.7.13, s. c.. Isaiah 42 names first the reception of the servant and then the putting of the Spirit upon him. Taking the former as union and the latter as habitual grace requires the theological reading of the sequence. -/
theorem the_sequence_in_isaiah_yields_explanatory_priority_only_with_an_interpretation_of_both_clauses_and_their_order
    {C G : Type}
    (first second : C)
    (union habit : G)
    (means : C → G)
    (precedes : C → C → Prop)
    (prior : G → G → Prop)
    (textOrder : precedes first second)
    (assumption : means first = union)
    (spirit : means second = habit)
    (reading : ∀ x y, precedes x y → prior (means x) (means y)) :
    prior union habit := assumption ▸ spirit ▸ reading _ _ textOrder

/-- III.7.13, ad 1. Augustine compares the unearned origin of becoming a Christian and of this man being Christ from the beginning. Aquinas applies sameness to the free divine will giving the benefits. -/
theorem the_same_gratuitous_giver_can_effect_an_unmerited_christian_calling_and_an_unmerited_personal_union_without_identical_effects
    {G E : Type}
    (will : G)
    (calling union : E)
    (bestows : G → E → Prop)
    (merited : E → Prop)
    (oneSource : bestows will calling ∧ bestows will union)
    (free : ∀ e, bestows will e → ¬ merited e)
    (distinct : calling ≠ union) :
    (¬ merited calling ∧ ¬ merited union) ∧ ¬ (∀ e f, bestows will e → bestows will f → e = f) := ⟨⟨free _ oneSource.1,free _ oneSource.2⟩,fun all => distinct (all _ _ oneSource.1 oneSource.2)⟩

/-- III.7.13, ad 2. Aquinas compares the heat which prepares material for fire with heat flowing from a fire already established. In the Incarnation the union is granted from the outset. III.6.6 excludes its ensuing perfection as its own antecedent. -/
theorem the_habit_following_an_already_achieved_personal_union_cannot_be_its_prior_disposition_in_the_same_order
    {G : Type}
    (personalEnd unionGrace habit : G)
    (before : G → G → Prop)
    (strict : ∀ x, ¬ before x x)
    (transitive : ∀ x y z, before x y → before y z → before x z)
    (identity : unionGrace = personalEnd)
    (consequence : before personalEnd habit) :
    ¬ before unionGrace personalEnd ∧ ¬ before habit personalEnd := Aquinas.OrderOfAssumption.grace_as_term_and_as_consequence_cannot_mediate personalEnd unionGrace habit before strict transitive identity consequence

/-- III.7.13, ad 3. The common-before-proper rule assumes a shared genus and a determination by addition. A unique principle causing a common gift supplies a counterexample to the unrestricted order. -/
theorem the_common_quality_can_depend_on_a_unique_principle_that_does_not_fall_with_it_under_one_genus
    {G : Type}
    (habit union : G)
    (common specific : G → Prop)
    (sourceOf prior : G → G → Prop)
    (shared : common habit)
    (unique : specific union)
    (origin : sourceOf union habit)
    (dependence : ∀ x y, sourceOf x y → prior x y)
    (asymmetric : ∀ x y, prior x y → ¬ prior y x) :
    prior union habit ∧ ¬ (∀ x y, common x → specific y → prior x y) := by
  have h := dependence _ _ origin
  exact ⟨h,fun all => asymmetric _ _ h (all _ _ shared unique)⟩

end Aquinas.TheMeasureOfGraceAndItsOrderToPersonalUnion
