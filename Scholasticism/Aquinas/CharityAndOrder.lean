import Scholasticism.Aquinas.CharityAndItsObjects

namespace Aquinas.CharityAndOrder

/-- II-II.26.1, co.. Comparing degrees of proximity to the source of beatitude induces a transitive comparison among things loved for that end. -/
theorem an_order_of_love_can_be_induced_by_relation_to_one_principle
    {P R : Type}
    (proximity : P → R)
    (atLeast : R → R → Prop)
    (a b c : P)
    (first : atLeast (proximity a) (proximity b))
    (second : atLeast (proximity b) (proximity c))
    (ordered : ∀ x y z, atLeast x y → atLeast y z → atLeast x z) :
    atLeast (proximity a) (proximity c) := ordered (proximity a) (proximity b) (proximity c) first second

/-- II-II.26.2, co.. When one loves a fellow participant in relation to the source that communicates the good, that source is prior in this reason for love. -/
theorem the_source_of_beatitude_has_priority_over_a_fellow_participant
    {P : Type}
    (receivesFrom lovedFor : P → P → Prop)
    (prior : P → P → Prop)
    (neighbor god : P)
    (participation : receivesFrom neighbor god)
    (fellowship : ∀ a b, receivesFrom a b → lovedFor a b)
    (order : ∀ a b, lovedFor a b → prior b a) :
    prior god neighbor := order neighbor god (fellowship neighbor god participation)

/-- II-II.26.3, co.. A participant’s own beatitude is referred to the common good as its source and therefore cannot displace that source as the final reason for love. -/
theorem the_common_good_has_priority_even_for_a_participant_in_it
    {G : Type}
    (groundedIn prior : G → G → Prop)
    (ownBeatitude commonGood : G)
    (part : groundedIn ownBeatitude commonGood)
    (priority : ∀ x y, groundedIn x y → prior y x)
    (asymmetry : ∀ x y, prior x y → ¬ prior y x) :
    ¬ prior ownBeatitude commonGood := asymmetry commonGood ownBeatitude (priority ownBeatitude commonGood part)

/-- II-II.26.4, co.. A means that itself constitutes a culpable withdrawal from beatitude cannot qualify as a charitable choice for rescuing another. -/
theorem rescuing_a_neighbor_does_not_warrant_rejecting_ones_own_final_good
    {A : Type}
    (rescueAim rejectsBeatitude allowableByCharity : A → Prop)
    (means : A)
    (neighbor : rescueAim means)
    (fault : rejectsBeatitude means)
    (integrity : ∀ a, allowableByCharity a → ¬ rejectsBeatitude a) :
    rescueAim means ∧ ¬ allowableByCharity means := ⟨neighbor, fun h => integrity means h fault⟩

/-- II-II.26.5, co.. The neighbor participates in beatitude as a subject, whereas one’s body shares the good by its effects, yielding the stated priority concerning the neighbor’s spiritual good. -/
theorem participation_in_person_has_priority_over_a_derived_bodily_good
    {G : Type}
    (personal derivative : G → Prop)
    (greaterGround : G → G → Prop)
    (spiritual bodily : G)
    (participant : personal spiritual)
    (overflow : derivative bodily)
    (dependence : ∀ x y, personal x → derivative y → greaterGround x y) :
    greaterGround spiritual bodily := dependence spiritual bodily participant overflow

/-- II-II.26.6, co.. Two neighbors can each be wished beatitude while standing at different distances from the lover. -/
theorem equal_goodwill_in_one_respect_allows_unequal_nearness_in_another
    {P R : Type}
    (wishedBeatitude : P → Prop)
    (nearness : P → R)
    (nearer farther : P)
    (sameEnd : wishedBeatitude nearer ∧ wishedBeatitude farther)
    (distance : nearness nearer ≠ nearness farther) :
    ¬ (∀ x y, wishedBeatitude x → wishedBeatitude y → nearness x = nearness y) := fun h => distance (h nearer farther sameEnd.1 sameEnd.2)

/-- II-II.26.7, co.. One may wish a greater good to a better person while loving a closer person more intensely, so these comparisons can run in opposite directions. -/
theorem the_good_wished_and_the_intensity_of_loving_are_different_comparisons
    {P : Type}
    (greaterWished greaterIntensity : P → P → Prop)
    (better closer : P)
    (good : greaterWished better closer)
    (attachment : greaterIntensity closer better)
    (asymmetric : ∀ x y, greaterIntensity x y → ¬ greaterIntensity y x) :
    ¬ (∀ x y, greaterWished x y → greaterIntensity x y) := fun h => asymmetric closer better attachment (h better closer good)

/-- II-II.26.8, co.. The closer kinship of one person and the closer civic relation of another can generate different priorities under different offices. -/
theorem the_office_of_a_relationship_can_change_which_claim_is_prior
    {P O : Type}
    (priorIn : O → P → P → Prop)
    (kin citizen : P)
    (family civic : O)
    (one : priorIn family kin citizen)
    (other : priorIn civic citizen kin)
    (asymmetry : ∀ office x y, priorIn office x y → ¬ priorIn office y x) :
    family ≠ civic := fun h => asymmetry civic citizen kin other (h ▸ one)

/-- II-II.26.9, co.. In Aquinas’s account of parental affection, earlier beginnings can increase duration, and duration can strengthen attachment. -/
theorem a_parents_earlier_love_can_explain_a_difference_of_intensity
    {L : Type}
    (beginsBefore lastsLonger stronger : L → L → Prop)
    (parental filial : L)
    (earlier : beginsBefore parental filial)
    (time : ∀ x y, beginsBefore x y → lastsLonger x y)
    (attachment : ∀ x y, lastsLonger x y → stronger x y) :
    stronger parental filial := attachment parental filial (time parental filial earlier)

/-- II-II.26.10, co.. Aquinas’s comparison between parents depends on an assigned priority among generative causes and a rule that transfers this priority to love under that description. -/
theorem the_historical_parental_comparison_is_qualified_by_the_ground_used
    {P : Type}
    (higherGenerativeCause priorAsOrigin : P → P → Prop)
    (father mother : P)
    (historicalGeneration : higherGenerativeCause father mother)
    (role : ∀ x y, higherGenerativeCause x y → priorAsOrigin x y)
    (asymmetry : ∀ x y, priorAsOrigin x y → ¬ priorAsOrigin y x) :
    priorAsOrigin father mother ∧ ¬ priorAsOrigin mother father := ⟨role father mother historicalGeneration, asymmetry father mother (role father mother historicalGeneration)⟩

/-- II-II.26.11, co.. The priority of reverence due to an origin and the priority of union in marriage measure different relations. -/
theorem reverence_for_parents_and_intimate_union_with_a_spouse_can_coexist
    {P : Type}
    (greaterReverence closerUnion : P → P → Prop)
    (parent spouse : P)
    (origin : greaterReverence parent spouse)
    (oneFlesh : closerUnion spouse parent)
    (asymmetric : ∀ x y, closerUnion x y → ¬ closerUnion y x) :
    greaterReverence parent spouse ∧ ¬ closerUnion parent spouse := ⟨origin, asymmetric spouse parent oneFlesh⟩

/-- II-II.26.12, co.. Aquinas adduces labor spent actively creating a benefit as one reason givers can form the stronger attachment. -/
theorem the_effort_of_benefiting_another_explains_one_asymmetry_of_affection
    {A : Type}
    (investsMoreEffort valuesFruitMore : A → A → Prop)
    (giver receiver : A)
    (work : investsMoreEffort giver receiver)
    (attachment : ∀ x y, investsMoreEffort x y → valuesFruitMore x y)
    (unequal : ∀ x, ¬ valuesFruitMore x x) :
    giver ≠ receiver ∧ valuesFruitMore giver receiver := ⟨fun h => unequal receiver (h ▸ attachment giver receiver work), attachment giver receiver work⟩

/-- II-II.26.13, co.. An honorable earthly relation can remain a reason for love in beatitude while nearness to God has overriding weight. -/
theorem retaining_an_honest_reason_for_love_is_compatible_with_a_higher_priority
    {R : Type}
    (retained : R → Prop)
    (overrides : R → R → Prop)
    (kinship nearnessToGod : R)
    (continuity : retained kinship)
    (firstReason : overrides nearnessToGod kinship)
    (distinction : ∀ r, ¬ overrides r r) :
    retained kinship ∧ nearnessToGod ≠ kinship := ⟨continuity, fun h => distinction kinship (h ▸ firstReason)⟩

end Aquinas.CharityAndOrder
