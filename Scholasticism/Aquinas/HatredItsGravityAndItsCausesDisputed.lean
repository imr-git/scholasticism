import Scholasticism.Aquinas.HatredAndTheDescriptionOfItsObjectDisputed

namespace Aquinas.HatredItsGravityAndItsCausesDisputed

/-- II-II.34.4, arg. 1. The objector takes First John 3 on hatred of a brother as transferring the gravity of homicide across the scriptural identification. -/
theorem the_argument_from_first_john_requires_its_moral_identification_to_preserve_the_relevant_rank
    {A R : Type}
    (rank : A → R)
    (gravest : R → Prop)
    (hatred homicide : A)
    (reading : rank hatred = rank homicide)
    (comparison : gravest (rank homicide)) :
    gravest (rank hatred) := reading.symm ▸ comparison

/-- II-II.34.4, arg. 2. The objection takes service of a neighbor to be ordered to love and then reverses the ranking for opposite acts. -/
theorem the_inference_from_love_as_the_end_of_service_uses_a_reversal_rule_for_opposites
    {A : Type}
    (orderedTo better worse : A → A → Prop)
    (opposite : A → A)
    (service love : A)
    (endOfService : orderedTo service love)
    (higherEnd : ∀ a b, orderedTo a b → better b a)
    (polarity : ∀ a b, better a b → worse (opposite a) (opposite b)) :
    worse (opposite love) (opposite service) := polarity love service (higherEnd service love endOfService)

/-- II-II.34.4, s. c. 1. The first opposing argument cites Augustine on harm, counts the loss suffered by the neighbor, and obtains a counterexample to maximality on that measure. -/
theorem augustines_criterion_of_harm_can_rank_an_external_injury_above_the_unexpressed_hatred
    {A : Type}
    (moreLoss worseForRecipient : A → A → Prop)
    (injury hatred : A)
    (exampleOfLoss : moreLoss injury hatred)
    (criterion : ∀ a b, moreLoss a b → worseForRecipient a b) :
    ¬ (∀ a, ¬ worseForRecipient a hatred) := fun h => h injury (criterion injury hatred exampleOfLoss)

/-- II-II.34.4, s. c. 2. The second opposing text compares interior movements and exterior transgressions in a commentary on Matthew. Application to hatred uses its classification as an interior movement. -/
theorem the_second_opposing_argument_locates_hatred_among_interior_movements_in_the_comparison_attributed_to_chrysostom
    {A : Type}
    (interior external : A → Prop)
    (lighterOnThisReading : A → A → Prop)
    (hatred homicide : A)
    (interiorHatred : interior hatred)
    (externalHarm : external homicide)
    (commentary : ∀ a b, interior a → external b → lighterOnThisReading a b) :
    lighterOnThisReading hatred homicide := commentary hatred homicide interiorHatred externalHarm

/-- II-II.34.4, ad arg.. Aquinas answers the preceding arguments together by distinguishing disorder in the will from harm to the recipient. His two comparisons refute a single unconditional transfer. -/
theorem the_two_rankings_used_in_the_objections_cannot_be_identified_when_they_reverse_a_pair
    {A : Type}
    (worseInWill greaterHarm : A → A → Prop)
    (hatred injury : A)
    (interior : worseInWill hatred injury)
    (exterior : greaterHarm injury hatred)
    (strictOrder : ∀ a b, greaterHarm a b → ¬ greaterHarm b a) :
    ¬ (∀ a b, worseInWill a b → greaterHarm a b) := Aquinas.CharityAndHatred.the_disorder_of_a_will_and_the_harm_suffered_follow_different_comparisons worseInWill greaterHarm hatred injury interior exterior strictOrder

/-- II-II.34.5, arg. 1. The objector treats the relation of virtue to its contrary as preserving the priority of a virtue that is a source of other virtues. -/
theorem the_objection_from_charitys_priority_transfers_generative_priority_to_its_direct_opposite
    {V F : Type}
    (principal : V → Prop)
    (capital : F → Prop)
    (opposite : V → F)
    (charity : V)
    (motherOfVirtues : principal charity)
    (transfer : ∀ v, principal v → capital (opposite v)) :
    capital (opposite charity) := transfer charity motherOfVirtues

/-- II-II.34.5, arg. 2. Romans 7 supplies the connection between passions and sin, and the objection adds an order-preserving rule to pass from the priority of hatred among passions to a capital vice. -/
theorem the_objection_from_romans_seeks_a_correspondence_between_priority_among_passions_and_priority_among_vices
    {P V : Type}
    (priorPassion : P → Prop)
    (followsPassion : V → P → Prop)
    (capital : V → Prop)
    (passion : P)
    (vice : V)
    (passionOrder : priorPassion passion)
    (inclination : followsPassion vice passion)
    (orderTransfer : ∀ v p, followsPassion v p → priorPassion p → capital v) :
    capital vice := orderTransfer vice passion inclination passionOrder

/-- II-II.34.5, arg. 3. The objector moves from the primacy of hatred in relation to evil to its status as a source among vices. -/
theorem taking_moral_evil_as_the_object_of_hatred_would_establish_capital_status_only_with_an_extra_causal_rule
    {V : Type}
    (primaryRegardingEvil usualSource capital : V → Prop)
    (hatred : V)
    (respectOfObject : primaryRegardingEvil hatred)
    (proposedLink : ∀ v, primaryRegardingEvil v → usualSource v)
    (causalMeaning : ∀ v, usualSource v → capital v) :
    capital hatred := causalMeaning hatred (proposedLink hatred respectOfObject)

/-- II-II.34.5, s. c.. Gregory’s enumeration supplies the opposing argument. Its inference depends on treating the enumeration as exhaustive for capital vices. -/
theorem gregorys_omission_of_hatred_excludes_it_when_his_enumeration_exhausts_the_capital_vices
    {V : Type}
    (enumerated capital : V → Prop)
    (hatred : V)
    (listOfSeven : ¬ enumerated hatred)
    (exhaustive : ∀ v, capital v → enumerated v) :
    ¬ capital hatred := fun h => listOfSeven (exhaustive hatred h)

/-- II-II.34.5, ad 1. Aquinas applies Aristotle’s natural ordering to virtue. The reversal between formation and dissolution blocks the objection’s inference from the priority of charity. -/
theorem the_natural_priority_of_love_makes_its_loss_later_in_the_order_of_dissolution
    {V : Type}
    (priorFormation laterLoss : V → V → Prop)
    (naturalLove lesser : V)
    (root : priorFormation naturalLove lesser)
    (reversal : ∀ x y, priorFormation x y → laterLoss x y)
    (strictOrder : ∀ x y, laterLoss x y → ¬ laterLoss y x) :
    ¬ laterLoss lesser naturalLove := Aquinas.CharityAndHatred.what_is_lost_last_need_not_initiate_the_loss_of_virtue priorFormation laterLoss naturalLove lesser root reversal strictOrder

/-- II-II.34.5, ad 2. Aquinas takes aversion to what harms nature as an original passion. He reads opposition to a connatural good as evidence of an already disordered appraisal. -/
theorem aversion_to_a_natural_harm_and_aversion_to_a_connatural_good_presuppose_different_conditions
    {O : Type}
    (naturalGood naturallyHarmful hated : O → Prop)
    (requiresCorruption : O → Prop)
    (health injury : O)
    (goodHealth : naturalGood health)
    (unnaturalAversion : hated health)
    (harm : naturallyHarmful injury)
    (corruption : ∀ x, naturalGood x → hated x → requiresCorruption x)
    (originalRecoil : ∀ x, naturallyHarmful x → ¬ requiresCorruption x) :
    requiresCorruption health ∧ ¬ requiresCorruption injury := ⟨corruption health goodHealth unnaturalAversion, originalRecoil injury harm⟩

/-- II-II.34.5, ad 3. Aquinas distinguishes what is really contrary to a natural good from something genuinely good judged evil by a corrupted appetite. -/
theorem apparent_evil_can_be_a_real_connatural_good_and_so_fails_to_entail_true_evil
    {O : Type}
    (trueGood appearsEvil trueEvil : O → Prop)
    (object : O)
    (naturalGood : trueGood object)
    (mistakenAppraisal : appearsEvil object)
    (opposition : ∀ x, trueGood x → ¬ trueEvil x) :
    ¬ (∀ x, appearsEvil x → trueEvil x) := fun h => opposition object naturalGood (h object mistakenAppraisal)

/-- II-II.34.6, arg. 1. The objector reads sorrow at the presence of a hated evil as putting hatred before sorrow and excludes the reverse order by assuming causal asymmetry. -/
theorem the_objection_from_the_presence_of_a_hated_evil_assumes_one_exclusive_order_of_affective_causation
    {P : Type}
    (causes : P → P → Prop)
    (hatred enviousSorrow : P)
    (firstOrder : causes hatred enviousSorrow)
    (exclusiveOrder : ∀ p q, causes p q → ¬ causes q p) :
    ¬ causes enviousSorrow hatred := exclusiveOrder hatred enviousSorrow firstOrder

/-- II-II.34.6, arg. 2. The objector invokes Aristotle on envy of peers, then treats the order from neighbor to God as requiring direct envy of God. -/
theorem the_argument_from_the_remoteness_of_god_requires_envy_to_address_the_ultimate_object_directly
    {O : Type}
    (proximate envied : O → Prop)
    (envyExplainsHatredOf : O → Prop)
    (god neighbor : O)
    (remoteness : ¬ proximate god)
    (peers : ∀ x, envied x → proximate x)
    (proposedTransfer : envyExplainsHatredOf neighbor → envied god) :
    ¬ envyExplainsHatredOf neighbor := fun h => remoteness (peers god (proposedTransfer h))

/-- II-II.34.6, arg. 3. The objector cites Augustine’s rule and adds uniqueness of cause. The latter assumption does the work of excluding envy. -/
theorem augustines_observation_that_anger_grows_into_hatred_excludes_envy_only_if_causes_are_unique
    {C : Type}
    (producesHatred : C → Prop)
    (anger envy : C)
    (augustine : producesHatred anger)
    (uniqueCause : ∀ x y, producesHatred x → producesHatred y → x = y)
    (distinct : anger ≠ envy) :
    ¬ producesHatred envy := fun h => distinct (uniqueCause anger envy augustine h)

/-- II-II.34.6, s. c.. Gregory supplies the claim that hatred arises from envy. Existence of a source follows without an exclusivity condition. -/
theorem gregorys_genealogy_gives_hatred_a_source_in_envy_without_requiring_uniqueness_of_cause
    {V : Type}
    (givesRiseTo : V → V → Prop)
    (envy hatred : V)
    (gregory : givesRiseTo envy hatred) :
    ∃ v, givesRiseTo v hatred := ⟨envy, gregory⟩

/-- II-II.34.6, ad 1. The prior ordering of love, desire, and joy supplies one chain. A further act of love can follow delight in attaining the beloved good, without reversing the earlier temporal comparison. -/
theorem the_order_from_love_to_joy_and_the_move_from_joy_to_renewed_love_can_both_hold
    (nextLove : Nat)
    (reflection : Aquinas.MoralPassionOrder.stage .joy < nextLove) :
    Aquinas.MoralPassionOrder.stage .love < nextLove := Nat.lt_trans (Nat.lt_trans Aquinas.MoralPassionOrder.love_desire_enjoyment.1 Aquinas.MoralPassionOrder.love_desire_enjoyment.2) reflection

/-- II-II.34.6, ad 2. The reply distinguishes the order of goods received from God and the order of aversion beginning with a particular effect. It ascribes the latter causation to envy by consequence. -/
theorem envy_of_a_neighbor_can_be_an_indirect_cause_of_aversion_to_god_apprehended_in_an_effect
    {C : Type}
    (reaches : C → C → Prop)
    (envy neighborHatred divineAversion : C)
    (immediate : reaches envy neighborHatred)
    (throughEffect : reaches neighborHatred divineAversion)
    (mediated : ∀ x y z, reaches x y → reaches y z → reaches x z) :
    reaches envy divineAversion := mediated envy neighborHatred divineAversion immediate throughEffect

/-- II-II.34.6, ad 3. Envy presents another’s good as an object of aversion. Lasting anger can also dispose the person to wish harm without the initial measure of vindication. These give two explanatory respects. -/
theorem the_sources_in_envy_and_persistent_anger_can_explain_hatred_under_different_descriptions
    {G : Type}
    (envied appearsEvil objectOfAversion persistsInAnger unmeasuredIllWill : G → Prop)
    (good : G)
    (envy : envied good)
    (sorrow : ∀ g, envied g → appearsEvil g)
    (recoil : ∀ g, appearsEvil g → objectOfAversion g)
    (anger : persistsInAnger good)
    (growth : ∀ g, persistsInAnger g → unmeasuredIllWill g) :
    objectOfAversion good ∧ unmeasuredIllWill good := ⟨Aquinas.CharityAndHatred.envy_can_turn_anothers_good_into_an_object_of_hatred envied appearsEvil objectOfAversion good envy sorrow recoil, growth good anger⟩

end Aquinas.HatredItsGravityAndItsCausesDisputed
