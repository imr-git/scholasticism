import Scholasticism.Aquinas.ActsAndTheGroundsOfLoveDisputed

namespace Aquinas.WholenessMeasureAndMeritDisputed

/-- II-II.27.5, arg. 1. The objector takes whole love in the sense of comprehending the measure of the divine object and carries over the restriction on knowledge. -/
theorem the_objection_from_comprehension_requires_exhaustive_knowledge_for_exhaustive_love
    {P : Type}
    (comprehends exhaustsInLove : P → Prop)
    (creature : P)
    (intellectualLimit : ¬ comprehends creature)
    (dependence : ∀ p, exhaustsInLove p → comprehends p) :
    ¬ exhaustsInLove creature := fun h => intellectualLimit (dependence creature h)

/-- II-II.27.5, arg. 2. The objector combines Dionysius on union with First John 3 on the heart’s limitation, taking totality as commensurability with the divine object. -/
theorem the_god_greater_than_the_heart_exceeds_the_claim_of_union_on_terms_of_equal_capacity
    {H : Type}
    (matchesDivineMeasure totalInThatSense : H → Prop)
    (heart : H)
    (john : ¬ matchesDivineMeasure heart)
    (unionReading : ∀ h, totalInThatSense h → matchesDivineMeasure h) :
    ¬ totalInThatSense heart := fun h => john (unionReading heart h)

/-- II-II.27.5, arg. 3. The objection supposes that anyone loving the divine object to its full measure would equal divine self-love and denies that a creature can do so. -/
theorem the_objection_from_divine_self_love_compares_two_acts_by_the_full_measure_of_their_object
    {A R : Type}
    (attainsFullMeasure : A → Prop)
    (degree : A → R)
    (divine creature : A)
    (measure : ∀ a, attainsFullMeasure a → degree a = degree divine)
    (unequal : degree creature ≠ degree divine) :
    ¬ attainsFullMeasure creature := fun h => unequal (measure creature h)

/-- II-II.27.5, s. c.. The authority is read with the extent indexed to the human heart. An operative power left outside that direction would violate the command. -/
theorem deuteronomys_command_of_the_whole_heart_directs_all_of_the_lovers_power_to_god
    {P F : Type}
    (powerOf directed commanded : P → F → Prop)
    (person : P)
    (deuteronomy : ∀ f, powerOf person f → commanded person f)
    (fulfillment : ∀ f, commanded person f → directed person f) :
    ¬ (∃ f, powerOf person f ∧ ¬ directed person f) := fun ⟨f, h, omitted⟩ => omitted (fulfillment f (deuteronomy f h))

/-- II-II.27.5, ad 1. The single reply assigns the objections to total equality with the beloved and Deuteronomy to the whole power of the lover. It applies the body’s result on finite love. -/
theorem the_wholehearted_love_of_a_finite_agent_satisfies_the_subject_reading_while_the_three_objections_concern_exhaustion
    {A : Type}
    (finite infiniteMeasure exhausts wholehearted : A → Prop)
    (act : A)
    (fullExercise : wholehearted act)
    (creature : finite act)
    (limit : ∀ a, finite a → ¬ infiniteMeasure a)
    (divineObject : ∀ a, exhausts a → infiniteMeasure a) :
    wholehearted act ∧ ¬ exhausts act := Aquinas.CharityAndLoving.wholehearted_finite_love_does_not_exhaust_divine_lovableness finite infiniteMeasure exhausts wholehearted act fullExercise creature limit divineObject

/-- II-II.27.6, arg. 1. Aquinas’s objector appeals to Augustine on the constituents of a good and to Colossians 3 on charity’s preeminence. -/
theorem the_augustinian_triad_of_mode_species_and_order_includes_mode_in_the_goodness_of_charity
    {A : Type}
    (good hasMode hasSpecies hasOrder : A → Prop)
    (charity : A)
    (colossians : good charity)
    (augustine : ∀ a, good a → hasMode a ∧ hasSpecies a ∧ hasOrder a) :
    hasMode charity ∧ hasOrder charity := ⟨(augustine charity colossians).1, (augustine charity colossians).2.2⟩

/-- II-II.27.6, arg. 2. The objection infers from Augustine’s request for a measure of love to the existence of such a measure. The inference presupposes that the question is well-founded in the relevant sense. -/
theorem augustines_question_yields_a_limit_only_under_an_assumption_about_what_his_question_presupposes
    {A M : Type}
    (sincerelySeeksMeasure : A → Prop)
    (measures : M → A → Prop)
    (divineLove : A)
    (question : sincerelySeeksMeasure divineLove)
    (presupposition : ∀ a, sincerelySeeksMeasure a → ∃ m, measures m a) :
    ∃ m, measures m divineLove := presupposition divineLove question

/-- II-II.27.6, arg. 3. The objection cites Augustine on measure and Romans 12 on reasonable service, then places interior and exterior acts under one rule. -/
theorem extending_rational_measure_from_outward_service_to_interior_love_requires_the_same_scope_of_judgment
    {A : Type}
    (subjectToReason measuredByReason : A → Prop)
    (interior exterior : A)
    (service : subjectToReason exterior)
    (analogy : subjectToReason exterior → subjectToReason interior)
    (measure : ∀ a, subjectToReason a → measuredByReason a) :
    measuredByReason interior ∧ measuredByReason exterior := ⟨measure interior (analogy service), measure exterior service⟩

/-- II-II.27.6, s. c.. Bernard’s formula gives God as the reason for loving God. Aquinas understands the absence of measure as excluding a quantitative upper limit on this end. -/
theorem bernards_without_measure_excludes_an_imposed_ceiling_above_which_more_love_is_wrong
    {R : Type}
    (permissible : R → Prop)
    (above : R → R → Prop)
    (withoutMeasure : ∀ m, ∃ r, permissible r ∧ above r m) :
    ¬ (∃ m, ∀ r, permissible r → ¬ above r m) := fun ⟨m, bound⟩ => by
  obtain ⟨r, allowed, higher⟩ := withoutMeasure m
  exact bound r allowed higher

/-- II-II.27.6, ad 1. Aquinas applies the priority of what belongs in itself to charity as measure, in relation to other virtues as measured. -/
theorem goodness_in_the_measure_itself_and_goodness_of_what_it_measures_enter_different_relations
    {V : Type}
    (measuredBy intrinsicMeasure : V → V → Prop)
    (prior : V → V → Prop)
    (charity otherVirtue : V)
    (dependence : measuredBy otherVirtue charity)
    (standing : intrinsicMeasure charity otherVirtue)
    (priority : ∀ x y, measuredBy x y → intrinsicMeasure y x → prior y x) :
    prior charity otherVirtue := priority otherVirtue charity dependence standing

/-- II-II.27.6, ad 2. Augustine answers his own question by asking for the whole heart. The measure extends to the agent’s available power. -/
theorem augustines_whole_heart_measure_rules_out_willing_reservation_of_any_part_of_ones_power
    {F : Type}
    (available directed intentionallyWithheld : F → Prop)
    (wholeHeart : ∀ f, available f → directed f)
    (withholding : ∀ f, intentionallyWithheld f → ¬ directed f) :
    ∀ f, available f → ¬ intentionallyWithheld f := fun f h w => withholding f w (wholeHeart f h)

/-- II-II.27.6, ad 3. The reply reads the Psalm on cleaving to God as naming the end and treats external services as means, to be measured by reason and charity. -/
theorem an_external_service_can_require_rational_proportion_even_if_the_end_it_serves_exceeds_that_judgment
    {A : Type}
    (means measuredByReason underCharity : A → Prop)
    (service interior : A)
    (outward : means service)
    (regulation : ∀ a, means a → measuredByReason a ∧ underCharity a)
    (divineEnd : ¬ measuredByReason interior) :
    (measuredByReason service ∧ underCharity service) ∧ service ≠ interior := ⟨regulation service outward, fun e => divineEnd (e ▸ (regulation service outward).1)⟩

/-- II-II.27.7, arg. 1. The objection reads Matthew 5 as withholding a reward for loving those who love us and contrasts the case of enemies. -/
theorem the_reward_argument_from_matthew_takes_love_of_friends_to_mean_only_love_returned_for_love
    {A : Type}
    (meritorious : A → Prop)
    (enemyLove reciprocalLove : A)
    (enemyCase : meritorious enemyLove)
    (reading : ¬ meritorious reciprocalLove) :
    enemyLove ≠ reciprocalLove := fun e => reading (e ▸ enemyCase)

/-- II-II.27.7, arg. 2. The objection contrasts enemy-love as a mark of perfection with the possibility of loving friends in an imperfect charity. -/
theorem the_objection_from_augustines_perfect_children_uses_the_degree_of_charity_as_the_measure_of_merit
    {A : Type}
    (actsFromGreaterCharity meritsMore : A → A → Prop)
    (enemyLove friendLove : A)
    (augustinianReading : actsFromGreaterCharity enemyLove friendLove)
    (merit : ∀ a b, actsFromGreaterCharity a b → meritsMore a b) :
    meritsMore enemyLove friendLove := merit enemyLove friendLove augustinianReading

/-- II-II.27.7, arg. 3. The objection cites First Corinthians 3 on labor and assumes that overcoming greater difficulty entails greater merit. -/
theorem the_objection_from_labor_needs_increased_difficulty_to_mean_greater_merit
    {A : Type}
    (moreDifficult requiresMoreLabor meritsMore : A → A → Prop)
    (enemyLove friendLove : A)
    (difficulty : moreDifficult enemyLove friendLove)
    (effort : ∀ a b, moreDifficult a b → requiresMoreLabor a b)
    (reward : ∀ a b, requiresMoreLabor a b → meritsMore a b) :
    meritsMore enemyLove friendLove := reward enemyLove friendLove (effort enemyLove friendLove difficulty)

/-- II-II.27.7, s. c.. The opposing argument evaluates the two persons by love and hatred and then applies that objective ranking to the two acts. -/
theorem the_argument_from_the_better_object_takes_a_friend_as_loving_and_an_enemy_as_hating
    {P A : Type}
    (better : P → P → Prop)
    (actToward : P → A)
    (moreMeritorious : A → A → Prop)
    (friend enemy : P)
    (objectRank : better friend enemy)
    (transfer : ∀ p q, better p q → moreMeritorious (actToward p) (actToward q)) :
    moreMeritorious (actToward friend) (actToward enemy) := transfer friend enemy objectRank

/-- II-II.27.7, ad 1. Aquinas restricts Christ’s question to loving friends only because they are friends. The further ground in God distinguishes a second case. -/
theorem matthews_rebuke_of_merely_requited_love_is_compatible_with_meritorious_love_of_a_friend_for_gods_sake
    {A : Type}
    (merelyReciprocal forGod meritorious : A → Prop)
    (naturalCase charityCase : A)
    (first : merelyReciprocal naturalCase)
    (second : forGod charityCase)
    (reading : ∀ a, merelyReciprocal a → ¬ meritorious a)
    (merit : ∀ a, forGod a → meritorious a) :
    ¬ meritorious naturalCase ∧ meritorious charityCase := ⟨reading naturalCase first, merit charityCase second⟩

/-- II-II.27.7, ad 2. Aquinas assigns the arguments from perfection and effort to the reason for loving and the opposing argument to the person loved. The body’s theorem distinguishes extent from intensity. -/
theorem the_last_three_comparisons_in_the_article_divide_between_reason_for_love_and_object_loved
    {A : Type}
    (reachesFurther moreIntense : A → A → Prop)
    (enemyLove friendLove : A)
    (extension : reachesFurther enemyLove friendLove)
    (attachment : moreIntense friendLove enemyLove)
    (direction : ∀ x y, moreIntense x y → ¬ moreIntense y x) :
    ¬ (∀ x y, reachesFurther x y → moreIntense x y) := Aquinas.CharityAndLoving.greater_reach_in_enemy_love_and_greater_intensity_in_friendship_can_coexist reachesFurther moreIntense enemyLove friendLove extension attachment direction

/-- II-II.27.8, arg. 1. The objection reads Romans 9 as Paul preferring neighbor-love over love of God and invokes his choice as evidence of merit. -/
theorem the_argument_from_pauls_wish_requires_interpreting_his_choice_as_a_comparison_of_the_two_loves
    {A : Type}
    (paulPrefers moreMeritorious : A → A → Prop)
    (neighborLove divineLove : A)
    (reading : paulPrefers neighborLove divineLove)
    (exemplaryChoice : ∀ a b, paulPrefers a b → moreMeritorious a b) :
    moreMeritorious neighborLove divineLove := exemplaryChoice neighborLove divineLove reading

/-- II-II.27.8, arg. 2. The objection uses First John 4 on God’s loving first and extends the lower-merit judgment about some acts of friendship to a divine friend. -/
theorem the_objection_from_gods_prior_love_transfers_a_claim_about_merely_reciprocal_friendship
    {P : Type}
    (lovedFirst friend receivesLesserMerit : P → Prop)
    (god : P)
    (john : lovedFirst god)
    (friendship : ∀ p, lovedFirst p → friend p)
    (uniformRule : ∀ p, friend p → receivesLesserMerit p) :
    receivesLesserMerit god := uniformRule god (friendship god john)

/-- II-II.27.8, arg. 3. The objector appeals to Ethics II, natural love of God, and defects encountered in the neighbor. Its conclusion depends on difficulty providing the whole scale. -/
theorem comparing_difficulty_alone_prefers_neighbor_love_in_the_objectors_case
    {A : Type}
    (harder moreMeritorious : A → A → Prop)
    (neighborLove divineLove : A)
    (experience : harder neighborLove divineLove)
    (criterion : ∀ a b, harder a b → moreMeritorious a b) :
    moreMeritorious neighborLove divineLove := criterion neighborLove divineLove experience

/-- II-II.27.8, s. c.. The opposing argument gives God as the reason for a neighbor-love that merits and applies the priority of the ground to the grounded act. -/
theorem a_ground_that_makes_another_love_meritorious_has_priority_in_the_argument_from_the_end
    {A : Type}
    (meritsThrough priorInMerit : A → A → Prop)
    (neighborLove divineLove : A)
    (formalGround : meritsThrough neighborLove divineLove)
    (priority : ∀ a b, meritsThrough a b → priorInMerit b a) :
    priorInMerit divineLove neighborLove := priority neighborLove divineLove formalGround

/-- II-II.27.8, ad 1. The Gloss gives a temporal reading of Romans 9. Chrysostom interprets the foregone personal fruition for the sake of God’s honor among Paul’s brothers. -/
theorem chrysostoms_reading_of_pauls_wish_distinguishes_temporary_loss_of_enjoyment_from_rejection_of_divine_honor
    {A : Type}
    (forgoesPersonalFruition seeksDivineHonor abandonsDivineLove : A → Prop)
    (wish : A)
    (privation : forgoesPersonalFruition wish)
    (honor : seeksDivineHonor wish)
    (fidelity : ∀ a, seeksDivineHonor a → ¬ abandonsDivineLove a) :
    ∃ a, forgoesPersonalFruition a ∧ ¬ abandonsDivineLove a := ⟨wish, privation, fidelity wish honor⟩

/-- II-II.27.8, ad 2. In a friendship grounded only on the creature one can lack the divine reason. When God himself is loved for himself that reason is present by the description of the act. -/
theorem loving_god_for_his_own_sake_fulfills_the_reason_missing_in_some_merely_human_friendships
    {P : Type}
    (lovedForSelf : P → Prop)
    (groundsInGod : P → Prop)
    (god friend : P)
    (divineLove : lovedForSelf god)
    (ground : ∀ p, p = god → lovedForSelf p → groundsInGod p)
    (merelyHuman : ¬ groundsInGod friend) :
    groundsInGod god ∧ god ≠ friend := ⟨ground god rfl divineLove, fun e => merelyHuman (e ▸ ground god rfl divineLove)⟩

/-- II-II.27.8, ad 3. Aquinas gives goodness precedence. Under the qualified rule increased difficulty yields the comparison of merit only with the additional premise that the act is better. -/
theorem the_conclusion_about_difficulty_is_restricted_to_the_case_where_the_harder_act_is_also_better
    {A : Type}
    (harder better moreMeritorious : A → A → Prop)
    (a b c d : A)
    (first : harder a b ∧ better a b)
    (countercase : harder c d ∧ ¬ moreMeritorious c d)
    (criterion : ∀ x y, harder x y → better x y → moreMeritorious x y) :
    moreMeritorious a b ∧ ¬ (∀ x y, harder x y → moreMeritorious x y) := ⟨criterion a b first.1 first.2, fun h => countercase.2 (h c d countercase.1)⟩

end Aquinas.WholenessMeasureAndMeritDisputed
