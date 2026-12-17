import Scholasticism.Aquinas.MoralEffectsOfLaw
import Scholasticism.Aquinas.RevealedDirectionTheTwoTestamentsAndTheLawOfTheMembers

namespace Aquinas.LearningVirtueUnderLawAndTheActsProperToALawgiver

/-- I-II.92.1, arg. 1. The objection uses the definition of a virtue God works in us. It treats that mode of production as exhaustive of the effects by which a law might contribute to formation. -/
theorem the_divine_source_of_infused_virtue_excludes_legal_formation_only_if_every_way_law_makes_good_would_have_to_infuse_a_virtue
    {X : Type}
    (law : X)
    (makesGood infusesVirtue divine : X → Prop)
    (creature : ¬ divine law)
    (source : ∀ x, infusesVirtue x → divine x)
    (exhausts : ∀ x, makesGood x → infusesVirtue x) :
    ¬ makesGood law := fun h => creature (source law (exhausts law h))

/-- I-II.92.1, ad 1. The reply distinguishes causing acquired virtue from preparing for, conserving and promoting infused virtue. Law contributes by directing the practice. The proof follows the preparatory branch for infusion. -/
theorem habituation_can_cause_an_acquired_virtue_and_dispose_a_subject_for_an_infused_virtue_without_causing_its_infusion
    {S : Type}
    (learner : S)
    (directedPractice accustomed acquired preparedForInfused : S → Prop)
    (infusesByPractice : S → Prop)
    (law : directedPractice learner)
    (repetition : ∀ s, directedPractice s → accustomed s)
    (acquisition : ∀ s, accustomed s → acquired s)
    (preparation : ∀ s, accustomed s → preparedForInfused s)
    (divineSource : ¬ infusesByPractice learner) :
    (acquired learner ∧ preparedForInfused learner ∧ ¬ infusesByPractice learner) ∧ ¬ (∀ s, preparedForInfused s → infusesByPractice s) := by
  have h := repetition learner law
  have p := preparation learner h
  exact ⟨⟨acquisition learner h,p,divineSource⟩,fun all => divineSource (all learner p)⟩

/-- I-II.92.1, arg. 2. The objection proceeds from the needed obedience to an already good agent. If every case of the relevant obedience required perfect virtue, the law could not benefit a beginner lacking it. -/
theorem the_charge_of_circularity_requires_the_obedience_needed_to_benefit_from_law_to_presuppose_already_perfected_goodness
    {P : Type}
    (beginner : P)
    (benefits obeys perfect : P → Prop)
    (novice : ¬ perfect beginner)
    (reception : ∀ p, benefits p → obeys p)
    (prerequisite : ∀ p, obeys p → perfect p) :
    ¬ benefits beginner := fun h => novice (prerequisite beginner (reception beginner h))

/-- I-II.92.1, ad 2. Aquinas gives fear of a penalty and a practical judgment as motives available before a virtue reaches perfection. The counterexample uses the latter, a beginning of virtue. -/
theorem initial_obedience_from_fear_or_rational_judgment_can_precede_the_perfect_virtue_toward_which_the_law_directs
    {P : Type}
    (novice : P)
    (judgesShouldObey obeys perfected : P → Prop)
    (judgment : judgesShouldObey novice)
    (unsettled : ¬ perfected novice)
    (response : ∀ p, judgesShouldObey p → obeys p) :
    (obeys novice ∧ ¬ perfected novice) ∧ ¬ (∀ p, obeys p → perfected p) := by
  have h := response novice judgment
  exact ⟨⟨h,unsettled⟩,fun all => unsettled (all novice h)⟩

/-- I-II.92.1, arg. 3. The objector adduces someone behaving well in public matters while doing badly in private. Such a witness excludes the unqualified transfer of goodness from one domain. -/
theorem publicly_orderly_conduct_and_a_private_fault_challenge_identifying_civic_fitness_with_complete_goodness
    {P : Type}
    (citizen : P)
    (civicFitness privateFault completeGood : P → Prop)
    (case : civicFitness citizen ∧ privateFault citizen)
    (privateLife : ∀ p, completeGood p → ¬ privateFault p) :
    (civicFitness citizen ∧ ¬ completeGood citizen) ∧ ¬ (∀ p, civicFitness p → completeGood p) := by
  have h := fun g => privateLife citizen g case.2
  exact ⟨⟨case.1,h⟩,fun all => h (all citizen case.1)⟩

/-- I-II.92.1, ad 3. Augustine’s part and whole principle grounds the civic relation. Aquinas distinguishes what governing demands from what can suffice in other citizens. A case in which the ruler and ordinary subject have different requirements tests the inference to identical virtue. -/
theorem requiring_the_rulers_excellence_for_a_well_ordered_city_does_not_require_identical_office_or_excellence_of_every_obedient_citizen
    {P : Type}
    (ruler citizen : P)
    (governs obeys fitForOffice fullyGood : P → Prop)
    (office : governs ruler)
    (rulerStandard : ∀ p, governs p → fitForOffice p → fullyGood p)
    (qualification : fitForOffice ruler)
    (publicConduct : obeys citizen)
    (ordinary : ¬ fullyGood citizen) :
    (fullyGood ruler ∧ obeys citizen) ∧ ruler ≠ citizen ∧ ¬ (∀ p, obeys p → fullyGood p) := by
  have h := rulerStandard ruler office qualification
  exact ⟨⟨h,publicConduct⟩,fun e => ordinary (e ▸ h),fun all => ordinary (all citizen publicConduct)⟩

/-- I-II.92.1, arg. 4. The objection takes a tyrannical enactment as a law and its ruler’s private advantage as its sole aim. With these premises it exhibits a counterexample to the universal claim. -/
theorem a_tyrants_private_end_challenges_goodness_as_the_aim_of_every_ordinance_called_a_law
    {N : Type}
    (statute : N)
    (namedLaw privateInterest aimsAtGood : N → Prop)
    (case : namedLaw statute ∧ privateInterest statute)
    (incompatible : ∀ n, privateInterest n → ¬ aimsAtGood n) :
    ¬ (∀ n, namedLaw n → aimsAtGood n) := fun all => incompatible statute case.2 (all statute case.1)

/-- I-II.92.1, ad 4. Aquinas calls the tyrannical rule a perversion of law and preserves an attenuated sense in which it orders subjects to obedience. His prior relative-goodness distinction tests the inference from conformity to the ruler to goodness simply. -/
theorem a_tyrannical_directive_can_aim_at_obedience_to_its_regime_and_still_fail_the_measure_of_unqualified_goodness
    {P : Type}
    (subject : P)
    (fits trueEnd good obeys : P → Prop)
    (subjection : obeys subject)
    (regime : ∀ p, obeys p → fits p)
    (deviation : ¬ trueEnd subject)
    (justice : ∀ p, good p → trueEnd p) :
    (obeys subject ∧ fits subject ∧ ¬ good subject) ∧ ¬ (∀ p, obeys p → good p) := by
  have relative := Aquinas.MoralEffectsOfLaw.relative_fitness_for_a_regime_falls_short_of_unqualified_goodness fits trueEnd good subject (regime subject subjection) deviation justice
  exact ⟨⟨subjection,relative⟩,fun all => relative.2 (all subject subjection)⟩

/-- I-II.92.1, s. c.. In Ethics II the legislator’s intention is to make citizens good. This is an end for lawmaking. Applying it to an actual legislator makes the aim determinate while leaving success a further issue. -/
theorem aristotles_legislator_aims_at_the_formation_of_citizens_without_guaranteeing_that_every_enactment_succeeds
    {P : Type}
    (legislator : P)
    (legislates aimsAtVirtue : P → Prop)
    (office : legislates legislator)
    (aristotle : ∀ p, legislates p → aimsAtVirtue p) :
    aimsAtVirtue legislator := aristotle legislator office

/-- I-II.92.2, arg. 1. The jurist calls law a common precept. To eliminate all further legal functions the objection needs an exclusiveness premise. The formal argument takes prohibition as the test case. -/
theorem describing_all_law_as_command_excludes_a_separate_prohibition_only_if_the_broad_description_is_exclusive
    {N : Type}
    (norm : N)
    (legal commonPrecept prohibits : N → Prop)
    (law : legal norm)
    (jurist : ∀ n, legal n → commonPrecept n)
    (monopoly : ∀ n, commonPrecept n → ¬ prohibits n) :
    ¬ prohibits norm := monopoly norm (jurist norm law)

/-- I-II.92.2, ad 1. Aquinas notes that ceasing from an evil has the aspect of a good. An order to omit can therefore instantiate the broad description of precept even where its object distinguishes prohibition from positive command. -/
theorem a_prohibition_counts_as_a_precept_in_the_broad_sense_by_commanding_abstention_from_an_evil
    {N A : Type}
    (norm : N)
    (wrong : A)
    (prohibits ordersOmission : N → A → Prop)
    (broadPrecept : N → Prop)
    (ban : prohibits norm wrong)
    (content : ∀ n a, prohibits n a → ordersOmission n a)
    (broad : ∀ n a, ordersOmission n a → broadPrecept n) :
    (prohibits norm wrong ∧ broadPrecept norm) ∧ ¬ (∀ n, broadPrecept n → ¬ prohibits n wrong) := by
  have h := broad norm wrong (content norm wrong ban)
  exact ⟨⟨ban,h⟩,fun all => all norm h ban⟩

/-- I-II.92.2, arg. 2. Counsel concerns a better good in the comparison. The objection derives priority as a legal act from that superiority, although the giver’s authority has yet to enter. -/
theorem an_act_urging_a_better_good_would_be_more_proper_to_law_only_if_the_rank_of_the_good_determined_legal_office
    {A : Type}
    (counsel command : A)
    (aimsHigher moreProper : A → A → Prop)
    (goods : aimsHigher counsel command)
    (transfer : ∀ a b, aimsHigher a b → moreProper a b) :
    moreProper counsel command := transfer counsel command goods

/-- I-II.92.2, ad 2. Paul introduces a counsel in his own voice. Aquinas contrasts advice available to a private individual with an act proper to legislative authority. The test does not deny that a lawgiver can also offer advice. -/
theorem a_private_counsel_in_first_corinthians_seven_shows_that_giving_counsel_does_not_require_the_office_of_lawgiver
    {P : Type}
    (adviser : P)
    (counsels legislatesForCommunity : P → Prop)
    (counsel : counsels adviser)
    (competence : ¬ legislatesForCommunity adviser) :
    (∃ p, counsels p ∧ ¬ legislatesForCommunity p) ∧ ¬ (∀ p, counsels p → legislatesForCommunity p) := ⟨⟨adviser,counsel,competence⟩,fun all => competence (all adviser counsel)⟩

/-- I-II.92.2, arg. 3. Reward and punishment can both encourage good conduct. The objection transfers the status of proper legal act from one incentive to the other on this shared effect alone. -/
theorem the_reward_analogy_requires_equal_legal_status_for_every_mode_of_inducing_a_person_to_act_well
    {A : Type}
    (reward sanction : A)
    (induces properAct : A → Prop)
    (effects : induces reward ∧ induces sanction)
    (legal : properAct sanction)
    (analogy : ∀ a b, induces a → induces b → properAct b → properAct a) :
    properAct reward := analogy reward sanction effects.1 effects.2 legal

/-- I-II.92.2, ad 3. The reply compares who can confer a reward with who may impose a penalty by legal authority. The argument concerns competence of office. -/
theorem the_capacity_to_reward_outside_public_office_distinguishes_it_from_the_authority_required_for_a_legal_penalty
    {P : Type}
    (privatePerson : P)
    (rewards minister imposesLegalPenalty : P → Prop)
    (gift : rewards privatePerson)
    (citizen : ¬ minister privatePerson)
    (office : ∀ p, imposesLegalPenalty p → minister p) :
    (rewards privatePerson ∧ ¬ imposesLegalPenalty privatePerson) ∧ ¬ (∀ p, rewards p → minister p) := ⟨⟨gift,fun h => citizen (office privatePerson h)⟩,fun all => citizen (all privatePerson gift)⟩

/-- I-II.92.2, arg. 4. The objection distinguishes doing a good act from doing it well. It assumes that mere fear is all a legal inducement can produce. The direct inference concerns the initial act alone. -/
theorem a_deed_done_only_through_servile_fear_lacks_the_good_manner_of_acting_even_where_the_deed_is_good
    {A : Type}
    (deed : A)
    (externallyGood onlyFear doneWell : A → Prop)
    (act : externallyGood deed ∧ onlyFear deed)
    (manner : ∀ a, onlyFear a → ¬ doneWell a) :
    (externallyGood deed ∧ ¬ doneWell deed) ∧ ¬ (∀ a, externallyGood a → doneWell a) := by
  have h := manner deed act.2
  exact ⟨⟨act.1,h⟩,fun all => h (all deed act.1)⟩

/-- I-II.92.2, ad 4. Aquinas claims a possible temporal development. He does not say fear necessarily produces virtue in everyone. Two stages of one subject suffice to answer the objection to the possibility. -/
theorem a_good_action_first_taken_from_fear_can_become_willing_and_pleasant_with_habituation
    {S : Type}
    (start later : S)
    (actsWellOutwardly onlyFear habituallyPractices choosesGladly : S → Prop)
    (novice : actsWellOutwardly start ∧ onlyFear start)
    (growth : habituallyPractices later)
    (resultInCase : habituallyPractices later → choosesGladly later)
    (motives : ∀ s, choosesGladly s → ¬ onlyFear s) :
    (actsWellOutwardly start ∧ onlyFear start) ∧ (choosesGladly later ∧ ¬ onlyFear later) ∧ start ≠ later := by
  have h := resultInCase growth
  have k := motives later h
  exact ⟨novice,⟨h,k⟩,fun e => k (e ▸ novice.2)⟩

/-- I-II.92.2, s. c.. The cited passage of Isidore names permission to request a reward, a prohibition, and a sanction. Modestinus separately lists four functions including positive command. This represents the differentiation of the three attested examples. -/
theorem isidores_examples_distinguish_permission_prohibition_and_sanction_within_the_broader_juridical_analysis
    {E F : Type}
    (reward restriction penalty : E)
    (permitting prohibiting sanctioning : F)
    (functionOf : E → F)
    (examples : functionOf reward = permitting ∧ functionOf restriction = prohibiting ∧ functionOf penalty = sanctioning)
    (differences : permitting ≠ prohibiting ∧ prohibiting ≠ sanctioning ∧ permitting ≠ sanctioning) :
    reward ≠ restriction ∧ restriction ≠ penalty ∧ reward ≠ penalty := ⟨fun h => differences.1 (examples.1.symm.trans ((congrArg functionOf h).trans examples.2.1)),fun h => differences.2.1 (examples.2.1.symm.trans ((congrArg functionOf h).trans examples.2.2)),fun h => differences.2.2 (examples.1.symm.trans ((congrArg functionOf h).trans examples.2.2))⟩

end Aquinas.LearningVirtueUnderLawAndTheActsProperToALawgiver
