import Scholasticism.Aquinas.FaithEvidenceDisputed

namespace Aquinas.FaithArticlesDisputed

/-- II-II.1.7, arg. 1. Treating explicit belief as entirely determined by the end hoped for gives the objection from Hebrews 11. -/
theorem a_constant_hoped_for_end_suggests_constant_belief
    {T E C : Type}
    (hope : T → E)
    (explicitFaith : T → C)
    (earlier later : T)
    (sameEnd : hope earlier = hope later)
    (transfer : ∀ x y, hope x = hope y → explicitFaith x = explicitFaith y) :
    explicitFaith earlier = explicitFaith later := transfer earlier later sameEnd

/-- II-II.1.7, arg. 2. If growth of teaching arose only from discovery by the teacher, divine knowledge would exclude such growth. -/
theorem increase_attributed_to_an_ignorant_teacher_is_excluded
    {T : Type}
    (grows teacherLearns : T → Prop)
    (epoch : T)
    (humanAnalogy : ∀ x, grows x → teacherLearns x)
    (knowledge : ¬ teacherLearns epoch) :
    ¬ grows epoch := fun h => knowledge (humanAnalogy epoch h)

/-- II-II.1.7, arg. 3. Taking the natural starting point as the perfected active principle yields an argument for an originally perfect giver. -/
theorem the_analogy_from_natures_agent_prioritizes_perfection
    {A : Type}
    (priorAgent perfected : A → Prop)
    (first : A)
    (origin : priorAgent first)
    (efficient : ∀ x, priorAgent x → perfected x) :
    perfected first := efficient first origin

/-- II-II.1.7, arg. 4. The objection transfers early apostolic abundance to the earliest recipients in every historical transmission. -/
theorem the_earliest_apostles_prompt_an_analogy_with_the_first_fathers
    {S : Type}
    (firstInTransmission knowsMostFully : S → Prop)
    (fathers : S)
    (earliest : firstInTransmission fathers)
    (analogy : ∀ x, firstInTransmission x → knowsMostFully x) :
    knowsMostFully fathers := analogy fathers earliest

/-- II-II.1.7, s. c.. Gregory’s testimony supplies a criterion for comparing the understanding of the fathers according to proximity to fulfillment. -/
theorem gregory_connects_proximity_to_christ_with_fuller_apprehension
    {T : Type}
    (nearer fuller : T → T → Prop)
    (earlier later : T)
    (succession : nearer later earlier)
    (testimony : ∀ x y, nearer x y → fuller x y) :
    fuller later earlier := testimony later earlier succession

/-- II-II.1.7, ad 1. Greater proximity to the obtaining of the same hoped-for reality can accompany fuller apprehension. -/
theorem one_hoped_for_end_can_be_understood_more_explicitly
    {S E : Type}
    (hoped : S → E)
    (nearer fuller : S → S → Prop)
    (a b : S)
    (oneEnd : hoped a = hoped b)
    (distance : nearer b a)
    (disclosure : ∀ x y, nearer x y → fuller x y) :
    hoped a = hoped b ∧ fuller b a := ⟨oneEnd, disclosure b a distance⟩

/-- II-II.1.7, ad 2. A teacher’s antecedent grasp of material is compatible with later acquisition of it by a learner. -/
theorem growth_of_pupils_can_occur_under_an_unchanging_teacher
    {C : Type}
    (knownToTeacher earlierLearner laterLearner : C → Prop)
    (p : C)
    (mastery : knownToTeacher p)
    (stages : ¬ earlierLearner p ∧ laterLearner p) :
    knownToTeacher p ∧ ¬ (∀ c, laterLearner c → earlierLearner c) := ⟨mastery, fun h => stages.1 (h p stages.2)⟩

/-- II-II.1.7, ad 3. A perfected teacher can precede a learner who is first incomplete and later reaches perfection. -/
theorem perfection_can_precede_as_agent_and_follow_in_the_recipient
    {A T : Type}
    (perfected : A → T → Prop)
    (teacher pupil : A)
    (earlier later : T)
    (source : perfected teacher earlier)
    (reception : ¬ perfected pupil earlier ∧ perfected pupil later) :
    teacher ≠ pupil ∧ perfected pupil later := ⟨fun h => reception.1 (h ▸ source), reception.2⟩

/-- II-II.1.7, ad 4. The standard of proximity can assign fuller knowledge both to John before Christ and to the apostles after him. -/
theorem proximity_to_christ_crosses_the_boundary_of_his_advent
    {P : Type}
    (closeToChrist fuller : P → Prop)
    (john apostles : P)
    (beforeChrist : closeToChrist john)
    (afterChrist : closeToChrist apostles)
    (fullness : ∀ p, closeToChrist p → fuller p) :
    fuller john ∧ fuller apostles := ⟨fullness john beforeChrist, fullness apostles afterChrist⟩

/-- II-II.1.8, arg. 1. If only things indemonstrable for everyone qualified as articles, divine unity would fail the proposed criterion. -/
theorem a_demonstrable_unity_challenges_the_enumeration
    {C : Type}
    (article demonstrable : C → Prop)
    (unity : C)
    (demonstration : demonstrable unity)
    (strictCriterion : ∀ x, article x → ¬ demonstrable x) :
    ¬ article unity := fun h => strictCriterion unity h demonstration

/-- II-II.1.8, arg. 2. The demand for separate mention of wisdom and providence follows if each required truth must be named separately. -/
theorem equal_obligations_challenge_exclusive_mention_of_power
    {C : Type}
    (required separatelyNamed : C → Prop)
    (wisdom providence : C)
    (faith : required wisdom ∧ required providence)
    (enumeration : ∀ c, required c → separatelyNamed c) :
    separatelyNamed wisdom ∧ separatelyNamed providence := ⟨enumeration wisdom faith.1, enumeration providence faith.2⟩

/-- II-II.1.8, arg. 3. If headings tracked only the divine essence known, a common essence would yield a common heading. -/
theorem one_knowledge_of_father_and_son_suggests_a_single_heading
    {P E H : Type}
    (essence : P → E)
    (heading : P → H)
    (father son : P)
    (unity : essence father = essence son)
    (division : ∀ x y, essence x = essence y → heading x = heading y) :
    heading father = heading son := division father son unity

/-- II-II.1.8, arg. 4. The objection requires a counting rule keyed only to personal dignity to infer equal numbers of articles. -/
theorem equal_dignity_would_imply_equal_counts_under_a_dignity_rule
    {P D N : Type}
    (dignity : P → D)
    (countOf : P → N)
    (father son : P)
    (equalDignity : dignity father = dignity son)
    (ruleOfCount : ∀ x y, dignity x = dignity y → countOf x = countOf y) :
    countOf father = countOf son := ruleOfCount father son equalDignity

/-- II-II.1.8, arg. 5. The objection generalizes from works attributed to Father and Spirit to a required separate heading for the Son. -/
theorem a_rule_of_separate_appropriation_would_require_an_article_on_the_son
    {P : Type}
    (hasAppropriation separatelyNamed : P → Prop)
    (son : P)
    (work : hasAppropriation son)
    (symmetry : ∀ p, hasAppropriation p → separatelyNamed p) :
    separatelyNamed son := symmetry son work

/-- II-II.1.8, arg. 6. A proposed one-to-one criterion between every difficulty and a heading would require a separate Eucharistic heading. -/
theorem eucharistic_difficulty_challenges_a_heading_for_every_difficulty
    {C : Type}
    (difficult needsOwnHeading : C → Prop)
    (eucharist : C)
    (difficulty : difficult eucharist)
    (criterion : ∀ c, difficult c → needsOwnHeading c) :
    needsOwnHeading eucharist := criterion eucharist difficulty

/-- II-II.1.8, s. c.. The ecclesial authority premise supports accepting the received enumeration. -/
theorem the_counterauthority_appeals_to_the_churchs_enumeration
    {L : Type}
    (receivedByChurch authorizedEnumeration : L → Prop)
    (articles : L)
    (reception : receivedByChurch articles)
    (authority : ∀ x, receivedByChurch x → authorizedEnumeration x) :
    authorizedEnumeration articles := authority articles reception

/-- II-II.1.8, ad 1. The article of unity can include a revealed teaching about God that natural inquiry does not attain. -/
theorem a_demonstrable_heading_can_cover_contents_beyond_demonstration
    {C : Type}
    (underUnity naturallyDemonstrated : C → Prop)
    (p : C)
    (content : underUnity p)
    (exceeds : ¬ naturallyDemonstrated p) :
    ¬ (∀ x, underUnity x → naturallyDemonstrated x) := fun h => exceeds (h p content)

/-- II-II.1.8, ad 2. For an intellectual agent, action on objects of willing presupposes knowledge of them, which explains a connection of omnipotence with knowledge. -/
theorem universal_intelligent_power_presupposes_knowledge_of_its_domain
    {O : Type}
    (withinScope known : O → Prop)
    (universalPower : ∀ x, withinScope x)
    (intelligentAction : ∀ x, withinScope x → known x) :
    ∀ x, known x := fun x => intelligentAction x (universalPower x)

/-- II-II.1.8, ad 3. Personal distinction by origin can coexist with a single divine essence and so with grouping under that essence. -/
theorem one_essence_and_distinct_relations_permit_two_groupings
    {P E R : Type}
    (essence : P → E)
    (relation : P → R)
    (father son : P)
    (common : essence father = essence son)
    (origin : relation father ≠ relation son) :
    essence father = essence son ∧ father ≠ son := ⟨common, fun h => origin (congrArg relation h)⟩

/-- II-II.1.8, ad 4. A difference in articles concerning missions can arise while personal dignity stays equal. -/
theorem different_missions_explain_plurality_without_inequality_of_dignity
    {P D : Type}
    (dignity : P → D)
    (sent : P → Prop)
    (father son : P)
    (equality : dignity father = dignity son)
    (missions : ¬ sent father ∧ sent son) :
    dignity father = dignity son ∧ ¬ (∀ p q, dignity p = dignity q → (sent p ↔ sent q)) := ⟨equality, fun h => missions.1 ((h father son equality).2 missions.2)⟩

/-- II-II.1.8, ad 5. Sanctification through wisdom and charity can be attributed under different descriptions to Son and Spirit. -/
theorem common_sanctification_admits_several_appropriations
    {P : Type}
    (byWisdom byCharity sharesSanctifyingWork : P → Prop)
    (son spirit : P)
    (appropriations : byWisdom son ∧ byCharity spirit)
    (wisdom : ∀ p, byWisdom p → sharesSanctifyingWork p)
    (love : ∀ p, byCharity p → sharesSanctifyingWork p) :
    sharesSanctifyingWork son ∧ sharesSanctifyingWork spirit := ⟨wisdom son appropriations.1, love spirit appropriations.2⟩

/-- II-II.1.8, ad 6. The sacramental aspect belongs with sanctification and the miraculous presence under divine power. -/
theorem two_eucharistic_aspects_can_fall_under_existing_heads
    {A : Type}
    (sacramental miraculous coveredByGrace coveredByPower : A → Prop)
    (rite presence : A)
    (aspects : sacramental rite ∧ miraculous presence)
    (grace : ∀ x, sacramental x → coveredByGrace x)
    (power : ∀ x, miraculous x → coveredByPower x) :
    coveredByGrace rite ∧ coveredByPower presence := ⟨grace rite aspects.1, power presence aspects.2⟩

end Aquinas.FaithArticlesDisputed
