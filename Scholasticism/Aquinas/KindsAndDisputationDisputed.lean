import Scholasticism.Aquinas.AbsenceAndDissentDisputed

namespace Aquinas.KindsAndDisputationDisputed

/-- II-II.10.5, arg. 1. The objection argues from the common First Truth from which contrary opinions depart, classifying errors solely by that common reference. -/
theorem unity_of_the_good_departed_from_cannot_by_itself_distinguish_kinds_of_error
    {E G : Type}
    (goodLeft : E → G)
    (firstTruth : G)
    (first second : E)
    (oneDeparture : goodLeft first = firstTruth)
    (otherDeparture : goodLeft second = firstTruth) :
    goodLeft first = goodLeft second := oneDeparture.trans otherDeparture.symm

/-- II-II.10.5, arg. 2. The objection argues from indefinitely many particular errors against assigning a separate kind to each of them. -/
theorem counting_every_distinct_material_mistake_separately_would_preserve_all_their_distinctions_in_the_kinds
    {E K : Type}
    (kind : E → K)
    (first second : E)
    (materials : first ≠ second)
    (distinctKindForEach : ∀ a b, kind a = kind b → a = b) :
    kind first ≠ kind second := fun h => materials (distinctKindForEach first second h)

/-- II-II.10.5, arg. 3. The objection treats the one person who errs about several subjects as a challenge to classification by the subject matter of every error. -/
theorem one_bearer_can_be_in_error_on_more_than_one_material_question
    {P E : Type}
    (holds : P → E → Prop)
    (person : P)
    (first second : E)
    (errorOne : holds person first)
    (errorTwo : holds person second)
    (distinct : first ≠ second) :
    ∃ p, ∃ x y, x ≠ y ∧ holds p x ∧ holds p y := ⟨person, first, second, distinct, errorOne, errorTwo⟩

/-- II-II.10.5, s. c.. The authority juxtaposes the unity of fitting action with the plurality of defects in Aristotle and Dionysius. -/
theorem a_single_due_order_can_be_missed_in_more_than_one_way
    {E G : Type}
    (opposedTo : E → G → Prop)
    (good : G)
    (one another : E)
    (defects : one ≠ another)
    (firstFailure : opposedTo one good)
    (secondFailure : opposedTo another good) :
    ∃ g, ∃ x y, x ≠ y ∧ opposedTo x g ∧ opposedTo y g := ⟨good, one, another, defects, firstFailure, secondFailure⟩

/-- II-II.10.5, ad 1. The reply distinguishes the privation by which an error is bad from the positive false content the person intends. -/
theorem errors_can_share_a_good_forsaken_while_differing_in_the_affirmations_pursued
    {E G C : Type}
    (abandons : E → G)
    (affirms : E → C)
    (first second : E)
    (commonLoss : abandons first = abandons second)
    (differentIntentions : affirms first ≠ affirms second) :
    ¬ (∀ x y, abandons x = abandons y → affirms x = affirms y) := fun h => differentIntentions (h first second commonLoss)

/-- II-II.10.5, ad 2. Aquinas limits the infinite-enumeration objection to the material points of error. The respondeo had already distinguished formal relations from the individual mistakes. -/
theorem counting_material_errors_does_not_count_differences_in_the_formal_relation_to_a_rule
    {E R : Type}
    (relation : E → R)
    (first second : E)
    (distinctErrors : first ≠ second)
    (commonRelation : relation first = relation second) :
    ¬ (∀ x y, relation x = relation y → x = y) := Aquinas.FaithUnbelief.different_errors_can_have_the_same_relation_to_faith relation first second distinctErrors commonRelation

/-- II-II.10.5, ad 3. Aquinas compares a person who holds more than one error to a patient with more than one condition, separating the bearer from the kind. -/
theorem distinct_faults_can_inhere_in_the_same_person_without_becoming_the_same_fault
    {P D : Type}
    (has : P → D → Prop)
    (bearer : P)
    (first second : D)
    (firstCondition : has bearer first)
    (secondCondition : has bearer second)
    (distinct : first ≠ second) :
    ¬ (∀ p d e, has p d → has p e → d = e) := fun h => distinct (h bearer first second firstCondition secondCondition)

/-- II-II.10.6, arg. 1. The objection analogizes the rank of an organ to the rank of an article such as divine unity. Its conclusion depends on that single proposed measure. -/
theorem assigning_gravity_by_the_importance_of_the_article_alone_gives_the_first_objections_comparison
    {E : Type}
    (affectsMorePrincipal materiallyGraver : E → E → Prop)
    (first second : E)
    (principalArticle : affectsMorePrincipal first second)
    (ranking : ∀ a b, affectsMorePrincipal a b → materiallyGraver a b) :
    materiallyGraver first second := ranking first second principalArticle

/-- II-II.10.6, arg. 2. The objection compares rival Christologies and extends a ranking by the number and importance of claims contradicted. -/
theorem a_measure_combining_number_and_importance_of_errors_still_measures_material_departure
    {E : Type}
    (rejectsMore rejectsMoreCentral higherMaterialTally : E → E → Prop)
    (first second : E)
    (number : rejectsMore first second)
    (centrality : rejectsMoreCentral first second)
    (measure : ∀ a b, rejectsMore a b → rejectsMoreCentral a b → higherMaterialTally a b) :
    higherMaterialTally first second := measure first second number centrality

/-- II-II.10.6, arg. 3. The objection distinguishes professions by their acknowledgment of scriptural witnesses and invokes the principle that a retained good mitigates a defect. -/
theorem acknowledging_a_source_can_supply_one_good_feature_in_an_otherwise_disputed_position
    {P W : Type}
    (acknowledges : P → W → Prop)
    (retainsGood mitigatingFeature : P → Prop)
    (person : P)
    (scripture : W)
    (acknowledgment : acknowledges person scripture)
    (objectRule : ∀ p, acknowledges p scripture → retainsGood p)
    (mitigation : ∀ p, retainsGood p → mitigatingFeature p) :
    mitigatingFeature person := mitigation person (objectRule person acknowledgment)

/-- II-II.10.6, s. c.. The opposing authority reads Second Peter 2 as comparing a deliberate turning back after knowledge with absence of previous knowledge. The inference is conditional on that history. -/
theorem the_comparison_in_second_peter_turns_on_earlier_knowledge_and_subsequent_departure
    {P : Type}
    (knewWay turnedBack neverKnew : P → Prop)
    (graverInThisRespect : P → P → Prop)
    (former newcomer : P)
    (history : knewWay former ∧ turnedBack former)
    (absence : neverKnew newcomer)
    (petrineComparison : ∀ p q, knewWay p → turnedBack p → neverKnew q → graverInThisRespect p q) :
    graverInThisRespect former newcomer := petrineComparison former newcomer history.1 history.2 absence

/-- II-II.10.6, ad arg.. Aquinas replies collectively by referring back to the two measures in the respondeo. The formal result concerns an equal material tally with different histories of profession. -/
theorem a_collective_reply_distinguishes_counts_of_material_mistakes_from_a_prior_profession
    {P M : Type}
    (professed : P → Prop)
    (tally : P → M)
    (former newcomer : P)
    (oldProfession : professed former)
    (noEarlierProfession : ¬ professed newcomer)
    (equalTally : tally former = tally newcomer) :
    ¬ (∀ x y, tally x = tally y → (professed x ↔ professed y)) := Aquinas.FaithUnbelief.extent_of_material_error_does_not_measure_every_resistance professed tally former newcomer oldProfession noEarlierProfession equalTally

/-- II-II.10.7, arg. 1. The objection reads Second Timothy’s warning against destructive word contests as a general bar to discussion. -/
theorem identifying_all_public_discussion_with_verbal_strife_would_bring_it_under_the_pauline_prohibition
    {A : Type}
    (publicDiscussion verbalStrife disallowed : A → Prop)
    (dispute : A)
    (public : publicDiscussion dispute)
    (assimilation : ∀ a, publicDiscussion a → verbalStrife a)
    (paulineWarning : ∀ a, verbalStrife a → disallowed a) :
    disallowed dispute := paulineWarning dispute (assimilation dispute public)

/-- II-II.10.7, arg. 2. The objection cites Marcian’s rule against reopening settled synodal decisions and assumes a public discussion has this character. -/
theorem the_historical_prohibition_on_reopening_a_council_judgment_would_apply_if_public_discussion_reopened_it
    {A : Type}
    (publicInquiry reopensDecision prohibitedByRule : A → Prop)
    (debate : A)
    (occasion : publicInquiry debate)
    (underReading : ∀ a, publicInquiry a → reopensDecision a)
    (historicalRule : ∀ a, reopensDecision a → prohibitedByRule a) :
    prohibitedByRule debate := historicalRule debate (underReading debate occasion)

/-- II-II.10.7, arg. 3. The objection treats public argument as requiring a doubt in the person giving it and rejects reopening a certain article. -/
theorem understanding_every_argument_as_expression_of_doubt_excludes_argument_about_a_settled_claim
    {C : Type}
    (arguesAbout doubts : C → Prop)
    (article : C)
    (settled : ¬ doubts article)
    (proposedPurpose : ∀ c, arguesAbout c → doubts c) :
    ¬ arguesAbout article := fun h => settled (proposedPurpose article h)

/-- II-II.10.7, s. c.. The opposing authority cites the activity of Saul in Acts 9 as a public example rather than a general command for every occasion. -/
theorem pauls_discussion_in_acts_supplies_a_scriptural_instance_of_public_argument
    {A : Type}
    (approvedInActs publiclyArgues : A → Prop)
    (paulineDiscussion : A)
    (scripturalCase : approvedInActs paulineDiscussion ∧ publiclyArgues paulineDiscussion) :
    ¬ (∀ a, publiclyArgues a → ¬ approvedInActs a) := fun h => h paulineDiscussion scripturalCase.2 scripturalCase.1

/-- II-II.10.7, ad 1. The reply distinguishes the contentious use of words from the communication of a firm judgment. -/
theorem a_prohibition_of_disordered_contention_leaves_room_for_a_noncontentious_explanation
    {A : Type}
    (engagesArgument quarrels fallsUnderWarning : A → Prop)
    (explanation : A)
    (discussion : engagesArgument explanation)
    (measured : ¬ quarrels explanation)
    (scope : ∀ a, fallsUnderWarning a → quarrels a) :
    ∃ a, engagesArgument a ∧ ¬ fallsUnderWarning a := ⟨explanation, discussion, fun h => measured (scope explanation h)⟩

/-- II-II.10.7, ad 2. Aquinas reads the historical rule as limited to reopening a question in doubt, leaving an explanation for preservation outside its scope. -/
theorem explaining_a_settled_teaching_is_distinct_from_submitting_it_to_a_new_trial
    {A : Type}
    (preservesTeaching reopensAsDoubt prohibitedByReading : A → Prop)
    (explanation : A)
    (purpose : preservesTeaching explanation)
    (settled : ¬ reopensAsDoubt explanation)
    (scope : ∀ a, prohibitedByReading a → reopensAsDoubt a) :
    ∃ a, preservesTeaching a ∧ ¬ prohibitedByReading a := ⟨explanation, purpose, fun h => settled (scope explanation h)⟩

/-- II-II.10.7, ad 3. Aquinas reads First Peter and Titus as providing purposes for reasoned explanation to others while the teacher adheres to the claim. -/
theorem giving_a_reason_to_another_need_not_express_the_speakers_own_doubt
    {P C : Type}
    (explains doubts : P → C → Prop)
    (teacher : P)
    (claim : C)
    (publicDefense : explains teacher claim)
    (conviction : ¬ doubts teacher claim) :
    ¬ (∀ p c, explains p c → doubts p c) := fun h => conviction (h teacher claim publicDefense)

/-- II-II.10.8, arg. 1. The objection cites Chrysostom on Matthew 13 and the danger of harming others along with those whom a measure targets. -/
theorem the_tares_parable_supplies_a_reason_to_refrain_when_action_would_harm_others
    {A : Type}
    (harmsBystanders permittedByParable : A → Prop)
    (measure : A)
    (collateralEffect : harmsBystanders measure)
    (reading : ∀ a, permittedByParable a → ¬ harmsBystanders a) :
    ¬ permittedByParable measure := fun h => reading measure h collateralEffect

/-- II-II.10.8, arg. 2. The objection invokes the historical council’s statement about forcing Jewish people into belief and proposes an analogy to others. -/
theorem the_councils_ban_on_forcing_initial_belief_supplies_a_case_against_universal_coercion
    {P : Type}
    (coveredByConciliarBan permissibleCompulsion : P → Prop)
    (person : P)
    (scope : coveredByConciliarBan person)
    (historicalBan : ∀ p, coveredByConciliarBan p → ¬ permissibleCompulsion p) :
    ¬ (∀ p, permissibleCompulsion p) := fun h => historicalBan person scope (h person)

/-- II-II.10.8, arg. 3. The objection appeals to Augustine’s distinction between willing belief and other outward performances. -/
theorem the_voluntariness_of_believing_excludes_compulsion_that_would_eliminate_willing
    {A : Type}
    (anActOfBelief voluntary whollyInvoluntary : A → Prop)
    (augustine : ∀ a, anActOfBelief a → voluntary a)
    (terms : ∀ a, whollyInvoluntary a → ¬ voluntary a) :
    ∀ a, whollyInvoluntary a → ¬ anActOfBelief a := fun a h k => terms a h (augustine a k)

/-- II-II.10.8, arg. 4. The objection invokes Ezekiel 18 on God’s will and assumes a norm of conformity to it. -/
theorem conforming_ones_will_to_the_divine_will_excludes_intending_the_death_named_in_ezekiel
    {E : Type}
    (divinelyWilled rightlyIntended : E → Prop)
    (deathOfSinner : E)
    (ezekiel : ¬ divinelyWilled deathOfSinner)
    (conformity : ∀ e, rightlyIntended e → divinelyWilled e) :
    ¬ rightlyIntended deathOfSinner := fun h => ezekiel (conformity deathOfSinner h)

/-- II-II.10.8, s. c.. The counterauthority reads the house in the banquet parable as the church and entry in terms of faith. The formal reading identifies these interpretive steps. -/
theorem luke_14_requires_an_interpretation_of_the_house_and_its_entry_before_a_conclusion_about_faith
    {I : Type}
    (banquetHouse readAsChurch entryReadThroughFaith : I → Prop)
    (imageOfHouse : I)
    (lukanFigure : banquetHouse imageOfHouse)
    (ecclesialReading : ∀ x, banquetHouse x → readAsChurch x)
    (accountOfEntry : ∀ x, readAsChurch x → entryReadThroughFaith x) :
    entryReadThroughFaith imageOfHouse := accountOfEntry imageOfHouse (ecclesialReading imageOfHouse lukanFigure)

/-- II-II.10.8, ad 1. Aquinas reports conflicting patristic readings and Augustine’s change of view. This inference isolates the stated concern for those harmed in the field illustration. -/
theorem the_danger_to_the_wheat_limits_a_reading_of_the_tares_parable
    {A : Type}
    (wouldUprootWheat fallsUnderCitedRestraint : A → Prop)
    (proposedAct : A)
    (riskToWheat : wouldUprootWheat proposedAct)
    (qualification : ∀ a, wouldUprootWheat a → fallsUnderCitedRestraint a) :
    ∃ a, wouldUprootWheat a ∧ fallsUnderCitedRestraint a := ⟨proposedAct, riskToWheat, qualification proposedAct riskToWheat⟩

/-- II-II.10.8, ad 2. The reply distinguishes the prior personal history required by Aquinas’s separate medieval rule about retention of an earlier profession. -/
theorem the_refusal_to_impose_initial_belief_applies_to_one_who_has_never_professed
    {P : Type}
    (previouslyProfessed boundByPriorProfession : P → Prop)
    (newcomer : P)
    (noProfession : ¬ previouslyProfessed newcomer)
    (priorBond : ∀ p, boundByPriorProfession p → previouslyProfessed p) :
    ¬ boundByPriorProfession newcomer := fun h => noProfession (priorBond newcomer h)

/-- II-II.10.8, ad 3. Aquinas invokes the analogy of vowing and performing a vow to distinguish acquisition of a commitment from its subsequent binding force. -/
theorem a_voluntary_undertaking_can_give_rise_to_a_later_obligation
    {A : Type}
    (voluntarilyPromised laterDue : A → Prop)
    (work : A)
    (promise : voluntarilyPromised work)
    (fidelity : ∀ a, voluntarilyPromised a → laterDue a) :
    ∃ a, voluntarilyPromised a ∧ laterDue a := ⟨work, promise, fidelity work promise⟩

/-- II-II.10.8, ad 4. The reply invokes Augustine’s account of David and Absalom to distinguish what is grieved from the outcome welcomed. This reading concerns the objects of the attitudes. -/
theorem grief_at_a_loss_and_desire_for_others_recovery_are_distinct_attitudes
    {E : Type}
    (grieved intended : E → Prop)
    (loss restoration : E)
    (mourned : grieved loss)
    (aim : intended restoration)
    (differentObjects : loss ≠ restoration) :
    ∃ x y, x ≠ y ∧ grieved x ∧ intended y := ⟨loss, restoration, differentObjects, mourned, aim⟩

end Aquinas.KindsAndDisputationDisputed
