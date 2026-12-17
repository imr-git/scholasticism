import Scholasticism.Aquinas.FaithInteriorAct

namespace Aquinas.AssentAndInquiryDisputed

/-- II-II.2.1, arg. 1. The objection uses Damascene’s description of faith as assent without inquiry and takes inquiry as universal to thought. -/
theorem if_all_thought_meant_demonstrative_inquiry_faith_would_exclude_thought
    {A : Type}
    (considers inquires faith : A → Prop)
    (definitionOfThought : ∀ a, considers a → inquires a)
    (damascene : ∀ a, faith a → ¬ inquires a) :
    ∀ a, faith a → ¬ considers a := fun a h k => damascene a h (definitionOfThought a k)

/-- II-II.2.1, arg. 2. The objection restricts cogitation to the internal sensory power, and then uses the intellectual subject of faith. -/
theorem restricting_thought_to_the_sensitive_power_excludes_the_intellectual_act
    {A : Type}
    (cogitation sensitive faith : A → Prop)
    (sensoryUsage : ∀ a, cogitation a → sensitive a)
    (intellect : ∀ a, faith a → ¬ sensitive a) :
    ∀ a, faith a → ¬ cogitation a := fun a h k => intellect a h (sensoryUsage a k)

/-- II-II.2.1, arg. 3. The objection assimilates assent to consent of the will and takes believing as an intellectual act. -/
theorem classing_all_assent_as_volitional_would_exclude_assent_from_belief
    {A : Type}
    (assent strictlyVolitional belief : A → Prop)
    (analogy : ∀ a, assent a → strictlyVolitional a)
    (intellectualAct : ∀ a, belief a → ¬ strictlyVolitional a) :
    ∀ a, belief a → ¬ assent a := fun a h k => intellectualAct a h (analogy a k)

/-- II-II.2.1, s. c.. The opposing authority cites Augustine’s definition. Its two constituents both apply to a given act of faith. -/
theorem augustines_definition_assigns_both_thought_and_assent_to_believing
    {A : Type}
    (believes considers assents : A → Prop)
    (act : A)
    (definitionOfBelieving : ∀ a, believes a ↔ considers a ∧ assents a)
    (instanceOfFaith : believes act) :
    considers act ∧ assents act := (definitionOfBelieving act).1 instanceOfFaith

/-- II-II.2.1, ad 1. The reply distinguishes considering the grounds of credibility, including miraculous confirmation, from demonstrating the content by natural reason. -/
theorem inquiry_into_credentials_need_not_demonstrate_the_believed_object
    {A : Type}
    (considersTestimony demonstratesContent inquiries : A → Prop)
    (act : A)
    (credentials : considersTestimony act)
    (inquiryOfCredibility : ∀ a, considersTestimony a → inquiries a)
    (unseen : ¬ demonstratesContent act) :
    ∃ a, inquiries a ∧ ¬ demonstratesContent a := ⟨act, inquiryOfCredibility act credentials, unseen⟩

/-- II-II.2.1, ad 2. The reply uses cogitation for an operation of the intellect. This invalidates the sensory restriction used in the second objection. -/
theorem intellectual_consideration_supplies_a_sense_of_thought_beyond_the_cogitative_power
    {A : Type}
    (intellectuallyConsiders calledThinking sensitiveCogitation : A → Prop)
    (act : A)
    (intellect : intellectuallyConsiders act)
    (usage : ∀ a, intellectuallyConsiders a → calledThinking a)
    (power : ¬ sensitiveCogitation act) :
    ¬ (∀ a, calledThinking a → sensitiveCogitation a) := fun h => power (h act (usage act intellect))

/-- II-II.2.1, ad 3. The reply distinguishes the power eliciting assent from the power moving that intellectual act toward one alternative. -/
theorem a_voluntary_determination_can_move_an_intellectual_act_of_assent
    {A P : Type}
    (elicitedBy movedBy : A → P → Prop)
    (act : A)
    (intellect will : P)
    (intellectualAct : elicitedBy act intellect)
    (determination : movedBy act will)
    (powers : intellect ≠ will) :
    ∃ a, ∃ p q, p ≠ q ∧ elicitedBy a p ∧ movedBy a q := ⟨act, intellect, will, powers, intellectualAct, determination⟩

/-- II-II.2.2, arg. 1. The objection construes the three expressions as numerically or specifically distinct acts of one habit. -/
theorem if_one_habit_has_one_kind_of_act_then_distinct_acts_cannot_both_be_its_unique_kind
    {K : Type}
    (actKindOfFaith : K → Prop)
    (first second : K)
    (firstKind : actKindOfFaith first)
    (secondKind : actKindOfFaith second)
    (oneKind : ∀ a b, actKindOfFaith a → actKindOfFaith b → a = b) :
    first = second := oneKind first second firstKind secondKind

/-- II-II.2.2, arg. 2. The objection reasons that belief on God’s authority belongs to every act, whereas a distinguishing mark must be absent from some other member. -/
theorem a_ground_shared_by_every_act_cannot_distinguish_one_subclass_from_another
    {A : Type}
    (faithful groundedInFirstTruth : A → Prop)
    (formalGround : ∀ a, faithful a → groundedInFirstTruth a) :
    ¬ (∃ a, faithful a ∧ ¬ groundedInFirstTruth a) := by
  rintro ⟨a, h, lacks⟩
  exact lacks (formalGround a h)

/-- II-II.2.2, arg. 3. The objection gives the case of one outside faith who nonetheless affirms that God exists. -/
theorem assent_to_existence_taken_barely_need_not_identify_a_faithful_person
    {P : Type}
    (affirmsExistence faithful : P → Prop)
    (outsider : P)
    (affirmation : affirmsExistence outsider)
    (individual : ¬ faithful outsider) :
    ¬ (∀ p, affirmsExistence p → faithful p) := fun h => individual (h outsider affirmation)

/-- II-II.2.2, arg. 4. The objection infers from the will’s own object that motion toward an end cannot characterize intellectual belief. -/
theorem assigning_all_motion_to_an_end_exclusively_to_the_will_would_exclude_intellectual_acts
    {A : Type}
    (movesToEnd elicitedOnlyByWill believing : A → Prop)
    (restriction : ∀ a, movesToEnd a → elicitedOnlyByWill a)
    (intellectual : ∀ a, believing a → ¬ elicitedOnlyByWill a) :
    ∀ a, believing a → ¬ movesToEnd a := fun a h k => intellectual a h (restriction a k)

/-- II-II.2.2, s. c.. The opposing authority attributes the threefold distinction to Augustine. Acceptance of his teaching supports reception of its three expressions. -/
theorem augustines_three_formulas_can_be_related_to_one_object_of_faith
    {F : Type}
    (augustinian acceptedForAnalysis : F → Prop)
    (material formal finalEnd : F)
    (authority : ∀ f, augustinian f → acceptedForAnalysis f)
    (attribution : augustinian material ∧ augustinian formal ∧ augustinian finalEnd) :
    acceptedForAnalysis material ∧ acceptedForAnalysis formal ∧ acceptedForAnalysis finalEnd := ⟨authority material attribution.1, authority formal attribution.2.1, authority finalEnd attribution.2.2⟩

/-- II-II.2.2, ad 1. A material object, an authoritative ground and an end can qualify one act without multiplying its bearers. -/
theorem several_object_relations_can_be_predicated_of_one_believing_act
    {A : Type}
    (hasTopic hasGround hasEnd : A → Prop)
    (act : A)
    (material : hasTopic act)
    (authority : hasGround act)
    (endOfWill : hasEnd act) :
    ∃ a, hasTopic a ∧ hasGround a ∧ hasEnd a := ⟨act, material, authority, endOfWill⟩

/-- II-II.2.2, ad 2. This short reply invokes the first reply: a common formal aspect need not be a rival subclass excluding the material aspect. -/
theorem a_common_ground_and_a_further_relation_can_apply_to_the_same_act
    {A : Type}
    (believes grounded concernsGod : A → Prop)
    (act : A)
    (universalGround : ∀ a, believes a → grounded a)
    (instanceOfFaith : believes act)
    (topic : concernsGod act) :
    ∃ a, grounded a ∧ concernsGod a := ⟨act, universalGround act instanceOfFaith, topic⟩

/-- II-II.2.2, ad 3. Aquinas distinguishes a bare existential affirmation from the fuller conditions under which faith apprehends its object. -/
theorem affirming_existence_is_insufficient_for_assent_to_the_object_as_faith_determines_it
    {P : Type}
    (affirmsExistence graspsConditions affirmsAsFaith : P → Prop)
    (person : P)
    (bareAssent : affirmsExistence person)
    (limitation : ¬ graspsConditions person)
    (objectOfAct : ∀ p, affirmsAsFaith p → graspsConditions p) :
    ∃ p, affirmsExistence p ∧ ¬ affirmsAsFaith p := ⟨person, bareAssent, fun h => limitation (objectOfAct person h)⟩

/-- II-II.2.2, ad 4. Aquinas answers by attributing motion toward the end to the will and the act moved to the intellect. -/
theorem the_will_can_direct_an_act_of_intellect_to_its_final_object
    {A E : Type}
    (actOfIntellect : A → Prop)
    (directedByWill reachesToward : A → E → Prop)
    (belief : A)
    (god : E)
    (intellectual : actOfIntellect belief)
    (motion : directedByWill belief god)
    (directedEnd : ∀ a e, directedByWill a e → reachesToward a e) :
    ∃ a, actOfIntellect a ∧ reachesToward a god := ⟨belief, intellectual, directedEnd belief god motion⟩

/-- II-II.2.3, arg. 1. The objection presumes that the means naturally available suffice for the perfection in question. -/
theorem self_sufficiency_of_natural_endowments_would_exclude_a_required_supernatural_belief
    {M : Type}
    (requiredForEnd natural : M → Prop)
    (faith : M)
    (naturalSufficiency : ∀ m, requiredForEnd m → natural m)
    (exceedsNature : ¬ natural faith) :
    ¬ requiredForEnd faith := fun h => exceedsNature (naturalSufficiency faith h)

/-- II-II.2.3, arg. 2. The objection uses the test of reasons signified by Job and applies an exclusive standard for safe assent. -/
theorem a_demonstrative_test_for_safe_assent_would_exclude_what_cannot_be_resolved_to_first_principles
    {P : Type}
    (safeAssent resolvesToFirstPrinciples : P → Prop)
    (article : P)
    (test : ∀ p, safeAssent p → resolvesToFirstPrinciples p)
    (exceedsProof : ¬ resolvesToFirstPrinciples article) :
    ¬ safeAssent article := fun h => exceedsProof (test article h)

/-- II-II.2.3, arg. 3. The objection reads Romans 1 as supplying the knowledge relevant to salvation; the generality of that scope is the disputed step. -/
theorem extending_natural_vision_to_every_required_truth_would_remove_the_need_for_unseen_belief
    {P : Type}
    (requiredForSalvation seenFromCreatures receivedAsUnseen : P → Prop)
    (scopeOfReason : ∀ p, requiredForSalvation p → seenFromCreatures p)
    (contrastOfActs : ∀ p, seenFromCreatures p → ¬ receivedAsUnseen p) :
    ∀ p, requiredForSalvation p → ¬ receivedAsUnseen p := fun p h => contrastOfActs p (scopeOfReason p h)

/-- II-II.2.3, s. c.. The authority of Hebrews 11 excludes pleasing God without faith. Together with the ordering of salvation this yields a necessary condition. -/
theorem hebrews_makes_faith_a_necessary_condition_for_pleasing_god
    {P : Type}
    (saved pleasing hasFaith : P → Prop)
    (endOfSalvation : ∀ p, saved p → pleasing p)
    (biblicalCondition : ∀ p, pleasing p → hasFaith p) :
    ∀ p, saved p → hasFaith p := fun p h => biblicalCondition p (endOfSalvation p h)

/-- II-II.2.3, ad 1. Aquinas answers that human nature depends on a superior nature for the end in question. -/
theorem a_perfection_depending_on_higher_knowledge_exceeds_natural_self_sufficiency
    {K : Type}
    (neededForEnd naturallyAvailable : K → Prop)
    (higherKnowledge : K)
    (supernaturalEnd : neededForEnd higherKnowledge)
    (receivedFromAbove : ¬ naturallyAvailable higherKnowledge) :
    ¬ (∀ k, neededForEnd k → naturallyAvailable k) := fun h => receivedFromAbove (h higherKnowledge supernaturalEnd)

/-- II-II.2.3, ad 2. Aquinas appeals to the infused light of faith by analogy with the virtuous person’s sound practical judgment. -/
theorem infused_faith_supplies_a_ground_for_discrimination_other_than_a_natural_demonstration
    {P : Type}
    (discriminatesByFaith hasDemonstration canJudge : P → Prop)
    (claim : P)
    (lightOfFaith : discriminatesByFaith claim)
    (noDemonstration : ¬ hasDemonstration claim)
    (discernment : ∀ p, discriminatesByFaith p → canJudge p) :
    ∃ p, canJudge p ∧ ¬ hasDemonstration p := ⟨claim, discernment claim lightOfFaith, noDemonstration⟩

/-- II-II.2.3, ad 3. Aquinas grants the natural knowledge cited from Romans and appeals to Sirach in marking the wider range of faith. -/
theorem some_truth_accessible_to_faith_surpasses_what_reason_reaches_from_creatures
    {P : Type}
    (throughReason throughFaith : P → Prop)
    (common further : P)
    (shared : throughReason common ∧ throughFaith common)
    (revealed : throughFaith further)
    (excess : ¬ throughReason further) :
    (∃ p, throughReason p ∧ throughFaith p) ∧ ¬ (∀ p, throughFaith p → throughReason p) := ⟨⟨common, shared⟩, fun h => excess (h further revealed)⟩

/-- II-II.2.4, arg. 1. The objection treats demonstration’s availability as sufficient and invokes the principle that nothing superfluous is supplied by providence. -/
theorem an_already_sufficient_means_would_make_a_second_means_superfluous_on_the_objections_assumption
    {P : Type}
    (naturallyProvable alternativeSuperfluous mustBeProposedForFaith : P → Prop)
    (claim : P)
    (provability : naturallyProvable claim)
    (sufficiency : ∀ p, naturallyProvable p → alternativeSuperfluous p)
    (providence : ∀ p, mustBeProposedForFaith p → ¬ alternativeSuperfluous p) :
    ¬ mustBeProposedForFaith claim := fun h => providence claim h (sufficiency claim provability)

/-- II-II.2.4, arg. 2. The objection relies on the incompatibility of faith and knowledge in the same knower and passes from demonstrability to possession of a demonstration. -/
theorem treating_provability_as_actual_knowledge_in_every_hearer_would_exclude_belief
    {P : Type}
    (provable known believed : P → Prop)
    (claim : P)
    (inPrinciple : provable claim)
    (possession : ∀ p, provable p → known p)
    (exclusion : ∀ p, known p → ¬ believed p) :
    ¬ believed claim := exclusion claim (possession claim inPrinciple)

/-- II-II.2.4, arg. 3. The objection extends the same reason for an obligation to every knowable object and then appeals to an excluded case. -/
theorem a_uniform_obligation_for_all_knowable_truths_is_incompatible_with_a_single_exception
    {P : Type}
    (knowable obligatory : P → Prop)
    (proposed exceptionCase : P)
    (firstClaim : knowable proposed)
    (otherClaim : knowable exceptionCase)
    (commonReason : ∀ p q, knowable p → knowable q → obligatory p → obligatory q)
    (exceptionToObligation : ¬ obligatory exceptionCase) :
    ¬ obligatory proposed := fun h => exceptionToObligation (commonReason proposed exceptionCase firstClaim otherClaim h)

/-- II-II.2.4, s. c.. The counterauthority adduces divine unity and incorporeality as philosophically demonstrated truths that must also be believed. -/
theorem divine_unity_supplies_a_claim_both_demonstrable_and_proposed_for_faith
    {P : Type}
    (demonstrable proposedForFaith : P → Prop)
    (unity : P)
    (philosophicArgument : demonstrable unity)
    (proposedTeaching : proposedForFaith unity) :
    ¬ (∀ p, demonstrable p → ¬ proposedForFaith p) := fun h => h unity philosophicArgument proposedTeaching

/-- II-II.2.4, ad 1. The reply assesses sufficiency for the human race, which differs from the existence of a demonstration accessible to someone. -/
theorem an_unequal_distribution_of_demonstration_leaves_a_role_for_testimony
    {P : Type}
    (canDemonstrate reachedByTestimony : P → Prop)
    (philosopher learner : P)
    (philosophy : canDemonstrate philosopher)
    (noProof : ¬ canDemonstrate learner)
    (accessible : reachedByTestimony learner) :
    (∃ p, canDemonstrate p) ∧ ∃ p, reachedByTestimony p ∧ ¬ canDemonstrate p := ⟨⟨philosopher, philosophy⟩, learner, accessible, noProof⟩

/-- II-II.2.4, ad 2. The reply restores the knower index to the incompatibility claim from the first question. -/
theorem different_knowers_can_stand_to_one_claim_by_demonstration_and_by_faith
    {P C : Type}
    (knows believes : P → C → Prop)
    (teacher learner : P)
    (claim : C)
    (demonstration : knows teacher claim)
    (reliance : believes learner claim)
    (exclusion : ∀ p c, knows p c → ¬ believes p c) :
    teacher ≠ learner := by
  intro same
  subst learner
  exact exclusion teacher claim demonstration reliance

/-- II-II.2.4, ad 3. The reply assigns a special role to the truths that order human beings toward their end, differentiating knowable claims by their relevance to happiness. -/
theorem knowable_truths_can_differ_in_their_order_to_beatitude
    {P : Type}
    (knowable ordersToBeatitude : P → Prop)
    (first second : P)
    (scientific : knowable first ∧ knowable second)
    (differingEnds : ordersToBeatitude first ∧ ¬ ordersToBeatitude second) :
    ¬ (∀ p q, knowable p → knowable q → (ordersToBeatitude p ↔ ordersToBeatitude q)) := fun h => differingEnds.2 ((h first second scientific.1 scientific.2).1 differingEnds.1)

end Aquinas.AssentAndInquiryDisputed
