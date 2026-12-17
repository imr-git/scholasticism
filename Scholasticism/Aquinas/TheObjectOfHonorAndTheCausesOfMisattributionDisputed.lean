import Scholasticism.Aquinas.VisibleSignsAndThePrototypeOfReligiousHonorDisputed

namespace Aquinas.TheObjectOfHonorAndTheCausesOfMisattributionDisputed

/-- II-II.94.3, arg. 1. The first objection appeals to the Ethics. It would rank the respective faults by opposing them to higher and lower goods. That inference requires the ordering of goods to transfer to every corresponding injury. -/
theorem ranking_interior_and_exterior_worship_settles_the_ranking_of_faults_only_under_a_rule_about_their_opposites
    {G A : Type}
    (higher : G → G → Prop)
    (opposes : A → G → Prop)
    (graver : A → A → Prop)
    (interior exterior : G)
    (internalFault outwardFault : A)
    (rank : higher interior exterior)
    (one : opposes internalFault interior)
    (two : opposes outwardFault exterior)
    (transfer : ∀ a b x y, opposes a x → opposes b y → higher x y → graver a b) :
    graver internalFault outwardFault := transfer internalFault outwardFault interior exterior one two rank

/-- II-II.94.3, arg. 2. The objection considers blasphemy a more direct affront than misdirected worship. Its comparison of gravity depends both on this ordering and on treating directness as decisive. -/
theorem the_comparison_with_blasphemy_requires_a_measure_of_directness_and_an_order_preserved_by_that_measure
    {A : Type}
    (moreDirect graver : A → A → Prop)
    (blasphemy misplacedHonor : A)
    (comparison : moreDirect blasphemy misplacedHonor)
    (measure : ∀ a b, moreDirect a b → graver a b) :
    graver blasphemy misplacedHonor := measure blasphemy misplacedHonor comparison

/-- II-II.94.3, arg. 3. The objection reads Romans 1 as a sequence from one fault to another treated as its punishment. A ranking by gravity does not follow from that sequence without an independent comparative premise. -/
theorem the_argument_from_a_punishment_in_romans_one_requires_every_punitive_consequence_to_be_graver
    {A : Type}
    (punitiveConsequenceOf graver : A → A → Prop)
    (later earlier : A)
    (romansReading : punitiveConsequenceOf later earlier)
    (assumedOrdering : ∀ a b, punitiveConsequenceOf a b → graver a b) :
    graver later earlier := assumedOrdering later earlier romansReading

/-- II-II.94.3, arg. 4. The objection invokes Augustine’s polemical comparison with Manichaeism. A particular comparison determines a universal one only if no other corresponding pair breaks the proposed ordering. -/
theorem a_comparison_of_two_particular_doctrines_does_not_order_every_instance_of_their_general_kinds
    {A : Type}
    (doctrinalError misplacedCult : A → Prop)
    (graver : A → A → Prop)
    (particularError otherError practice : A)
    (reported : graver particularError practice)
    (otherKind : doctrinalError otherError)
    (worship : misplacedCult practice)
    (difference : ¬ graver otherError practice) :
    graver particularError practice ∧ ¬ (∀ a b, doctrinalError a → misplacedCult b → graver a b) := ⟨reported, fun h => difference (h otherError practice otherKind worship)⟩

/-- II-II.94.3, arg. 5. The objector appeals to a gloss saying nearly equal. The distinction between nearness and identity undercuts an inference that needs strictly equal rank. -/
theorem the_glosss_near_equality_in_galatians_does_not_require_exact_equality
    {A : Type}
    (nearInRank equalInRank : A → A → Prop)
    (observedRite idolatrousRite : A)
    (gloss : nearInRank observedRite idolatrousRite)
    (distinction : ¬ equalInRank observedRite idolatrousRite) :
    ¬ (∀ a b, nearInRank a b → equalInRank a b) := fun h => distinction (h observedRite idolatrousRite gloss)

/-- II-II.94.3, s. c.. The contrary cites a gloss on Leviticus, comparing moral faults under the figure of impurity of soul. Its ranking concerns the figurative moral objects rather than making an inference from a bodily condition. -/
theorem the_gloss_distinguishes_a_spiritual_ranking_from_the_material_circumstance_in_leviticus
    {A : Type}
    (moralFault measuredByGloss : A → Prop)
    (idolatry : A)
    (classification : moralFault idolatry)
    (moralReading : ∀ a, moralFault a → measuredByGloss a) :
    ∃ a, moralFault a ∧ measuredByGloss a := ⟨idolatry, classification, moralReading idolatry classification⟩

/-- II-II.94.3, ad 1. Aquinas distinguishes the sincere and simulated cases. In one case a further act accompanies the interior assent, and in the other the exterior sign contradicts the actual belief. -/
theorem outward_cult_can_add_an_act_to_interior_assent_or_make_a_false_profession_when_that_assent_is_absent
    {A : Type}
    (exteriorCult inwardlyAssents falseProfession : A → Prop)
    (sincere simulated : A)
    (first : exteriorCult sincere)
    (faithOfFirst : inwardlyAssents sincere)
    (second : exteriorCult simulated)
    (noAssent : ¬ inwardlyAssents simulated)
    (mismatch : ∀ a, exteriorCult a → ¬ inwardlyAssents a → falseProfession a) :
    (exteriorCult sincere ∧ inwardlyAssents sincere) ∧ (falseProfession simulated ∧ sincere ≠ simulated) := ⟨⟨first, faithOfFirst⟩, mismatch simulated second noAssent, fun e => noAssent (e ▸ faithOfFirst)⟩

/-- II-II.94.3, ad 2. The reply locates in the act of diverted honor a practical denial of exclusive divine dominion. Describing it as an act does not separate it from every challenge to the profession of faith. -/
theorem an_outward_act_may_itself_contest_the_claim_that_divine_dominion_is_unique
    {A : Type}
    (divertsExclusiveHonor practicallyContradicts exclusiveClaimContested : A → Prop)
    (rite : A)
    (objectOfAct : divertsExclusiveHonor rite)
    (significance : ∀ a, divertsExclusiveHonor a → practicallyContradicts a)
    (effect : ∀ a, practicallyContradicts a → exclusiveClaimContested a) :
    exclusiveClaimContested rite := effect rite (significance rite objectOfAct)

/-- II-II.94.3, ad 3. Aquinas distinguishes how manifest a consequence is from how grave it is. The structure of the argument does not require endorsing the sexual hierarchy he ascribes to Romans 1. -/
theorem comparative_visibility_of_a_punishment_does_not_establish_its_comparative_gravity
    {A : Type}
    (moreManifest graver : A → A → Prop)
    (consequence earlier : A)
    (visible : moreManifest consequence earlier)
    (lesser : ¬ graver consequence earlier) :
    ¬ (∀ a b, moreManifest a b → graver a b) := fun h => lesser (h consequence earlier visible)

/-- II-II.94.3, ad 4. The reply gives Augustine’s example a particular ground in a profession of two opposed deities. Aquinas distinguishes a class of other doctrinal errors whose adherents still profess one God. -/
theorem the_specific_dualism_in_augustines_comparison_blocks_a_universal_ranking_of_all_other_doctrinal_errors
    {A : Type}
    (doctrinalError claimsTwoOpposedDeities : A → Prop)
    (otherCreed : A)
    (other : doctrinalError otherCreed)
    (oneGod : ¬ claimsTwoOpposedDeities otherCreed) :
    ¬ (∀ a, doctrinalError a → claimsTwoOpposedDeities a) := fun h => oneGod (h otherCreed other)

/-- II-II.94.3, ad 5. Aquinas interprets the gloss’s nearness through common genus. The conclusion does not identify the different specific descriptions under which he places the two acts. -/
theorem placing_two_acts_under_a_common_genus_does_not_identify_their_particular_species
    {A G S : Type}
    (genus : A → G)
    (species : A → S)
    (one two : A)
    (common : genus one = genus two)
    (distinct : species one ≠ species two) :
    ¬ (∀ a b, genus a = genus b → species a = species b) := fun h => distinct (h one two common)

/-- II-II.94.4, arg. 1. The objection divides possible human causes into nature, virtue and fault and denies each. Aquinas later disputes the exclusion of a preparatory human fault. -/
theorem the_objection_by_elimination_needs_all_three_proposed_human_grounds_to_be_excluded
    {A : Type}
    (hasHumanCause fromNature fromVirtue fromFault : A → Prop)
    (cult : A)
    (division : ∀ a, hasHumanCause a → fromNature a ∨ fromVirtue a ∨ fromFault a)
    (first : ¬ fromNature cult)
    (second : ¬ fromVirtue cult)
    (third : ¬ fromFault cult) :
    ¬ hasHumanCause cult := fun h => (division cult h).elim first (fun other => other.elim second third)

/-- II-II.94.4, arg. 2. The objection juxtaposes differing reports of beginnings and decline. Temporal variation can disprove continuous presence, but reaches human causation only under a premise requiring causes in every age to have the same effects. -/
theorem the_historical_objection_moves_from_human_causation_to_presence_in_every_age
    {E : Type}
    (presentIn : E → Prop)
    (early : E)
    (hasHumanCause : Prop)
    (absence : ¬ presentIn early)
    (universalization : hasHumanCause → ∀ e, presentIn e) :
    ¬ hasHumanCause := fun h => absence (universalization h early)

/-- II-II.94.4, arg. 3. The objection adduces Augustine on a further agency which completes the practice. The source of completion can differ from what disposes people to receive it. -/
theorem attributing_a_completing_cause_to_another_agent_leaves_the_question_of_human_preparation_open
    {C : Type}
    (prepares completes : C → Prop)
    (humanAttachment allegedAgency : C)
    (preparation : prepares humanAttachment)
    (limited : ¬ completes humanAttachment)
    (completion : completes allegedAgency) :
    ∃ c d, prepares c ∧ completes d ∧ c ≠ d := Aquinas.IdolatryAndHonor.disposition_and_completion_need_not_be_the_same_causal_contribution prepares completes humanAttachment allegedAgency preparation limited completion

/-- II-II.94.4, s. c.. Wisdom 14 is cited for human invention. On this reading at least one human contribution appears in the account, without implying that the contribution is sufficient on its own. -/
theorem wisdom_fourteen_attributes_a_role_to_human_invention_in_the_genesis_of_the_practice
    {C : Type}
    (humanContributes sufficientOnItsOwn : C → Prop)
    (invention : C)
    (wisdom : humanContributes invention)
    (preparationOnly : ¬ sufficientOnItsOwn invention) :
    ∃ c, humanContributes c ∧ ¬ sufficientOnItsOwn c := ⟨invention, wisdom, preparationOnly⟩

/-- II-II.94.4, ad 1. Aquinas distinguishes a fault at an earlier stage from faults produced or occasioned later. The two directed causal claims can therefore coexist without requiring a practice to precede itself. -/
theorem an_earlier_fault_can_dispose_to_a_practice_which_later_occasions_further_faults
    {A : Type}
    (precedes : A → A → Prop)
    (earlierFault practice laterFault : A)
    (preparation : precedes earlierFault practice)
    (occasion : precedes practice laterFault)
    (transitiveOrder : ∀ a b c, precedes a b → precedes b c → precedes a c)
    (irreflexive : ∀ a, ¬ precedes a a) :
    precedes earlierFault laterFault ∧ earlierFault ≠ laterFault := let h := transitiveOrder earlierFault practice laterFault preparation occasion; ⟨h, fun e => irreflexive laterFault (e ▸ h)⟩

/-- II-II.94.4, ad 2. Aquinas’s history assigns continuing memory of creation and later Christian teaching to different epochs. Such differential conditions distinguish susceptibility from the universal occurrence of the cult. -/
theorem theological_reasons_assigned_to_different_ages_are_consistent_with_a_human_disposition_that_does_not_always_issue_in_the_same_act
    {E : Type}
    (vulnerableToError practiceOccurs : E → Prop)
    (early : E)
    (disposition : vulnerableToError early)
    (restraint : ¬ practiceOccurs early) :
    ¬ (∀ e, vulnerableToError e → practiceOccurs e) := fun h => restraint (h early disposition)

/-- II-II.94.4, ad 3. The final reply identifies the preceding objection as an argument about completion. Identifying a completing cause leaves room for a distinct preparatory contribution. -/
theorem the_reply_to_augustines_authority_limits_its_explanatory_work_to_the_completing_cause
    {C : Type}
    (prepares completes : C → Prop)
    (disposition completingAgency : C)
    (preparesCase : prepares disposition)
    (notSufficient : ¬ completes disposition)
    (completesCase : completes completingAgency) :
    ∃ c d, prepares c ∧ completes d ∧ c ≠ d := attributing_a_completing_cause_to_another_agent_leaves_the_question_of_human_preparation_open prepares completes disposition completingAgency preparesCase notSufficient completesCase

end Aquinas.TheObjectOfHonorAndTheCausesOfMisattributionDisputed
