import Scholasticism.Lombard.GraceVirtueAndExerciseArguments
import Scholasticism.Aquinas.DivineFavorTheGiftAndItsSubject

namespace Aquinas.TheRootOfInfusedVirtuesAndTheSubjectOfGrace

/-- I-II.110.3, arg. 1. The argument reads the Augustinian expression about faith working by love as a statement of identity. -/
theorem identifying_operating_grace_with_faith_working_by_love_would_class_it_as_virtue
    {H : Type}
    (grace livingFaith : H)
    (virtue : H → Prop)
    (reading : grace = livingFaith)
    (faith : virtue livingFaith) :
    virtue grace := reading.symm ▸ faith

/-- I-II.110.3, ad 1. The first manifestation of grace is the act of faith working by charity. Revealing a source and being identical with it are different relations. -/
theorem the_first_act_in_which_grace_becomes_manifest_can_reveal_its_source_without_being_that_source
    {H : Type}
    (lovingFaith grace : H)
    (manifests derivesFrom : H → H → Prop)
    (sign : manifests lovingFaith grace)
    (operation : derivesFrom lovingFaith grace)
    (prior : ∀ x, ¬ derivesFrom x x) :
    manifests lovingFaith grace ∧ lovingFaith ≠ grace := ⟨sign,fun h => prior grace (h ▸ operation)⟩

/-- I-II.110.3, arg. 2. The argument joins the Aristotelian definition of making a bearer and its work good with the theological definition of a good quality of mind. -/
theorem a_complete_definition_of_virtue_would_class_grace_as_a_virtue_if_its_goodness_were_predicated_in_just_that_sense
    {H : Type}
    (grace : H)
    (perfectsBearer perfectsWork virtue : H → Prop)
    (effects : perfectsBearer grace ∧ perfectsWork grace)
    (definitionOfVirtue : ∀ h, perfectsBearer h → perfectsWork h → virtue h) :
    virtue grace := definitionOfVirtue grace effects.1 effects.2

/-- I-II.110.3, ad 2. Virtue is good as ordered to an existing natural or participated norm. Grace is called good as the root of the corresponding supernatural goodness. -/
theorem the_root_from_which_a_new_goodness_arises_and_the_disposition_measured_by_a_preexisting_nature_have_different_explanatory_roles
    {H : Type}
    (grace virtue : H)
    (givesStandard isMeasuredBy : H → H → Prop)
    (selfGrounds : H → Prop)
    (norm : givesStandard grace virtue)
    (comparison : isMeasuredBy virtue grace)
    (reflexiveConsequence : ∀ h, givesStandard h h → selfGrounds h)
    (excluded : ¬ selfGrounds grace) :
    (givesStandard grace virtue ∧ isMeasuredBy virtue grace) ∧ grace ≠ virtue := ⟨⟨norm,comparison⟩,fun h => excluded (reflexiveConsequence grace (h.symm ▸ norm))⟩

/-- I-II.110.3, arg. 3. The objection uses the four kinds of quality and a further generalization about habits of mind. The conclusion needs both. -/
theorem eliminating_shape_passible_quality_and_natural_power_leaves_disposition_but_identifying_every_mental_disposition_as_virtue_is_an_extra_step
    {H : Type}
    (grace : H)
    (shape affect power disposition virtue : H → Prop)
    (alternatives : shape grace ∨ affect grace ∨ power grace ∨ disposition grace)
    (limits : ¬ shape grace ∧ ¬ affect grace ∧ ¬ power grace)
    (classification : ∀ h, disposition h → virtue h) :
    disposition grace ∧ virtue grace := by
  have d : disposition grace := alternatives.elim (fun h => (limits.1 h).elim) (fun other => other.elim (fun h => (limits.2.1 h).elim) (fun pair => pair.elim (fun h => (limits.2.2 h).elim) id))
  exact ⟨d,classification grace d⟩

/-- I-II.110.3, ad 3. The reply grants the categorical reduction to habit or disposition. It denies the further identification because the root precedes what proceeds from it. -/
theorem a_root_and_its_derived_operative_habit_can_share_the_first_kind_of_quality_without_being_identical
    {H : Type}
    (grace virtue : H)
    (disposition : H → Prop)
    (fromRoot : H → H → Prop)
    (common : disposition grace ∧ disposition virtue)
    (origin : fromRoot virtue grace)
    (asymmetric : ∀ h, ¬ fromRoot h h) :
    (disposition grace ∧ disposition virtue) ∧ grace ≠ virtue := ⟨common,Aquinas.MoralEssenceOfGrace.the_light_of_grace_differs_from_the_virtues_derived_from_it fromRoot grace virtue origin asymmetric⟩

/-- I-II.110.3, s. c.. Different arguments exclude identity with faith and hope on the one hand and charity on the other. The latter uses Augustine on prevenient grace. -/
theorem faith_and_hope_can_survive_without_sanctifying_grace_while_charity_is_distinguished_by_priority_of_origin
    {H P : Type}
    (grace faith hope charity : H)
    (disciple : P)
    (has : P → H → Prop)
    (before : H → H → Prop)
    (exampleOfLapse : has disciple faith ∧ has disciple hope ∧ ¬ has disciple grace)
    (precedes : before grace charity)
    (irreflexive : ∀ h, ¬ before h h) :
    (grace ≠ faith ∧ grace ≠ hope) ∧ grace ≠ charity := ⟨⟨fun e => exampleOfLapse.2.2 (e.symm ▸ exampleOfLapse.1),fun e => exampleOfLapse.2.2 (e.symm ▸ exampleOfLapse.2.1)⟩,fun e => irreflexive charity (e ▸ precedes)⟩

/-- I-II.110.3, co.. Lombard II.26 c.8 reports the same gift preparing the will and assisting action. Aquinas’s distinction follows from the further asymmetric derivation of an operative virtue from the participated divine life. -/
theorem the_two_names_of_one_gift_on_the_reported_account_do_not_identify_the_root_of_supernatural_life_with_a_virtue_derived_from_it
    {H S : Type}
    (gift operative : H)
    (early later : S)
    (prepares assists : H → S → Prop)
    (acts : S → Prop)
    (grace virtue operating cooperating : H → Prop)
    (derives : H → H → Prop)
    (reported : grace gift ∧ virtue gift ∧ prepares gift early ∧ assists gift later)
    (waiting : ¬ acts early)
    (exercise : acts later)
    (firstName : ∀ g, prepares g early → operating g)
    (nextName : ∀ g, assists g later → cooperating g)
    (participation : derives operative gift)
    (priority : ∀ h, ¬ derives h h) :
    ((operating gift ∧ cooperating gift) ∧ early ≠ later) ∧ gift ≠ operative := by
  have master := Lombard.on_the_reported_one_gift_account_the_operating_and_cooperating_names_follow_distinct_effects_of_the_same_virtue gift early later prepares assists acts grace virtue operating cooperating reported waiting exercise firstName nextName
  have distinct := Aquinas.MoralEssenceOfGrace.the_light_of_grace_differs_from_the_virtues_derived_from_it derives gift operative participation priority
  exact ⟨⟨master.1.1,master.2.1.1⟩,distinct⟩

/-- I-II.110.4, arg. 1. The Hypomnesticon compares grace and will to a rider and horse. The inference to inherence requires a bridge between moving and having a power as subject. -/
theorem the_rider_comparison_locates_grace_in_the_will_only_if_everything_that_moves_a_power_inheres_in_that_power
    {H S : Type}
    (grace : H)
    (will : S)
    (moves inheresIn : H → S → Prop)
    (rider : moves grace will)
    (bridge : ∀ h s, moves h s → inheresIn h s) :
    inheresIn grace will := bridge grace will rider

/-- I-II.110.4, ad 1. The rider analogy depicts mover and moved. Aquinas adds a mediated order of operation from grace to virtues in powers, analogous to essence and its powers. -/
theorem grace_can_move_a_power_through_an_infused_virtue_while_its_proper_subject_is_prior_to_that_power
    {H S : Type}
    (grace virtue : H)
    (will essence : S)
    (subjectOf : H → S)
    (fromRoot : H → H → Prop)
    (moves : H → S → Prop)
    (orderOfSubjects : subjectOf grace = essence ∧ essence ≠ will)
    (operation : fromRoot virtue grace ∧ moves virtue will)
    (mediation : ∀ h r s, fromRoot h r → moves h s → moves r s) :
    moves grace will ∧ subjectOf grace ≠ will := ⟨mediation virtue grace will operation.1 operation.2,fun h => orderOfSubjects.2 (orderOfSubjects.1.symm.trans h)⟩

/-- I-II.110.4, arg. 2. The objector reasons from merit in the act to the proper subject of its ultimate principle; the step depends on equal immediacy of all its principles. -/
theorem an_immediate_power_from_which_an_act_proceeds_need_not_exhaust_what_principally_accounts_for_its_merit
    {H S : Type}
    (grace : H)
    (powerOfAct : S)
    (beginsMerit : H → Prop)
    (principleIn : H → S → Prop)
    (principle : beginsMerit grace)
    (transfer : ∀ h, beginsMerit h → principleIn h powerOfAct) :
    principleIn grace powerOfAct := transfer grace principle

/-- I-II.110.4, ad 2. The reply gives a further substantive reason even after referring back. Mediation through a power distinguishes the first principle from the proximate one. -/
theorem grace_reaches_a_meritorious_act_through_virtue_just_as_an_essence_reaches_a_vital_act_through_a_power
    {N : Type}
    (grace virtue act : N)
    (explains : N → N → Prop)
    (root : explains grace virtue)
    (proximate : explains virtue act)
    (indirect : ∀ a b c, explains a b → explains b c → explains a c)
    (priority : ∀ x, ¬ explains x x) :
    explains grace act ∧ grace ≠ virtue := ⟨indirect grace virtue act root proximate,fun eq => priority virtue (eq ▸ root)⟩

/-- I-II.110.4, arg. 3. The objection extends a capacity from human soul to every soul simply as possessing an essence. -/
theorem an_objection_from_plant_and_animal_souls_follows_only_on_a_univocal_sufficient_criterion_of_capacity
    {S : Type}
    (plant : S)
    (hasEssence capable : S → Prop)
    (plantSoul : hasEssence plant)
    (restriction : ¬ capable plant) :
    ¬ (∀ s, hasEssence s → capable s) := fun all => restriction (all plant plantSoul)

/-- I-II.110.4, ad 3. Intellectual species is the condition in the reply. A plant or brute comparing case prevents the universal extension, while particular powers follow the species. -/
theorem capacity_founded_on_the_essence_of_a_rational_soul_does_not_extend_to_everything_that_has_some_soul
    {S : Type}
    (human plant : S)
    (soul rational capacity : S → Prop)
    (caseOfHuman : soul human ∧ rational human)
    (plantSoul : soul plant ∧ ¬ rational plant)
    (condition : ∀ s, capacity s ↔ rational s) :
    (capacity human ∧ ¬ capacity plant) ∧ ¬ (∀ s, soul s → capacity s) := by
  have c := (condition human).2 caseOfHuman.2
  have n := fun h => plantSoul.2 ((condition plant).1 h)
  exact ⟨⟨c,n⟩,fun all => n (all plant plantSoul.1)⟩

/-- I-II.110.4, arg. 4. The objector takes the priority of essence to allow one to conceive the grace-bearing essence without considering any power. -/
theorem priority_in_understanding_becomes_an_objection_only_if_it_allows_abstraction_from_every_power_at_once
    {S : Type}
    (soul : S)
    (essencePrior conceiveWithoutPowers absurd : S → Prop)
    (priority : essencePrior soul)
    (abstraction : ∀ s, essencePrior s → conceiveWithoutPowers s)
    (objection : ∀ s, conceiveWithoutPowers s → absurd s) :
    absurd soul := objection soul (abstraction soul priority)

/-- I-II.110.4, ad 4. Natural properties follow the species. Aquinas concedes a contrary-to-fact supposition to explain how the specific nature would still be denominated by the powers naturally proceeding from it. -/
theorem a_rational_species_can_be_identified_by_its_natural_source_of_powers_even_in_a_counterfactual_supposition_of_their_absence
    {S : Type}
    (soul : S)
    (ofRationalSpecies naturallyGivesPowers hasActualPowers : S → Prop)
    (source : naturallyGivesPowers soul)
    (classification : ∀ s, naturallyGivesPowers s → ofRationalSpecies s) :
    ofRationalSpecies soul ∧ (¬ hasActualPowers soul → ofRationalSpecies soul) := by
  have kind := classification soul source
  exact ⟨kind,fun _ => kind⟩

/-- I-II.110.4, s. c.. Grace is associated with regeneration as children of God. The order to essence first is a metaphysical principle of generation. -/
theorem regeneration_reaches_the_essence_first_if_generation_gives_being_before_it_gives_the_powers_of_operation
    {G : Type}
    (regeneration : G)
    (givesNewBeing foundsPowers : G → Prop)
    (priorToOperations : G → Prop)
    (birth : givesNewBeing regeneration)
    (orderOfGeneration : ∀ g, givesNewBeing g → foundsPowers g)
    (priority : ∀ g, givesNewBeing g → foundsPowers g → priorToOperations g) :
    foundsPowers regeneration ∧ priorToOperations regeneration := by
  have f := orderOfGeneration regeneration birth
  exact ⟨f,priority regeneration birth f⟩

/-- I-II.110.4, co.. Aquinas explicitly depends upon the preceding article. For every operative virtue its derivation from grace excludes identity. If a power were the proper subject of grace, grace itself would count as such a virtue. -/
theorem the_distinction_from_operative_virtue_excludes_a_power_as_the_proper_subject_of_the_root_and_leaves_the_essence
    {H S : Type}
    (grace : H)
    (essence powerOfAct : S)
    (subjectOf : H → S)
    (isOperativeVirtue : H → Prop)
    (derives : H → H → Prop)
    (origin : ∀ v, isOperativeVirtue v → derives v grace)
    (asymmetry : ∀ h, ¬ derives h h)
    (alternatives : subjectOf grace = essence ∨ subjectOf grace = powerOfAct)
    (perfectsPower : subjectOf grace = powerOfAct → isOperativeVirtue grace) :
    subjectOf grace = essence ∧ (∀ v, isOperativeVirtue v → grace ≠ v) := by
  have distinct := fun v (hv : isOperativeVirtue v) => Aquinas.MoralEssenceOfGrace.the_light_of_grace_differs_from_the_virtues_derived_from_it derives grace v (origin v hv) asymmetry
  exact ⟨alternatives.elim id (fun h => (distinct grace (perfectsPower h) rfl).elim),distinct⟩

end Aquinas.TheRootOfInfusedVirtuesAndTheSubjectOfGrace
