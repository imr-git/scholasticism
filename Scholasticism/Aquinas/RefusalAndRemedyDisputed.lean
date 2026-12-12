import Scholasticism.Aquinas.ObjectsOfInjuriousSpeechDisputed
import Scholasticism.Aquinas.FaithImpenitence

namespace Aquinas.RefusalAndRemedyDisputed

/-- II-II.14.1, arg. 1. Taken as an offense of speech, the name does not cover other deeds Aquinas recognizes as deliberate. -/
theorem the_narrow_sense_of_blasphemy_cannot_exhaust_deliberate_wrongdoing
    {A : Type}
    (deliberate blasphemousSpeech offenseInNarrowSense : A → Prop)
    (deed : A)
    (chosen : deliberate deed)
    (silent : ¬ blasphemousSpeech deed)
    (narrowReading : ∀ a, offenseInNarrowSense a → blasphemousSpeech a) :
    ¬ (∀ a, deliberate a → offenseInNarrowSense a) := fun h => silent (narrowReading deed (h deed chosen))

/-- II-II.14.1, arg. 2. The objection takes Matthew 12 and the division of faults by ignorance, weakness and deliberation to specify different opposites. -/
theorem distinct_opposing_terms_challenge_an_identification_under_a_fixed_relation_of_opposition
    {K : Type}
    (opposite : K → K)
    (againstSpirit againstSon deliberate deficient : K)
    (matthew : opposite againstSpirit = againstSon)
    (division : opposite deliberate = deficient)
    (distinction : againstSon ≠ deficient) :
    againstSpirit ≠ deliberate := fun h => distinction (matthew.symm.trans ((congrArg opposite h).trans division))

/-- II-II.14.1, arg. 3. The objector treats deliberateness as a condition found in different kinds of wrongdoing and the named offense as one kind. -/
theorem a_condition_shared_across_different_species_does_not_pick_out_one_of_them
    {A K : Type}
    (kind : A → K)
    (deliberate : A → Prop)
    (first second : A)
    (chosen : deliberate first ∧ deliberate second)
    (differentKinds : kind first ≠ kind second) :
    ¬ (∃ k, ∀ a, deliberate a → kind a = k) := fun ⟨_, h⟩ => differentKinds ((h first chosen.1).trans (h second chosen.2).symm)

/-- II-II.14.1, s. c.. Peter Lombard, Sentences II, distinction 43 supplies the theological classification. The further description identifies the agent’s deliberate preference. -/
theorem lombards_description_classifies_delight_in_evil_for_its_own_sake_under_two_descriptions
    {A : Type}
    (delightsInWrong deliberate againstSpirit : A → Prop)
    (choice : A)
    (preference : delightsInWrong choice)
    (lombard : ∀ a, delightsInWrong a → againstSpirit a)
    (choiceOfEvil : ∀ a, delightsInWrong a → deliberate a) :
    ∃ a, againstSpirit a ∧ deliberate a := ⟨choice, lombard choice preference, choiceOfEvil choice preference⟩

/-- II-II.14.1, ad 1. Aquinas draws on confession by deed as well as by word to extend the relevant sense of blasphemy to heart and action. -/
theorem an_act_signifying_contempt_can_extend_blasphemy_beyond_spoken_words
    {A : Type}
    (enactsContempt spoken blasphemyInExtendedSense : A → Prop)
    (deed : A)
    (signification : enactsContempt deed)
    (unspoken : ¬ spoken deed)
    (extension : ∀ a, enactsContempt a → blasphemyInExtendedSense a) :
    ¬ (∀ a, blasphemyInExtendedSense a → spoken a) := fun h => unspoken (h deed (extension deed signification))

/-- II-II.14.1, ad 2. Christ as Son of God is called power and wisdom. Within the third reading the reply relates weakness to power and ignorance to wisdom. -/
theorem the_christological_reading_connects_two_sources_of_fault_with_the_power_and_wisdom_ascribed_to_the_son
    {A : Type}
    (ignorance weakness againstWisdom againstPower withinChristologicalReading : A → Prop)
    (wisdom : ∀ a, ignorance a → againstWisdom a)
    (power : ∀ a, weakness a → againstPower a)
    (appropriation : ∀ a, againstWisdom a ∨ againstPower a → withinChristologicalReading a) :
    ∀ a, ignorance a ∨ weakness a → withinChristologicalReading a := fun a h => appropriation a (h.elim (fun i => Or.inl (wisdom a i)) (fun w => Or.inr (power a w)))

/-- II-II.14.1, ad 3. The reply distinguishes habit as a general source of misconduct from the specified rejection of something that would restrain the choice. -/
theorem a_contemptuous_rejection_of_a_particular_gift_has_a_specific_object
    {G A : Type}
    (restrains rejects : G → A → Prop)
    (choiceUnrestrainedBy : A → G → Prop)
    (gift : G)
    (act : A)
    (restraint : restrains gift act)
    (contempt : rejects gift act)
    (removal : ∀ g a, restrains g a → rejects g a → choiceUnrestrainedBy a g) :
    ∃ g, restrains g act ∧ choiceUnrestrainedBy act g := Aquinas.FaithImpenitence.contempt_can_remove_a_restraint_given_by_the_spirit restrains rejects choiceUnrestrainedBy gift act restraint contempt removal

/-- II-II.14.2, arg. 1. The objection places despair under unbelief by treating rejection of divine mercy as denial of the truth about mercy. -/
theorem the_unbelief_objection_requires_a_transition_from_rejecting_mercy_to_denying_it
    {A : Type}
    (despair rejectsMercy deniesMercy unbelief : A → Prop)
    (despairDescription : ∀ a, despair a → rejectsMercy a)
    (contestedStep : ∀ a, rejectsMercy a → deniesMercy a)
    (denial : ∀ a, deniesMercy a → unbelief a) :
    ∀ a, despair a → unbelief a := fun a h => denial a (contestedStep a (despairDescription a h))

/-- II-II.14.2, arg. 2. In the objection the birth of Christ was believed as future by earlier believers and is believed as past by later ones. -/
theorem the_same_faith_can_concern_an_event_under_distinct_temporal_relations
    {B E : Type}
    (objectOf : B → E)
    (beforeBirth afterBirth : B)
    (birth : E)
    (anticipates : B → Prop)
    (earlier : objectOf beforeBirth = birth)
    (later : objectOf afterBirth = birth)
    (times : anticipates beforeBirth ∧ ¬ anticipates afterBirth) :
    ∃ x y, objectOf x = objectOf y ∧ anticipates x ∧ ¬ anticipates y := ⟨beforeBirth, afterBirth, earlier.trans later.symm, times⟩

/-- II-II.14.2, arg. 3. John 1 attributes truth and grace to Christ. The inference to an exclusive attribution of offenses requires an additional premise. -/
theorem an_exclusive_principle_of_attribution_would_give_the_objection_from_john_its_force
    {G : Type}
    (givenThroughChrist attributedOnlyToSon attributedToSpirit : G → Prop)
    (grace : G)
    (john : givenThroughChrist grace)
    (exclusiveReading : ∀ g, givenThroughChrist g → attributedOnlyToSon g)
    (meaningOfOnly : ∀ g, attributedOnlyToSon g → ¬ attributedToSpirit g) :
    ¬ attributedToSpirit grace := meaningOfOnly grace (exclusiveReading grace john)

/-- II-II.14.2, arg. 4. Bernard’s account of refusal to obey and the gloss on simulated repentance supply apparent extra cases. The objection must show that a case lies outside every assigned species. -/
theorem an_unclassified_instance_would_refute_the_completeness_of_the_sixfold_division
    {A K : Type}
    (againstSpirit : A → Prop)
    (fallsUnder : A → K → Prop)
    (enumerated : K → Prop)
    (refusal : A)
    (bernard : againstSpirit refusal)
    (apparentlyExtra : ∀ k, enumerated k → ¬ fallsUnder refusal k) :
    ¬ (∀ a, againstSpirit a → ∃ k, enumerated k ∧ fallsUnder a k) := fun h => let ⟨k, listed, member⟩ := h refusal bernard; apparentlyExtra k listed member

/-- II-II.14.2, s. c.. The collection attributed to Augustine includes those who despair of pardon and those who presume on mercy without merits among descriptions of the offense. -/
theorem the_augustinian_testimonies_supply_instances_under_different_descriptions
    {P : Type}
    (despairsOfPardon presumesWithoutMerit againstSpirit : P → Prop)
    (despairing presumptuous : P)
    (firstCase : despairsOfPardon despairing)
    (secondCase : presumesWithoutMerit presumptuous)
    (firstText : ∀ x, despairsOfPardon x → againstSpirit x)
    (secondText : ∀ x, presumesWithoutMerit x → againstSpirit x) :
    (∃ x, despairsOfPardon x ∧ againstSpirit x) ∧ (∃ x, presumesWithoutMerit x ∧ againstSpirit x) := ⟨⟨despairing, firstCase, firstText despairing firstCase⟩, ⟨presumptuous, secondCase, secondText presumptuous secondCase⟩⟩

/-- II-II.14.2, ad 1. Aquinas distinguishes believing divine justice or mercy from allowing it to restrain a choice. -/
theorem contempt_is_compatible_with_continued_assent_to_the_truth_rejected_in_practice
    {P : Type}
    (assentsToMercy despairs : P → Prop)
    (person : P)
    (belief : assentsToMercy person)
    (despair : despairs person) :
    ¬ (∀ p, despairs p → ¬ assentsToMercy p) := fun h => h person despair belief

/-- II-II.14.2, ad 2. The reply locates the difference between impenitence and obstinacy in what the person resolves about the fault. -/
theorem resolving_never_to_repent_and_resolving_to_persist_have_distinct_formal_objects
    {R O : Type}
    (objectOf : R → O)
    (impenitence obstinacy : R)
    (repentance persistence : O)
    (refusedReturn : objectOf impenitence = repentance)
    (fixedAdherence : objectOf obstinacy = persistence)
    (objects : repentance ≠ persistence) :
    impenitence ≠ obstinacy := fun h => objects (refusedReturn.symm.trans ((congrArg objectOf h).trans fixedAdherence))

/-- II-II.14.2, ad 3. The reply rejects exclusive attribution in the reading of John 1 by specifying how Christ gives truth and grace. -/
theorem a_gift_can_be_given_by_christ_through_the_holy_spirit
    {G : Type}
    (givenByChrist throughSpirit : G → Prop)
    (grace : G)
    (christologicalGift : givenByChrist grace)
    (mannerOfGiving : throughSpirit grace) :
    ¬ (∀ g, givenByChrist g → ¬ throughSpirit g) := fun h => h grace christologicalGift mannerOfGiving

/-- II-II.14.2, ad 4. Aquinas assigns refusal of obedience to obstinacy, feigned penitence to impenitence, and schism to envy of the grace by which members are united. -/
theorem the_three_apparent_additions_are_covered_if_each_refers_to_an_existing_species
    {A : Type}
    (refusal simulation schism obstinacy impenitence envy : A → Prop)
    (act : A)
    (apparentAddition : refusal act ∨ simulation act ∨ schism act)
    (first : ∀ a, refusal a → obstinacy a)
    (second : ∀ a, simulation a → impenitence a)
    (third : ∀ a, schism a → envy a) :
    obstinacy act ∨ impenitence act ∨ envy act := apparentAddition.elim (fun r => Or.inl (first act r)) (fun h => Or.inr (h.elim (fun p => Or.inl (second act p)) (fun s => Or.inr (third act s))))

/-- II-II.14.3, arg. 1. The objection cites divine patience leading the living to repentance and takes absolute irremissibility to rule out all hope for the person. -/
theorem augustines_precept_against_despair_conflicts_with_treating_a_living_person_as_beyond_every_hope
    {P : Type}
    (living shouldDespair absolutelyIrremissible : P → Prop)
    (person : P)
    (stillLiving : living person)
    (augustine : ∀ p, living p → ¬ shouldDespair p)
    (consequence : ∀ p, absolutelyIrremissible p → shouldDespair p) :
    ¬ absolutelyIrremissible person := fun h => augustine person stillLiving (consequence person h)

/-- II-II.14.3, arg. 2. The gloss on the Psalm supplies universal power to heal. The theological comparison takes an absolutely unremissible fault to be beyond divine healing. -/
theorem the_image_of_the_omnipotent_physician_denies_an_absolute_limit_on_divine_healing
    {F : Type}
    (fault healable absolutelyUnremissible : F → Prop)
    (physician : ∀ f, fault f → healable f)
    (absoluteReading : ∀ f, absolutelyUnremissible f → ¬ healable f) :
    ∀ f, fault f → ¬ absolutelyUnremissible f := fun f h r => absoluteReading f r (physician f h)

/-- II-II.14.3, arg. 3. Job’s saying about the angels illustrates a fall from goodness. The objection extends mutability in the other direction by parity. -/
theorem a_fall_from_good_supports_the_return_argument_only_with_a_symmetry_premise
    {S : Type}
    (canMove : S → S → Prop)
    (good evil : S)
    (fall : canMove good evil)
    (parity : ∀ x y, canMove x y → canMove y x) :
    canMove evil good := parity good evil fall

/-- II-II.14.3, s. c.. The cited saying excludes remission in this age and in the age to come. The conclusion uses the division of the times considered in that reading. -/
theorem matthews_two_temporal_clauses_exhaust_a_two_period_reading
    {T : Type}
    (thisAge nextAge : T)
    (remission : T → Prop)
    (times : ∀ t, t = thisAge ∨ t = nextAge)
    (firstClause : ¬ remission thisAge)
    (secondClause : ¬ remission nextAge) :
    ¬ (∃ t, remission t) := fun ⟨t, h⟩ => (times t).elim (fun e => firstClause (e ▸ h)) (fun e => secondClause (e ▸ h))

/-- II-II.14.3, ad 1. Aquinas preserves both the description drawn from Ephesians 2 and the possibility of mercy for the living person. -/
theorem a_description_of_present_distrust_does_not_make_despair_for_a_living_person_appropriate
    {P : Type}
    (living markedByDistrust mayReceiveMercy beyondHope : P → Prop)
    (person : P)
    (described : markedByDistrust person)
    (alive : living person)
    (mercy : ∀ p, living p → mayReceiveMercy p)
    (hope : ∀ p, mayReceiveMercy p → ¬ beyondHope p) :
    markedByDistrust person ∧ ¬ beyondHope person := ⟨described, hope person (mercy person alive)⟩

/-- II-II.14.3, ad 2. The reply identifies the objection’s premise with divine omnipotence. The conditional case reapplies the respondeo’s distinction between the usual remedy and divine healing. -/
theorem a_case_of_divine_healing_can_coexist_with_the_loss_of_an_ordinary_remedy
    {P : Type}
    (ordinaryReturn remedyAvailable healedByGod : P → Prop)
    (person : P)
    (condition : ∀ p, ordinaryReturn p → remedyAvailable p)
    (refusal : ¬ remedyAvailable person)
    (healing : healedByGod person) :
    ¬ ordinaryReturn person ∧ healedByGod person := Aquinas.FaithImpenitence.removing_an_ordinary_remedy_leaves_extraordinary_healing_open ordinaryReturn remedyAvailable healedByGod person condition refusal healing

/-- II-II.14.3, ad 3. Aquinas separates the underlying ability to turn in life from possession of a means the agent has discarded. -/
theorem mutability_of_the_will_is_compatible_with_the_loss_of_a_means_of_return
    {P : Type}
    (changeable hasMeans returnsByOwnMeans : P → Prop)
    (person : P)
    (freeWill : changeable person)
    (discarded : ¬ hasMeans person)
    (dependency : ∀ p, returnsByOwnMeans p → hasMeans p) :
    changeable person ∧ ¬ returnsByOwnMeans person := ⟨freeWill, fun h => discarded (dependency person h)⟩

/-- II-II.14.4, arg. 1. The objection combines a reading of the growth image in Proverbs 4 with the description of what is complete in evil as greatest. -/
theorem the_progression_objection_requires_a_universal_rule_about_prior_lesser_faults
    {A : Type}
    (ofGravestKind earlierLesserFault : A → Prop)
    (offense : A)
    (gravity : ofGravestKind offense)
    (progression : ∀ a, ofGravestKind a → earlierLesserFault a) :
    earlierLesserFault offense := progression offense gravity

/-- II-II.14.4, arg. 2. Aristotle distinguishes committing an unjust deed from acting out of the character of an unjust person. The objection assumes that all deliberate wrongdoing has this latter source. -/
theorem the_aristotelian_objection_is_valid_for_action_in_the_manner_of_an_acquired_unjust_person
    {A : Type}
    (deliberate fromUnjustHabit earlierActs : A → Prop)
    (extension : ∀ a, deliberate a → fromUnjustHabit a)
    (acquisition : ∀ a, fromUnjustHabit a → earlierActs a) :
    ∀ a, deliberate a → earlierActs a := fun a h => acquisition a (extension a h)

/-- II-II.14.4, arg. 3. The objection assumes that every impenitence concerns an earlier fault in the same way as actual repentance concerns what has been done. -/
theorem the_backward_looking_object_of_repentance_requires_an_earlier_fault_when_transferred_to_impenitence
    {P A : Type}
    (impenitent : P → Prop)
    (concernedWithEarlierFault : P → A → Prop)
    (earlierFault : A → Prop)
    (transfer : ∀ p, impenitent p → ∃ a, concernedWithEarlierFault p a)
    (anteriority : ∀ p a, concernedWithEarlierFault p a → earlierFault a) :
    ∀ p, impenitent p → ∃ a, earlierFault a := fun p h => let ⟨a, object⟩ := transfer p h; ⟨a, anteriority p a object⟩

/-- II-II.14.4, s. c.. Sirach 11 concerns sudden divine enrichment. Aquinas’s sed contra introduces the possibility of a sudden suggestion toward evil by an analogy of opposites. -/
theorem the_analogy_of_a_sudden_change_depends_on_an_explicit_parity_between_opposed_changes
    {C : Type}
    (suddenPossible : C → Prop)
    (opposed : C → C)
    (enrichment graveFall : C)
    (sirach : suddenPossible enrichment)
    (analogy : ∀ c, suddenPossible c → suddenPossible (opposed c))
    (application : opposed enrichment = graveFall) :
    suddenPossible graveFall := application ▸ analogy enrichment sirach

/-- II-II.14.4, ad 1. Aquinas distinguishes completeness of a kind from position in a series. People can begin with acts of different degrees. -/
theorem initial_position_in_a_persons_history_does_not_fix_the_kind_of_the_act
    {P A K : Type}
    (initialAct : P → A)
    (kind : A → K)
    (first second : P)
    (differentBeginnings : kind (initialAct first) ≠ kind (initialAct second)) :
    ¬ (∃ k, ∀ p, kind (initialAct p) = k) := fun ⟨_, h⟩ => differentBeginnings ((h first).trans (h second).symm)

/-- II-II.14.4, ad 2. The reply explicitly restricts the Aristotelian objection to the inclination of habit. Deliberate contempt has different conditions. -/
theorem limiting_the_habit_argument_to_acquired_vice_preserves_a_distinct_source_for_a_first_fault
    {A : Type}
    (fromAcquiredVice hadPriorActs contempt : A → Prop)
    (firstFault : A)
    (initial : ¬ hadPriorActs firstFault)
    (acquisition : ∀ a, fromAcquiredVice a → hadPriorActs a)
    (deliberateContempt : contempt firstFault) :
    contempt firstFault ∧ ¬ fromAcquiredVice firstFault := Aquinas.FaithImpenitence.a_first_act_cannot_issue_from_a_habit_formed_by_prior_acts fromAcquiredVice hadPriorActs contempt firstFault initial acquisition deliberateContempt

/-- II-II.14.4, ad 3. Final impenitence presupposes a history of wrongdoing. Aquinas distinguishes the earlier resolution about what one would do if one were to sin. -/
theorem a_conditional_resolution_can_be_made_before_the_fault_that_it_concerns
    {P : Type}
    (hasPastFault resolvesAgainstFutureRepentance : P → Prop)
    (person : P)
    (faultlessPast : ¬ hasPastFault person)
    (conditionalResolution : resolvesAgainstFutureRepentance person) :
    ¬ (∀ p, resolvesAgainstFutureRepentance p → hasPastFault p) := fun h => faultlessPast (h person conditionalResolution)

end Aquinas.RefusalAndRemedyDisputed
