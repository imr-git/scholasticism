import Scholasticism.Lombard.AssumptionAndCompleteHumanityArguments
import Scholasticism.Aquinas.AssumingPerson
import Scholasticism.Aquinas.AdoptionAndTheNaturalSon

namespace Aquinas.WhyTheWordRestores

/-- III.3.8 arg. 1 and ad 1. Grant the proposed advantage concerning the Arian reading of John 14. The imagined alternative still admits a different false inference about the power of the Son. -/
theorem removing_one_occasion_of_error_does_not_remove_every_possible_misreading {Error Order : Type}
    (actual alternative : Order)
    (inferiority incapacity : Error)
    (mayMisread : Order → Error → Prop)
    (arian : mayMisread actual inferiority)
    (granted : ¬ mayMisread alternative inferiority)
    (other : mayMisread alternative incapacity) :
    inferiority ≠ incapacity ∧ (∃ e, mayMisread actual e) ∧ (∃ e, mayMisread alternative e) ∧ ¬ ((¬ mayMisread alternative inferiority) → ∀ e, ¬ mayMisread alternative e) := by
  refine ⟨fun eq => granted (eq ▸ other), ⟨_, arian⟩, ⟨_, other⟩, ?_⟩
  intro claim
  exact claim granted _ other

/-- III.3.8 s.c. In the appeal to Damascene, another victor cannot by itself be the victory of the one who was defeated. Aquinas appropriates this divine work to power. -/
theorem giving_victory_to_the_previously_defeated_preserves_the_subject_of_restoration {Bearer Stage : Type}
    (vanquished substitute : Bearer)
    (before after : Stage)
    (defeated victorious : Stage → Bearer → Prop)
    (loss : defeated before vanquished)
    (reversal : victorious after vanquished)
    (distinct : substitute ≠ vanquished) :
    (∃ x, defeated before x ∧ victorious after x) ∧ ¬ (∀ x, victorious after x → x = substitute) := by
  exact ⟨⟨_, loss, reversal⟩, fun only => distinct (only _ reversal).symm⟩

/-- III.3.8 co. with Lombard III.1 c.1. The identification of the finder with Wisdom and the persistence of the exemplar express two different continuities in restoration. Neither identifies the actions of creating and repairing. -/
theorem the_recovered_image_bearer_and_the_artisans_exemplar_preserve_two_relations_in_repair {Agent Creature : Type}
    (word : Agent)
    (human : Creature)
    (createsThrough recovers : Agent → Creature → Prop)
    (carriesLamp : Agent → Prop)
    (lost marked : Creature → Prop)
    (repairNorm : Creature → Agent → Prop)
    (restoresByExemplar : Agent → Creature → Prop)
    (creation : createsThrough word human)
    (image : marked human)
    (loss : lost human)
    (lamp : ∀ p, carriesLamp p → p = word)
    (finding : ∃ p, carriesLamp p ∧ recovers p human)
    (exemplar : ∀ w c, createsThrough c w → repairNorm w c)
    (craft : ∀ c w, repairNorm w c → lost w → restoresByExemplar c w) :
    (∃ p, carriesLamp p ∧ createsThrough p human ∧ recovers p human) ∧ marked human ∧ repairNorm human word ∧ restoresByExemplar word human := by
  obtain ⟨_, marks, finder⟩ := Lombard.the_wisdom_through_whom_the_lost_image_bearer_was_made_is_the_one_who_recovers_it word human createsThrough recovers carriesLamp lost marked creation image loss lamp finding
  have norm := Aquinas.AssumingPerson.the_form_of_making_can_guide_restoration word human (fun w c => createsThrough c w) repairNorm restoresByExemplar lost creation loss exemplar craft
  exact ⟨finder, marks.2, norm⟩

/-- III.3.8 co. The disciple receives a word and advances in wisdom by participation. A learner who is not personally united supplies a counterexample to identifying the two modes. -/
theorem participation_in_the_teachers_word_does_not_by_itself_establish_personal_union {Person Word : Type}
    (learner : Person)
    (word : Word)
    (receives participates personallyUnited : Person → Word → Prop)
    (growsInWisdom : Person → Prop)
    (lesson : receives learner word)
    (participation : ∀ x w, receives x w → participates x w)
    (instruction : ∀ x, participates x word → growsInWisdom x)
    (ordinaryLearner : ¬ personallyUnited learner word) :
    growsInWisdom learner ∧ ¬ (∀ x, participates x word → personallyUnited x word) := by
  have shared := participation _ _ lesson
  exact ⟨instruction _ shared, fun claim => ordinaryLearner (claim _ shared)⟩

/-- III.3.8 co., Romans 8:17 and 8:29. A particular predestined recipient shares the inheritance through adoptive conformity. The distinction of modes of filiation distinguishes the recipient from the natural Son. -/
theorem conformity_orders_an_adoptive_heir_to_the_natural_son_while_distinguishing_their_filiation {Person : Type}
    (son child : Person)
    (ordained conformed adopted heir natural : Person → Prop)
    (likeSon : Person → Person → Prop)
    (decree : ordained child)
    (pattern : ∀ c, ordained c → conformed c)
    (adoption : ∀ c, conformed c → adopted c)
    (inheritance : ∀ c, adopted c → heir c)
    (byNature : natural son)
    (likeness : ∀ x, adopted x → likeSon x son)
    (participation : ∀ x, adopted x → ¬ natural x) :
    heir child ∧ likeSon child son ∧ son ≠ child := by
  obtain ⟨gift, estate⟩ := Aquinas.AssumingPerson.filiation_as_the_pattern_for_adoption ordained conformed adopted heir pattern adoption inheritance child decree
  obtain ⟨image, distinct, _⟩ := Aquinas.AdoptionAndTheNaturalSon.communication_of_a_perfection_does_not_require_a_deficiency_in_the_giver son child natural adopted likeSon byNature gift likeness participation
  exact ⟨estate, image, distinct⟩

/-- III.3.8 co., Genesis 3. The same rational subject can turn away and be led back. The disorder qualifying the first desire cannot be inferred from the pursuit of knowledge as such. -/
theorem the_disordered_pursuit_of_knowledge_and_a_return_through_wisdom_can_concern_the_same_knower {Person Pursuit : Type}
    (temptation instruction : Pursuit)
    (human : Person)
    (seeks : Person → Pursuit → Prop)
    (disordered wise : Pursuit → Prop)
    (turnsAway ledBack : Person → Pursuit → Prop)
    (fall : seeks human temptation)
    (disorder : disordered temptation)
    (lesson : seeks human instruction)
    (wisdom : wise instruction)
    (rightOrder : ∀ p, wise p → ¬ disordered p)
    (alienation : ∀ x p, seeks x p → disordered p → turnsAway x p)
    (remedy : ∀ x p, seeks x p → wise p → ledBack x p) :
    turnsAway human temptation ∧ ledBack human instruction ∧ temptation ≠ instruction ∧ ¬ (∀ p, seeks human p → disordered p) := by
  have sound := rightOrder _ wisdom
  exact ⟨alienation _ _ fall disorder, remedy _ _ lesson wisdom, fun eq => sound (eq ▸ disorder), fun claim => sound (claim _ lesson)⟩

/-- III.3.8 arg. 2 and ad 2. The Father’s power and mediation through the Word qualify the same act. The likeness of the new creation to the first preserves the order of agents across distinct effects. -/
theorem recreation_can_repeat_the_order_of_creation_from_the_father_through_the_word {Person Work : Type}
    (first newCreation : Work)
    (father word : Person)
    (fromPower throughWord : Work → Person → Prop)
    (isPattern : Work → Work → Prop)
    (original : fromPower first father)
    (through : throughWord first word)
    (different : first ≠ newCreation)
    (analogy : isPattern first newCreation)
    (order : ∀ a b, isPattern a b → fromPower a father → throughWord a word → fromPower b father ∧ throughWord b word) :
    (∃ a, ∃ b, a ≠ b ∧ fromPower a father ∧ throughWord a word ∧ fromPower b father ∧ throughWord b word) ∧ ¬ (fromPower newCreation father → ¬ throughWord newCreation word) := by
  obtain ⟨source, mediator⟩ := order _ _ analogy original through
  exact ⟨⟨_, _, different, original, through, source, mediator⟩, fun exclusive => exclusive source mediator⟩

/-- III.3.8 arg. 3 and ad 3. The gift belongs to Father and Son. Forgiveness through the Spirit in the proposed order does not require personal assumption by the Spirit. -/
theorem remission_through_the_spirit_as_gift_is_compatible_with_the_incarnation_of_the_giver {Person Recipient : Type}
    (father son spirit : Person)
    (sinner : Recipient)
    (giftOf : Person → Person → Prop)
    (forgivenThrough : Recipient → Person → Prop)
    (incarnate : Person → Prop)
    (fromFather : giftOf spirit father)
    (fromSon : giftOf spirit son)
    (remission : forgivenThrough sinner spirit)
    (giver : incarnate son)
    (personal : ∀ p, incarnate p → p = son)
    (distinct : spirit ≠ son) :
    (∃ g, giftOf g father ∧ giftOf g son ∧ forgivenThrough sinner g) ∧ incarnate son ∧ ¬ (forgivenThrough sinner spirit → incarnate spirit) := by
  exact ⟨⟨_, fromFather, fromSon, remission⟩, giver, fun claim => distinct (personal _ (claim remission))⟩

/-- III.3.8 co. Ordinary participation explains a creature in its species. The separate theological premise about personal union specifies its end. The end of the restoration does not imply that every creature already has it. -/
theorem an_exemplary_likeness_received_mutably_can_be_ordered_to_stable_perfection_through_personal_union {Creature Word : Type}
    (human other : Creature)
    (word : Word)
    (participates personallyUnited : Creature → Word → Prop)
    (mutable orderedToStability : Creature → Prop)
    (made : participates human word)
    (common : participates other word)
    (originalMode : ∀ x, participates x word → mutable x)
    (unionWithHumanity : personallyUnited human word)
    (endOfUnion : ∀ x, personallyUnited x word → orderedToStability x)
    (ordinaryCase : ¬ personallyUnited other word) :
    mutable human ∧ orderedToStability human ∧ ¬ (∀ x, participates x word → personallyUnited x word) := by
  exact ⟨originalMode _ made, endOfUnion _ unionWithHumanity, fun allCases => ordinaryCase (allCases _ common)⟩

end Aquinas.WhyTheWordRestores
