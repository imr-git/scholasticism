import Scholasticism.Aquinas.SupplementOrderOfRenewal

namespace Aquinas.Supplement

/-- ST Suppl. 75.1. Job 14 and Ecclesiastes 1 (objection 1). -/
theorem job_would_exclude_all_rising_only_if_the_condition_introduced_by_until_never_occurs
    (E : Type)
    (rises heavenPasses : E → Prop)
    (job : ∀ t, rises t → heavenPasses t)
    (enduring : ∀ t, ¬ heavenPasses t)
    : ¬ (∃ t, rises t) := fun ⟨t,h⟩ => enduring t (job t h)

/-- ST Suppl. 75.1. Abraham, Isaac and Jacob in Matthew 22 (objection 2). -/
theorem a_living_soul_and_a_body_not_alive_at_the_bush_do_not_entail_that_no_future_body_will_live
    (E : Type)
    (thenTime later : E)
    (soulLives bodyLives : E → Prop)
    (bush : soulLives thenTime ∧ ¬ bodyLives thenTime)
    (possibleLater : bodyLives later)
    : (∃ t, soulLives t ∧ ¬ bodyLives t) ∧ ¬ (∀ t, ¬ bodyLives t) := ⟨⟨thenTime,bush⟩,fun h => h later possibleLater⟩

/-- ST Suppl. 75.1. The performer of merit and the supposed instrument (objection 3). -/
theorem paying_only_the_operator_would_suffice_if_the_soul_were_the_whole_operator_and_the_body_only_its_instrument
    (E : Type)
    (body : E)
    (operator rewardOwed : E → Prop)
    (operatorOnly : ¬ operator body)
    (rule : ∀ x, rewardOwed x → operator x)
    : ¬ rewardOwed body := fun h => operatorOnly (rule body h)

/-- ST Suppl. 75.1. The proposed superiority of separated life (objection 4). -/
theorem finality_would_follow_from_maximal_perfection_only_under_the_objections_estimate_of_separation
    (E : Type)
    (separation : E)
    (maximal finalState : E → Prop)
    (assessed : maximal separation)
    (lastState : ∀ x, maximal x → finalState x)
    : finalState separation := lastState separation assessed

/-- ST Suppl. 75.1. Two senses of death (objection 5). -/
theorem permanence_of_one_penalty_extends_to_another_only_if_both_share_the_unexpiated_ground_of_permanence
    (E : Type)
    (spiritual bodily : E)
    (unexpiated permanent : E → Prop)
    (spiritualGround : unexpiated spiritual)
    (proposedParallel : unexpiated spiritual → unexpiated bodily)
    (penalty : ∀ d, unexpiated d → permanent d)
    : permanent bodily := penalty bodily (proposedParallel spiritualGround)

/-- ST Suppl. 75.1. Job 19:25–26 in the Vulgate (contrary argument 1). -/
theorem the_vulgates_skin_and_rising_in_job_require_a_bodily_referent_under_the_contrarys_interpretation
    (E : Type)
    (speaker : E)
    (clothedInSkin bodilyRising : E → Prop)
    (job : clothedInSkin speaker)
    (bodilyReading : ∀ x, clothedInSkin x → bodilyRising x)
    : bodilyRising speaker := bodilyReading speaker job

/-- ST Suppl. 75.1. The superabundance of the gift in Romans 5 (contrary argument 2). -/
theorem overcoming_the_effect_of_adams_sin_extends_to_death_when_death_is_included_among_those_effects
    (E : Type)
    (death : E)
    (effectOfAdam repairedInChrist : E → Prop)
    (romans5 : effectOfAdam death)
    (gift : ∀ x, effectOfAdam x → repairedInChrist x)
    : repairedInChrist death := gift death romans5

/-- ST Suppl. 75.1. Head and members in Romans 6 (contrary argument 3). -/
theorem the_heads_undying_bodily_life_supplies_the_members_pattern_on_the_premise_of_corporate_conformity
    (E : Type)
    (head person : E)
    (memberOf : E → E → Prop)
    (bodilyLife : E → Prop)
    (romans6 : bodilyLife head)
    (member : memberOf person head)
    (conformity : ∀ x y, memberOf x y → bodilyLife y → bodilyLife x)
    : bodilyLife person := conformity person head member romans6

/-- ST Suppl. 75.1. The bearer of the final end (co.). -/
theorem a_complete_good_attained_neither_in_mortal_life_nor_by_a_perpetually_separated_part_requires_the_remaining_embodied_state
    (E : Type)
    (person : E)
    (needsFulfilment mortalLifeSuffices separationSuffices rises : E → Prop)
    (endForPerson : needsFulfilment person)
    (alternatives : ∀ p, needsFulfilment p → mortalLifeSuffices p ∨ separationSuffices p ∨ rises p)
    (presentLimit : ¬ mortalLifeSuffices person)
    (formOfBody : ¬ separationSuffices person)
    : rises person := (alternatives person endForPerson).elim (fun h => False.elim (presentLimit h)) (fun h => h.resolve_left formOfBody)

/-- ST Suppl. 75.1. What passes while substance persists (reply 1). -/
theorem persisting_heavenly_substance_is_compatible_with_an_end_to_the_activity_to_which_job_is_read_as_referring
    (E : Type)
    (earlier later : E)
    (substance activity : E → Prop)
    (continuity : substance earlier ∧ substance later)
    (change : activity earlier ∧ ¬ activity later)
    : ∃ t, substance t ∧ ¬ activity t := ⟨later, continuity.2, change.2⟩

/-- ST Suppl. 75.1. The name Abraham and the subject of the promise (reply 2). -/
theorem recognizing_abrahams_soul_as_a_proper_part_precludes_identifying_the_living_part_with_abraham_as_a_whole
    (E : Type)
    (soul abraham : E)
    (properPart : E → E → Prop)
    (asPart : properPart soul abraham)
    (irreflexive : ∀ x, ¬ properPart x x)
    : soul ≠ abraham := fun h => irreflexive abraham (h ▸ asPart)

/-- ST Suppl. 75.1. Recompense follows the agent (reply 3). -/
theorem recompense_is_owed_to_the_composite_if_the_composite_is_the_agent_of_the_work
    (E : Type)
    (composite soul work : E)
    (performs owed : E → E → Prop)
    (embodiedAction : performs composite work)
    (recompense : ∀ p w, performs p w → owed p w)
    (properPart : soul ≠ composite)
    : owed composite work ∧ soul ≠ composite := ⟨recompense composite work embodiedAction,properPart⟩

/-- ST Suppl. 75.1. The heart’s own perfection (reply 4). -/
theorem the_hearts_motion_shows_that_imitating_immobility_is_not_a_universal_measure_of_a_creatures_perfection
    (E : Type)
    (beating resting : E)
    (imitatesStillness alive : E → Prop)
    (heart : alive beating ∧ ¬ alive resting)
    (resemblance : imitatesStillness resting)
    : ¬ (∀ x, imitatesStillness x → alive x) := fun h => heart.2 (h resting resemblance)

/-- ST Suppl. 75.1. Adam’s fault and final impenitence (reply 5). -/
theorem expiation_of_one_ground_and_persistence_of_the_other_break_the_analogy_of_permanently_imposed_penalties
    (E : Type)
    (adamic impenitent : E)
    (expiated : E → Prop)
    (cross : expiated adamic)
    (persistence : ¬ expiated impenitent)
    : adamic ≠ impenitent ∧ ¬ (∀ x, expiated x) := ⟨fun h => persistence (h ▸ cross),fun h => persistence (h impenitent)⟩

/-- ST Suppl. 75.2. Psalm 1:5 and the scope of in judgment (objection 1). -/
theorem failing_to_rise_for_a_particular_judicial_purpose_excludes_rising_only_if_all_rising_has_that_purpose
    (E : Type)
    (wicked : E)
    (rises reviewed : E → Prop)
    (psalm : ¬ reviewed wicked)
    (narrow : ∀ x, rises x → reviewed x)
    : ¬ rises wicked := fun h => psalm (narrow wicked h)

/-- ST Suppl. 75.2. The force of many in Daniel 12:2 (objection 2). -/
theorem a_particular_assertion_is_compatible_with_universal_scope_whenever_the_domain_has_a_witness
    (E : Type)
    (witness : E)
    (awakens : E → Prop)
    (universal : ∀ x, awakens x)
    : (∃ x, awakens x) ∧ (∀ x, awakens x) := ⟨⟨witness,universal witness⟩,universal⟩

/-- ST Suppl. 75.2. Which conformity to Christ? (objection 3). -/
theorem a_grace_based_conformity_rule_would_restrict_rising_to_those_who_have_borne_the_image
    (E : Type)
    (rises carriesImage good : E → Prop)
    (objector : ∀ x, rises x → carriesImage x)
    (image : ∀ x, carriesImage x → good x)
    : ∀ x, rises x → good x := fun x h => image x (objector x h)

/-- ST Suppl. 75.2. Penalty and the temporal interpretation of death (objection 4). -/
theorem residual_original_fault_would_imply_continued_death_if_rising_always_signified_remission_of_that_fault
    (E : Type)
    (person : E)
    (rises remitted : E → Prop)
    (residual : ¬ remitted person)
    (objector : ∀ x, rises x → remitted x)
    : ¬ rises person := fun h => residual (objector person h)

/-- ST Suppl. 75.2. Two uses of grace (objection 5). -/
theorem equating_grace_received_by_regeneration_with_the_ground_of_every_resurrection_would_exclude_some_who_die_before_birth
    (E : Type)
    (child : E)
    (regenerated rises : E → Prop)
    (caseProposed : ¬ regenerated child)
    (identification : ∀ x, rises x → regenerated x)
    : ¬ rises child := fun h => caseProposed (identification child h)

/-- ST Suppl. 75.2. John 5:25,28 (contrary argument 1). -/
theorem the_universal_call_and_its_vivifying_effect_in_john_extend_the_conclusion_to_every_person_within_its_stated_scope
    (E : Type)
    (inTomb hears lives : E → Prop)
    (call : ∀ x, inTomb x → hears x)
    (gift : ∀ x, hears x → lives x)
    : ∀ x, inTomb x → lives x := fun x h => gift x (call x h)

/-- ST Suppl. 75.2. The Latin of 1 Corinthians 15:51 (contrary argument 2). -/
theorem the_articles_vulgate_reading_of_we_shall_all_rise_excludes_an_exception_inside_its_scope
    (E : Type)
    (person : E)
    (included rises : E → Prop)
    (paul : ∀ x, included x → rises x)
    (scopeOfWe : included person)
    : rises person := paul person scopeOfWe

/-- ST Suppl. 75.2. Reward and penalty (contrary argument 3). -/
theorem an_exhaustive_classification_by_due_recompense_yields_universal_rising_on_the_stated_prerequisite
    (E : Type)
    (dueReward duePenalty rises : E → Prop)
    (alternatives : ∀ x, dueReward x ∨ duePenalty x)
    (conditions : ∀ x, (dueReward x ∨ duePenalty x) → rises x)
    : ∀ x, rises x := fun x => conditions x (alternatives x)

/-- ST Suppl. 75.2. Extending the argument across the species (co.). -/
theorem the_same_argument_from_the_whole_persons_end_extends_to_every_human_when_its_premises_belong_to_the_species
    (E : Type)
    (human needsFulfilment mortalLifeSuffices separationSuffices rises : E → Prop)
    (commonEnd : ∀ x, human x → needsFulfilment x)
    (alternatives : ∀ p, needsFulfilment p → mortalLifeSuffices p ∨ separationSuffices p ∨ rises p)
    (presentLimit : ∀ x, human x → ¬ mortalLifeSuffices x)
    (hylomorphism : ∀ x, human x → ¬ separationSuffices x)
    : ∀ x, human x → rises x := fun x hx => a_complete_good_attained_neither_in_mortal_life_nor_by_a_perpetually_separated_part_requires_the_remaining_embodied_state E x needsFulfilment mortalLifeSuffices separationSuffices rises (commonEnd x hx) alternatives (presentLimit x hx) (hylomorphism x hx)

/-- ST Suppl. 75.2. Two interpretations of the Psalm (reply 1). -/
theorem someone_can_rise_bodily_without_a_new_scrutiny_where_a_prior_judgment_already_settles_the_matter
    (E : Type)
    (person : E)
    (bodilyRises judgedAgain : E → Prop)
    (caseAllowed : bodilyRises person ∧ ¬ judgedAgain person)
    : ¬ (∀ x, bodilyRises x → judgedAgain x) := fun h => caseAllowed.2 (h person caseAllowed.1)

/-- ST Suppl. 75.2. Many and awakening (reply 2). -/
theorem using_awakening_for_a_sensible_experience_gives_a_narrower_predicate_than_bodily_rising
    (E : Type)
    (child : E)
    (rises feelsPenaltyOrGlory : E → Prop)
    (historicCase : rises child ∧ ¬ feelsPenaltyOrGlory child)
    : ¬ (∀ x, rises x → feelsPenaltyOrGlory x) := fun h => historicCase.2 (h child historicCase.1)

/-- ST Suppl. 75.2. Specific nature and grace (reply 3). -/
theorem the_same_repair_of_natural_life_can_extend_to_two_people_without_the_same_likeness_in_glory
    (E : Type)
    (just unjust : E)
    (naturalRepair glory : E → Prop)
    (common : naturalRepair just ∧ naturalRepair unjust)
    (grace : glory just ∧ ¬ glory unjust)
    : (∃ x, naturalRepair x ∧ glory x) ∧ (∃ x, naturalRepair x ∧ ¬ glory x) := ⟨⟨just,common.1,grace.1⟩,⟨unjust,common.2,grace.2⟩⟩

/-- ST Suppl. 75.2. Undergoing death or remaining dead (reply 4). -/
theorem having_undergone_death_completes_a_penalty_of_dying_without_entailing_a_penalty_of_remaining_dead
    (E : Type)
    (person : E)
    (died remainsDead : E → Prop)
    (completed : died person)
    (restored : ¬ remainsDead person)
    : ¬ (∀ x, died x → remainsDead x) := fun h => restored (h person completed)

/-- ST Suppl. 75.2. The ground in the humanity assumed (reply 5). -/
theorem sharing_the_nature_assumed_in_the_incarnation_can_supply_the_ground_of_rising_without_individual_regeneration
    (E : Type)
    (child : E)
    (sharesNature regenerated rises : E → Prop)
    (common : sharesNature child)
    (unregenerated : ¬ regenerated child)
    (incarnationalGround : ∀ x, sharesNature x → rises x)
    : rises child ∧ ¬ regenerated child := ⟨incarnationalGround child common,unregenerated⟩

end Aquinas.Supplement
