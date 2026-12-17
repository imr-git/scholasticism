import Scholasticism.Aquinas.SupplementAffinityAndJudgment

import Scholasticism.Lombard.MixedWorshipAffinityAndSponsorshipArguments

namespace Aquinas.Supplement

/-- ST Suppl. 56.1. The objection from the good of marriage (objection 1). -/
theorem the_first_objection_excludes_a_bar_only_if_no_good_of_marriage_conflicts_with_the_existing_spiritual_friendship
    (E : Type)
    (tie : E)
    (conflictsWithAnEnd barsMarriage : E → Prop)
    (allegation : ¬ conflictsWithAnEnd tie)
    (principle : ∀ x, barsMarriage x → conflictsWithAnEnd x)
    : ¬ barsMarriage tie := fun h => allegation (principle tie h)

/-- ST Suppl. 56.1. Baptizing one’s own child in danger (objection 2). -/
theorem a_subsequent_emergency_baptism_refutes_the_rule_that_every_spiritual_tie_is_incompatible_with_an_existing_marriage
    (E : Type)
    (emergency : E)
    (spiritualKinship marriagePersists : E → Prop)
    (caseAtIssue : spiritualKinship emergency ∧ marriagePersists emergency)
    : ¬ (∀ x, spiritualKinship x → ¬ marriagePersists x) := fun h => h emergency caseAtIssue.1 caseAtIssue.2

/-- ST Suppl. 56.1. A spiritual union and a bodily union (objection 3). -/
theorem the_absence_of_a_bodily_relationship_excludes_an_impediment_only_if_marriage_has_exclusively_bodily_grounds
    (E : Type)
    (spiritualTie : E)
    (bodily impedes : E → Prop)
    (difference : ¬ bodily spiritualTie)
    (exclusivelyBodily : ∀ x, impedes x → bodily x)
    : ¬ impedes spiritualTie := fun h => difference (exclusivelyBodily spiritualTie h)

/-- ST Suppl. 56.1. Two opposed measures of distance (objection 4). -/
theorem opposition_between_two_grounds_does_not_prevent_both_from_excluding_the_same_middle_point
    (E : Type)
    (disparity proximity : E)
    (opposed : E → E → Prop)
    (hinders : E → Prop)
    (contraries : opposed disparity proximity)
    (firstBar : hinders disparity)
    (objectorsPrinciple : ∀ x y, opposed x y → hinders x → ¬ hinders y)
    : ¬ hinders proximity := objectorsPrinciple disparity proximity contraries firstBar

/-- ST Suppl. 56.1. The holiness of the tie (contrary argument 1). -/
theorem an_argument_from_the_sanctity_of_a_spiritual_bond_needs_the_link_between_reverence_and_the_marital_bar
    (E : Type)
    (bodily spiritual : E)
    (sanctity : E → Nat)
    (barsUnion : E → Prop)
    (ranking : sanctity bodily < sanctity spiritual)
    (bodilyRule : barsUnion bodily)
    (transfer : ∀ x y, sanctity x < sanctity y → barsUnion x → barsUnion y)
    : barsUnion spiritual := transfer bodily spiritual ranking bodilyRule

/-- ST Suppl. 56.1. The priority of union of souls (contrary argument 2). -/
theorem ranking_the_union_of_minds_before_the_union_of_bodies_supports_the_contrarys_inference_only_on_a_priority_rule
    (E : Type)
    (spiritual bodily : E)
    (priorTo : E → E → Prop)
    (relevantBar : E → Prop)
    (order : priorTo spiritual bodily)
    (bodilyCase : relevantBar bodily)
    (priority : ∀ x y, priorTo x y → relevantBar y → relevantBar x)
    : relevantBar spiritual := priority spiritual bodily order bodilyCase

inductive OriginOfSpiritualKinship where
  | earlierThanMarriage | laterNecessity | laterDiligentIgnorance | laterDeliberate
structure HistoricalSpousalConsequences where
  bond : Bool
  mayRequest : Bool
  mustRespond : Bool
  deriving DecidableEq
def consequencesOfSpiritualKinship : OriginOfSpiritualKinship → HistoricalSpousalConsequences
  | .earlierThanMarriage => ⟨false, false, false⟩
  | .laterNecessity | .laterDiligentIgnorance => ⟨true, true, true⟩
  | .laterDeliberate => ⟨true, false, true⟩
theorem timing_necessity_diligent_ignorance_and_deliberate_action_determine_different_consequences_of_spiritual_kinship :
    consequencesOfSpiritualKinship .earlierThanMarriage = ⟨false, false, false⟩ ∧
    consequencesOfSpiritualKinship .laterNecessity = ⟨true, true, true⟩ ∧
    consequencesOfSpiritualKinship .laterDiligentIgnorance = ⟨true, true, true⟩ ∧
    consequencesOfSpiritualKinship .laterDeliberate = ⟨true, false, true⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ST Suppl. 56.1. The secondary good of extending friendship (reply 1). -/
theorem an_existing_friendship_can_preclude_the_opportunity_to_extend_a_network_to_someone_new
    (E : Type)
    (spiritualRelative stranger : E)
    (alreadyFriend : E → Prop)
    (already : alreadyFriend spiritualRelative)
    (unrelated : ¬ alreadyFriend stranger)
    : (∃ x, ¬ alreadyFriend x) ∧ ¬ (¬ alreadyFriend spiritualRelative) := ⟨⟨stranger, unrelated⟩, fun h => h already⟩

/-- ST Suppl. 56.1. Two dimensions of marriage (reply 3). -/
theorem a_spiritual_ground_can_bear_on_the_spiritual_dimension_of_marriage_without_becoming_a_bodily_relationship
    (E : Type)
    (tie : E)
    (spiritualGround bodilyGround relevantToMarriage : E → Prop)
    (kind : spiritualGround tie ∧ ¬ bodilyGround tie)
    (spiritualAspect : ∀ x, spiritualGround x → relevantToMarriage x)
    : relevantToMarriage tie ∧ ¬ bodilyGround tie := ⟨spiritualAspect tie kind.1, kind.2⟩

/-- ST Suppl. 56.1. Excess and deficiency (reply 4). -/
theorem a_distance_on_either_side_of_a_required_mean_misses_the_same_target
    (near required far : Nat)
    (nearer : near < required)
    (farther : required < far)
    : near ≠ required ∧ far ≠ required := ⟨Nat.ne_of_lt nearer, Nat.ne_of_gt farther⟩

/-- ST Suppl. 56.2. The objection from the name regeneration (objection 1). -/
theorem limiting_spiritual_generation_to_baptism_would_make_baptism_the_only_ground_under_a_generation_only_rule
    (E : Type)
    (baptism : E)
    (calledGeneration engendersKinship : E → Prop)
    (soleName : ∀ r, calledGeneration r → r = baptism)
    (analogy : ∀ r, engendersKinship r → calledGeneration r)
    : ∀ r, engendersKinship r → r = baptism := fun r h => soleName r (analogy r h)

/-- ST Suppl. 56.2. Character in two sacraments (objection 2). -/
theorem a_character_shared_with_orders_excludes_confirmation_only_if_character_completely_determines_spiritual_kinship
    (E : Type)
    (confirmation orders : E)
    (hasCharacter givesKinship : E → Prop)
    (both : hasCharacter confirmation ∧ hasCharacter orders)
    (ordersCase : ¬ givesKinship orders)
    (uniformity : ∀ x y, hasCharacter x → hasCharacter y → givesKinship x → givesKinship y)
    : ¬ givesKinship confirmation := fun h => ordersCase (uniformity confirmation orders both.1 both.2 h)

/-- ST Suppl. 56.2. A sacrament and a sacramental (objection 3). -/
theorem lower_dignity_of_a_preparatory_rite_excludes_its_effect_only_under_a_uniform_ranking_of_all_rites
    (E : Type)
    (catechesis anointing : E)
    (rank : E → Nat)
    (associatedTie : E → Prop)
    (ranking : rank catechesis < rank anointing)
    (anointingCase : ¬ associatedTie anointing)
    (monotone : ∀ x y, rank x < rank y → associatedTie x → associatedTie y)
    : ¬ associatedTie catechesis := fun h => anointingCase (monotone catechesis anointing ranking h)

/-- ST Suppl. 56.2. Other rites of preparation (objection 4). -/
theorem shared_status_among_preparatory_rites_excludes_a_distinctive_effect_only_if_all_such_rites_are_equivalent
    (E : Type)
    (catechesis other : E)
    (preparesForBaptism givesTie : E → Prop)
    (shared : preparesForBaptism catechesis ∧ preparesForBaptism other)
    (noOrdinaryTie : ¬ givesTie other)
    (sameClass : ∀ x y, preparesForBaptism x → preparesForBaptism y → givesTie x → givesTie y)
    : ¬ givesTie catechesis := fun h => noOrdinaryTie (sameClass catechesis other shared.1 shared.2 h)

/-- ST Suppl. 56.2. Prayer and instruction (objection 5). -/
theorem ordinary_prayers_efficacy_for_good_does_not_determine_the_effect_of_catechesis_without_a_transfer_rule
    (E : Type)
    (prayer catechesis : E)
    (promotesGood : E → Nat)
    (givesKinship : E → Prop)
    (order : promotesGood catechesis ≤ promotesGood prayer)
    (prayerCase : ¬ givesKinship prayer)
    (transfer : ∀ x y, promotesGood x ≤ promotesGood y → givesKinship x → givesKinship y)
    : ¬ givesKinship catechesis := fun h => prayerCase (transfer catechesis prayer order h)

/-- ST Suppl. 56.2. Preaching after baptism (objection 6). -/
theorem valuable_preaching_after_baptism_would_control_the_case_of_earlier_instruction_only_if_value_exhausted_the_causal_respect
    (E : Type)
    (preaching catechesis : E)
    (instructiveValue : E → Nat)
    (givesKinship : E → Prop)
    (ranking : instructiveValue catechesis ≤ instructiveValue preaching)
    (postbaptismal : ¬ givesKinship preaching)
    (transfer : ∀ x y, instructiveValue x ≤ instructiveValue y → givesKinship x → givesKinship y)
    : ¬ givesKinship catechesis := fun h => postbaptismal (transfer catechesis preaching ranking h)

/-- ST Suppl. 56.2. Paul’s language in 1 Corinthians 4 (contrary argument 1). -/
theorem pauls_language_of_begetting_by_the_gospel_relates_instruction_to_generation_if_its_role_is_catechetical
    (E : Type)
    (instruction : E)
    (apostolicBegetting orderedToRegeneration : E → Prop)
    (firstCorinthians : apostolicBegetting instruction)
    (interpretation : ∀ x, apostolicBegetting x → orderedToRegeneration x)
    : orderedToRegeneration instruction := interpretation instruction firstCorinthians

/-- ST Suppl. 56.2. Original and actual sin (contrary argument 2). -/
theorem penance_and_baptism_share_the_removal_of_sin_without_that_feature_alone_specifying_a_regenerative_relationship
    (E : Type)
    (penance baptism : E)
    (removesSin engendersKinship : E → Prop)
    (remission : removesSin penance ∧ removesSin baptism)
    (baptismCase : engendersKinship baptism)
    (commonGround : ∀ x y, removesSin x → removesSin y → engendersKinship x → engendersKinship y)
    : engendersKinship penance := commonGround baptism penance remission.2 remission.1 baptismCase

/-- ST Suppl. 56.2. Pastoral care, instruction and penance (contrary argument 3). -/
theorem the_title_spiritual_father_extends_to_many_offices_while_strict_kinship_requires_a_further_causal_criterion
    (E : Type)
    (pastor : E)
    (calledFather strictKinship : E → Prop)
    (nameApplied : calledFather pastor)
    (proposedDefinition : ∀ x, calledFather x → strictKinship x)
    : strictKinship pastor := proposedDefinition pastor nameApplied

/-- ST Suppl. 56.2. Two phases of birth in the analogy (reply 1). -/
theorem baptism_and_confirmation_can_both_belong_to_the_birth_analogy_by_corresponding_to_different_phases
    (E : Type)
    (baptism confirmation : E)
    (shelteredBirth strengthenedForPublicProfession relevantToGeneration : E → Prop)
    (firstPhase : shelteredBirth baptism)
    (secondPhase : strengthenedForPublicProfession confirmation)
    (inner : ∀ x, shelteredBirth x → relevantToGeneration x)
    (outer : ∀ x, strengthenedForPublicProfession x → relevantToGeneration x)
    : relevantToGeneration baptism ∧ relevantToGeneration confirmation := ⟨inner baptism firstPhase, outer confirmation secondPhase⟩

/-- ST Suppl. 56.2. Receiving a power in orders (reply 2). -/
theorem a_promotion_of_power_that_does_not_regenerate_fails_the_strict_criterion_even_when_it_confers_a_character
    (E : Type)
    (orders : E)
    (promotion regeneration strictKinship : E → Prop)
    (effectOfOrders : promotion orders ∧ ¬ regeneration orders)
    (criterion : ∀ r, strictKinship r → regeneration r)
    : promotion orders ∧ ¬ strictKinship orders := ⟨effectOfOrders.1, fun h => effectOfOrders.2 (criterion orders h)⟩

/-- ST Suppl. 56.2. An analogy with betrothal and a limited opinion (reply 3). -/
theorem a_preparatory_promise_can_have_a_weaker_prohibitory_effect_without_power_to_nullify_a_subsequent_contract
    (E : Type)
    (catechesis : E)
    (professesFutureBaptism barsProspectively nullifiesAfterward : E → Prop)
    (profession : professesFutureBaptism catechesis)
    (reportedOpinion : ∀ x, professesFutureBaptism x → barsProspectively x ∧ ¬ nullifiesAfterward x)
    : barsProspectively catechesis ∧ ¬ nullifiesAfterward catechesis := reportedOpinion catechesis profession

/-- ST Suppl. 56.2. The profession in catechesis (reply 4). -/
theorem one_preparation_can_distinctively_include_a_profession_of_faith_that_other_preparations_lack
    (E : Type)
    (catechesis other : E)
    (preparatory profession : E → Prop)
    (catechetical : preparatory catechesis ∧ profession catechesis)
    (otherCase : preparatory other ∧ ¬ profession other)
    : (∃ r, preparatory r ∧ profession r) ∧ (∃ r, preparatory r ∧ ¬ profession r) := ⟨⟨catechesis, catechetical⟩, ⟨other, otherCase⟩⟩

/-- ST Suppl. 56.2. One response to objections five and six (reply 5). -/
theorem a_profession_of_future_baptism_distinguishes_the_disputed_catechetical_case_from_ordinary_prayer_and_preaching
    (E : Type)
    (catechesis prayer preaching : E)
    (professesFutureBaptism : E → Prop)
    (catechetical : professesFutureBaptism catechesis)
    (ordinaryActs : ¬ professesFutureBaptism prayer ∧ ¬ professesFutureBaptism preaching)
    : catechesis ≠ prayer ∧ catechesis ≠ preaching := ⟨fun h => ordinaryActs.1 (h ▸ catechetical), fun h => ordinaryActs.2 (h ▸ catechetical)⟩

/-- ST Suppl. 56.2. Paul’s instruction as catechesis (reply 6). -/
theorem catechesis_orders_apostolic_instruction_toward_baptism_even_when_instruction_alone_is_not_the_completed_sacrament
    (E : Type)
    (paulsInstruction : E)
    (catechetical orderedToBaptism : E → Prop)
    (reading : catechetical paulsInstruction)
    (direction : ∀ x, catechetical x → orderedToBaptism x)
    : orderedToBaptism paulsInstruction := direction paulsInstruction reading

/-- ST Suppl. 56.2. Healing, regeneration and the confessor’s obligation (reply 7). -/
theorem a_pastoral_safeguard_for_the_penitent_does_not_create_the_heritable_spiritual_kinship_attributed_to_baptism
    (E : Type)
    (confessor son : E)
    (safeguard appliesHeritableBar : E → Prop)
    (personalRestriction : safeguard confessor)
    (noTransmission : ¬ appliesHeritableBar son)
    : ¬ (safeguard confessor → appliesHeritableBar son) := fun h => noTransmission (h personalRestriction)

/-- ST Suppl. 56.2. Being, nourishment and instruction (reply 8). -/
theorem giving_nourishment_or_instruction_can_ground_the_broader_title_of_father_without_supplying_generation
    (E : Type)
    (teacher generator : E)
    (givesInstruction givesBeing calledFather : E → Prop)
    (instruction : givesInstruction teacher ∧ ¬ givesBeing teacher)
    (generation : givesBeing generator)
    (titleOfTeacher : ∀ x, givesInstruction x → calledFather x)
    : calledFather teacher ∧ ¬ givesBeing teacher ∧ givesBeing generator := ⟨titleOfTeacher teacher instruction.1, instruction.2, generation⟩

/-- Supplement 56.2, reply to the eighth argument (XML ad 7). Compare
    Lombard IV.42.2 pl-l4d42c2-d1e115 and d1e121, and Scriptum IV.42
    q.1 a.2 ad 8, CT 20963. The doctrinal premise is that remission through
    healing is distinct from the generation required for proper kinship. -/
theorem penance_can_remove_an_actual_fault_by_healing_without_the_generation_that_would_transmit_a_marriage_bar_to_the_confessors_son {Person Rite : Type}
    (priest sponsor penitent child son : Person) (penance : Rite)
    (receivesPenance sponsors filial directBar : Person → Person → Prop)
    (heals generates removesFault properKin : Rite → Prop) (inheritedBar : Person → Prop)
    (confession : receivesPenance priest penitent) (washing : sponsors sponsor child)
    (penitential : ∀ x y, receivesPenance x y → filial x y)
    (baptismal : ∀ x y, sponsors x y → filial x y)
    (prohibition : ∀ x y, filial x y → directBar x y) (different : son ≠ priest)
    (remedy : heals penance) (remits : ∀ r, heals r → removesFault r)
    (mode : ¬ generates penance)
    (generation : ∀ r, properKin r → generates r)
    (transmission : inheritedBar son → properKin penance) :
    (filial priest penitent ∧ directBar priest penitent) ∧
    (removesFault penance ∧ ¬ properKin penance) ∧
    (¬ inheritedBar son ∧ ¬ (directBar priest penitent → inheritedBar son)) ∧
    ¬ (∀ r, removesFault r → properKin r) := by
  have personal := Lombard.the_prohibition_concerning_the_confessor_and_his_penitent_addresses_the_minister_who_received_her priest sponsor penitent child son
    receivesPenance sponsors filial directBar (fun x y => x = priest ∧ y = penitent)
    confession washing penitential baptismal prohibition different (fun _ _ => Iff.rfl)
  have remission := remits penance remedy
  have noKin : ¬ properKin penance := fun k => mode (generation penance k)
  have noInheritance : ¬ inheritedBar son := fun h => noKin (transmission h)
  have cannotTransfer := a_pastoral_safeguard_for_the_penitent_does_not_create_the_heritable_spiritual_kinship_attributed_to_baptism Person priest son
    (fun x => directBar x penitent) inheritedBar personal.1.2.1 noInheritance
  exact ⟨⟨personal.1.1,personal.1.2.1⟩,⟨remission,noKin⟩,
         ⟨noInheritance,cannotTransfer⟩,fun h => noKin (h penance remission)⟩

end Aquinas.Supplement
