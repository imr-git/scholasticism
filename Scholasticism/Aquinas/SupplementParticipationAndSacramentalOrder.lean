import Scholasticism.Aquinas.SupplementRenewedDangerAndRepetition

namespace Aquinas.Supplement

/-- ST Suppl. 34.1. Liberty and servitude (objection 1). -/
theorem christian_liberty_would_exclude_order_if_every_relation_of_subjection_were_servile
    (E : Type)
    (church : E)
    (ordered hasSubjection servile freeInChrist : E → Prop)
    (freedom : freeInChrist church)
    (distinction : ∀ x, freeInChrist x → ¬ servile x)
    (subordination : ∀ x, ordered x → hasSubjection x)
    (assimilation : ∀ x, hasSubjection x → servile x)
    : ¬ ordered church := fun h => distinction church freedom (assimilation church (subordination church h))

/-- ST Suppl. 34.1. Esteeming another above oneself (objection 2). -/
theorem mutual_humility_would_exclude_office_if_judgments_of_merit_determined_relative_office
    (E : Type)
    (minister neighbor : E)
    (esteemsSuperior officeAbove : E → E → Prop)
    (philippians : esteemsSuperior minister neighbor)
    (sameRespect : ∀ x y, esteemsSuperior x y → ¬ officeAbove x y)
    : ¬ officeAbove minister neighbor := sameRespect minister neighbor philippians

/-- ST Suppl. 34.1. Human and angelic distinctions (objection 3). -/
theorem common_nature_and_unknown_merits_exclude_rank_only_if_one_of_those_two_differences_must_ground_it
    (E : Type)
    (people : E)
    (ranked distinctNatures knownGraceDifferences : E → Prop)
    (humanNature : ¬ distinctNatures people)
    (hiddenGrace : ¬ knownGraceDifferences people)
    (analogy : ∀ x, ranked x → distinctNatures x ∨ knownGraceDifferences x)
    : ¬ ranked people := fun h => (analogy people h).elim humanNature hiddenGrace

/-- ST Suppl. 34.1. The origin of an ordered Church (contrary argument 1). -/
theorem the_order_of_what_comes_from_god_applies_to_the_church_on_the_stated_account_of_its_origin
    (E : Type)
    (church : E)
    (fromGod ordered : E → Prop)
    (foundation : fromGod church)
    (romans : ∀ x, fromGod x → ordered x)
    : ordered church := romans church foundation

/-- ST Suppl. 34.1. Nature, the Church and glory (contrary argument 2). -/
theorem order_at_both_ends_supports_an_ordered_intermediate_state_under_a_continuity_principle
    (E : Type)
    (nature church glory : E)
    (liesBetween : E → E → E → Prop)
    (orderPresent : E → Prop)
    (middleState : liesBetween church nature glory)
    (ends : orderPresent nature ∧ orderPresent glory)
    (continuity : ∀ m x y, liesBetween m x y → orderPresent x → orderPresent y → orderPresent m)
    : orderPresent church := continuity church nature glory middleState ends.1 ends.2

/-- ST Suppl. 34.1. Whose good is sought (reply 1). -/
theorem authority_exercised_for_subjects_can_be_ordered_without_exhibiting_the_servitude_opposed_to_liberty
    (E : Type)
    (office : E)
    (ordered benefitsSubjects usesForOwnBenefit servile : E → Prop)
    (service : ordered office ∧ benefitsSubjects office)
    (orientation : ¬ usesForOwnBenefit office)
    (servitude : ∀ x, servile x → usesForOwnBenefit x)
    : ∃ x, ordered x ∧ benefitsSubjects x ∧ ¬ servile x := ⟨office, service.1, service.2, fun h => orientation (servitude office h)⟩

/-- ST Suppl. 34.1. Keeping the comparison in its proper respect (reply 2). -/
theorem the_same_person_can_esteem_another_above_him_in_merit_while_holding_a_higher_office
    (E : Type)
    (minister neighbor : E)
    (esteemsGreaterMerit officeAbove : E → E → Prop)
    (humility : esteemsGreaterMerit minister neighbor)
    (appointment : officeAbove minister neighbor)
    : ¬ (∀ x y, esteemsGreaterMerit x y → ¬ officeAbove x y) := fun h => h minister neighbor humility appointment

/-- ST Suppl. 34.1. Distribution of gifts and power to dispense their causes (reply 3). -/
theorem the_order_of_a_cause_of_grace_can_be_identified_by_power_without_measuring_recipients_grace
    (E F : Type)
    (minister other : E)
    (powerRank graceRank : E → F)
    (differentAuthority : powerRank minister ≠ powerRank other)
    (equalGraceInCase : graceRank minister = graceRank other)
    : ¬ (∀ x y, graceRank x = graceRank y → powerRank x = powerRank y) := fun h => differentAuthority (h minister other equalGraceInCase)

/-- ST Suppl. 34.2. A proposed part in a definition of the whole (objection 1). -/
theorem the_objection_to_a_genus_taken_from_a_part_requires_identifying_the_exterior_seal_with_the_interior_character
    (E : Type)
    (sealName character : E)
    (strictlyPartial admissibleGenus : E → Prop)
    (identification : sealName = character)
    (innerPart : strictlyPartial character)
    (rule : ∀ x, strictlyPartial x → ¬ admissibleGenus x)
    : ¬ admissibleGenus sealName := fun h => rule character innerPart (identification ▸ h)

/-- ST Suppl. 34.2. A character in two sacraments (objection 2). -/
theorem the_omission_of_character_from_baptisms_definition_transfers_only_if_shared_effects_have_the_same_definitional_rank
    (E : Type)
    (baptism orders : E)
    (imprints definesByCharacter : E → Prop)
    (shared : imprints baptism ∧ imprints orders)
    (omission : ¬ definesByCharacter baptism)
    (parallel : ∀ x y, imprints x → imprints y → (definesByCharacter x ↔ definesByCharacter y))
    : ¬ definesByCharacter orders := fun h => omission ((parallel baptism orders shared.1 shared.2).mpr h)

/-- ST Suppl. 34.2. An overly broad sense of power (objection 3). -/
theorem a_definition_by_sign_and_unspecified_spiritual_power_would_cover_baptism_as_well_as_orders
    (E : Type)
    (baptism orders : E)
    (sign grantsPower fitsFormula : E → Prop)
    (different : baptism ≠ orders)
    (baptizes : sign baptism ∧ grantsPower baptism)
    (broadFormula : ∀ x, sign x → grantsPower x → fitsFormula x)
    : ∃ x, fitsFormula x ∧ x ≠ orders := ⟨baptism, broadFormula baptism baptizes.1 baptizes.2, different⟩

/-- ST Suppl. 34.2. Two endpoints of one ordering (objection 4). -/
theorem participation_on_the_lower_side_of_a_relation_need_not_bring_the_power_of_superiority
    (E : Type)
    (lower : E)
    (inOrderRelation powerOfPreeminence : E → Prop)
    (endpoint : inOrderRelation lower)
    (noHigherOffice : ¬ powerOfPreeminence lower)
    : ¬ (∀ x, inOrderRelation x → powerOfPreeminence x) := fun h => noHigherOffice (h lower endpoint)

/-- ST Suppl. 34.2. Two readings of seal (reply 1). -/
theorem an_exterior_sign_and_an_enduring_interior_character_can_differ_as_to_persistence
    (E : Type)
    (exterior interior : E)
    (persistsAfterConferral : E → Prop)
    (exteriorPasses : ¬ persistsAfterConferral exterior)
    (characterRemains : persistsAfterConferral interior)
    : exterior ≠ interior := fun h => exteriorPasses (h ▸ characterRemains)

/-- ST Suppl. 34.2. The principal effect belongs in the definition (reply 2). -/
theorem different_principal_effects_support_different_definitions_despite_a_shared_character
    (E F : Type)
    (baptism orders : E)
    (cleansing power : F)
    (principal : E → F)
    (differentEffects : cleansing ≠ power)
    (baptismalEnd : principal baptism = cleansing)
    (ordinalEnd : principal orders = power)
    : principal baptism ≠ principal orders := fun h => differentEffects (baptismalEnd.symm.trans (h.trans ordinalEnd))

/-- ST Suppl. 34.2. Receiving and dispensing (reply 3). -/
theorem receptivity_in_baptism_fails_to_satisfy_a_definition_requiring_active_preeminent_power
    (E : Type)
    (baptism : E)
    (receivesCapacity activeMinisterialPower fitsDefinition : E → Prop)
    (baptismalGift : receivesCapacity baptism ∧ ¬ activeMinisterialPower baptism)
    (strictSense : ∀ x, fitsDefinition x → activeMinisterialPower x)
    : receivesCapacity baptism ∧ ¬ fitsDefinition baptism := ⟨baptismalGift.1, fun h => baptismalGift.2 (strictSense baptism h)⟩

/-- ST Suppl. 34.2. Ordering as relation and as grade (reply 4). -/
theorem a_relation_shared_by_two_endpoints_can_determine_a_different_predicate_of_rank_at_only_one
    (E : Type)
    (higher lower : E)
    (participatesInRelation holdsEminentGrade : E → Prop)
    (twoEndpoints : participatesInRelation higher ∧ participatesInRelation lower)
    (grades : holdsEminentGrade higher ∧ ¬ holdsEminentGrade lower)
    : (∃ x, participatesInRelation x ∧ holdsEminentGrade x) ∧ (∃ x, participatesInRelation x ∧ ¬ holdsEminentGrade x) := ⟨⟨higher, twoEndpoints.1, grades.1⟩, ⟨lower, twoEndpoints.2, grades.2⟩⟩

/-- ST Suppl. 34.3. Hugh and Isidore on a material element and a power (objection 1). -/
theorem the_absence_of_material_meaning_in_the_name_excludes_a_sacrament_only_if_the_name_expresses_every_constituent
    (E : Type)
    (order : E)
    (materialNamed materiallyConferred sacrament : E → Prop)
    (name : ¬ materialNamed order)
    (transparency : ∀ x, materiallyConferred x → materialNamed x)
    (definitionOfSigns : ∀ x, sacrament x → materiallyConferred x)
    : ¬ sacrament order := fun h => name (transparency order (definitionOfSigns order h))

/-- ST Suppl. 34.3. Order in the Church triumphant (objection 2). -/
theorem angelic_order_excludes_human_sacramentality_only_if_the_same_classification_holds_across_the_two_states
    (E : Type)
    (angels humans : E)
    (hasOrder sacramentalOrder : E → Prop)
    (angelicRank : hasOrder angels ∧ ¬ sacramentalOrder angels)
    (humanRank : hasOrder humans)
    (uniformity : ∀ x y, hasOrder x → hasOrder y → (sacramentalOrder x ↔ sacramentalOrder y))
    : ¬ sacramentalOrder humans := fun h => angelicRank.2 ((uniformity angels humans angelicRank.1 humanRank).mpr h)

/-- ST Suppl. 34.3. A secular dignity with consecration (objection 3). -/
theorem royal_consecration_tests_an_argument_for_sacramentality_based_on_anointing_alone
    (E : Type)
    (kingship : E)
    (conferredWithAnointing sacrament : E → Prop)
    (royalAnointing : conferredWithAnointing kingship)
    (noRoyalSacrament : ¬ sacrament kingship)
    : ¬ (∀ x, conferredWithAnointing x → sacrament x) := fun h => noRoyalSacrament (h kingship royalAnointing)

/-- ST Suppl. 34.3. The Church’s enumeration (contrary argument 1). -/
theorem the_received_enumeration_places_orders_among_the_sacraments
    (E : Type)
    (orders : E)
    (listedAmongSeven sacrament : E → Prop)
    (reception : listedAmongSeven orders)
    (inventory : ∀ x, listedAmongSeven x → sacrament x)
    : sacrament orders := inventory orders reception

/-- ST Suppl. 34.3. The cause of another ministry (contrary argument 2). -/
theorem the_ability_to_distribute_other_sacraments_is_a_reason_for_preeminence_under_the_causal_maxim_used_here
    (E : Type)
    (orders other : E)
    (enablesDistributionOf hasReasonSince : E → E → Prop)
    (ordination : enablesDistributionOf orders other)
    (priorityRule : ∀ x y, enablesDistributionOf x y → hasReasonSince x y)
    : hasReasonSince orders other := priorityRule orders other ordination

/-- ST Suppl. 34.3. The force of the name (reply 1). -/
theorem what_the_name_expresses_can_be_narrower_than_what_is_required_for_conferral
    (E : Type)
    (order : E)
    (namesMaterial usesMaterial : E → Prop)
    (name : ¬ namesMaterial order)
    (practice : usesMaterial order)
    : ¬ (∀ x, usesMaterial x → namesMaterial x) := fun h => name (h order practice)

/-- ST Suppl. 34.3. Different modes of receiving divine things (reply 2). -/
theorem human_and_angelic_order_differ_as_to_visible_signs_according_to_the_mode_of_communication
    (E : Type)
    (humans angels : E)
    (receivesBySign sacredOrder : E → Prop)
    (both : sacredOrder humans ∧ sacredOrder angels)
    (mode : receivesBySign humans ∧ ¬ receivesBySign angels)
    : ¬ (∀ x y, sacredOrder x → sacredOrder y → (receivesBySign x ↔ receivesBySign y)) := fun h => mode.2 ((h humans angels both.1 both.2).mp mode.1)

/-- ST Suppl. 34.3. The end of the blessing (reply 3). -/
theorem a_blessing_without_commission_to_dispense_sacraments_does_not_meet_the_ordination_specific_criterion
    (E : Type)
    (royalBlessing : E)
    (blessing commissionsDispensation sacramentalOrdination : E → Prop)
    (royalCase : blessing royalBlessing ∧ ¬ commissionsDispensation royalBlessing)
    (office : ∀ x, sacramentalOrdination x → commissionsDispensation x)
    : ∃ x, blessing x ∧ ¬ sacramentalOrdination x := ⟨royalBlessing, royalCase.1, fun h => royalCase.2 (office royalBlessing h)⟩

end Aquinas.Supplement
