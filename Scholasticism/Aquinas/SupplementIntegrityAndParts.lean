import Scholasticism.Aquinas.SupplementPartsAndPosition

namespace Aquinas.Supplement

/-- ST Suppl. 80.1. A proposed sole end for each organ (objection 1). -/
theorem cessation_of_an_organs_activity_would_make_it_superfluous_if_activity_were_its_only_end
    (E : Type)
    (organ : E)
    (acts necessary : E → Prop)
    (suspension : ¬ acts organ)
    (exclusive : ∀ x, necessary x → acts x)
    : ¬ necessary organ := fun h => suspension (exclusive organ h)

/-- ST Suppl. 80.1. The two alleged conditions of a cavity (objection 2). -/
theorem the_objections_exhaustive_dilemma_would_exclude_a_bodily_cavity_if_both_vacuum_and_the_only_proposed_contents_were_excluded
    (cavity empty waste : Prop)
    (dilemma : cavity → empty ∨ waste)
    (noVacuum : ¬ empty)
    (noWaste : ¬ waste)
    : ¬ cavity := fun h => (dilemma h).elim noVacuum noWaste

/-- ST Suppl. 80.1. The amputated limb and the later penitent (objection 3). -/
theorem an_absent_member_could_be_excluded_from_reward_only_if_personal_reward_depended_on_each_members_own_meritorious_work
    (E : Type)
    (limb : E)
    (personallyEarned restored : E → Prop)
    (didNotAct : ¬ personallyEarned limb)
    (erroneousRule : ∀ x, restored x → personallyEarned x)
    : ¬ restored limb := fun h => didNotAct (erroneousRule limb h)

/-- ST Suppl. 80.1. An argument from hair and nails (contrary argument 1). -/
theorem a_ranking_by_bodily_integrity_extends_restoration_from_a_lesser_to_a_more_constitutive_member_under_the_stated_monotonicity_rule
    (hair organ : Nat)
    (restored : Nat → Prop)
    (base : restored hair)
    (strength : hair ≤ organ)
    (monotone : ∀ x y, restored x → x ≤ y → restored y)
    : restored organ := monotone hair organ base strength

/-- ST Suppl. 80.1. The perfection of divine works (contrary argument 2). -/
theorem perfect_restoration_requires_the_presence_of_each_member_counted_as_necessary_to_integrity
    (E : Type)
    (organ : E)
    (necessary present : E → Prop)
    (perfect : ∀ x, necessary x → present x)
    (member : necessary organ)
    : present organ := perfect organ member

/-- ST Suppl. 80.1. From the soul’s formative account to bodily integrity (co.). -/
theorem full_correspondence_between_the_form_and_the_body_requires_each_member_included_in_the_forms_plan
    (E : Type)
    (member contained manifested : E → Prop)
    (sourceOfParts : ∀ x, member x → contained x)
    (completeWork : ∀ x, contained x → manifested x)
    : ∀ x, member x → manifested x := fun x h => completeWork x (sourceOfParts x h)

/-- ST Suppl. 80.1. An organ as part of a whole and as an instrument (reply 1). -/
theorem manifesting_a_capacity_can_give_an_organ_a_role_when_its_familiar_activity_is_absent
    (E : Type)
    (member : E)
    (manifests operates : E → Prop)
    (display : manifests member ∧ ¬ operates member)
    : ¬ (∀ x, manifests x → operates x) := fun h => display.2 (h member display.1)

/-- ST Suppl. 80.1. The missing third possibility (reply 2). -/
theorem a_body_cavity_filled_with_a_different_fluid_is_neither_empty_nor_full_of_waste
    (E : Type)
    (lumen : E)
    (containsFluid empty containsWaste : E → Prop)
    (caseAllowed : containsFluid lumen ∧ ¬ containsWaste lumen)
    (occupied : ∀ x, containsFluid x → ¬ empty x)
    : ¬ (empty lumen ∨ containsWaste lumen) := fun h => h.elim (occupied lumen caseAllowed.1) caseAllowed.2

/-- ST Suppl. 80.1. The whole person earns the reward (reply 3). -/
theorem the_agent_of_the_whole_work_can_receive_an_integral_reward_even_when_a_member_did_not_take_part_in_that_work
    (E : Type)
    (person limb : E)
    (earns restored : E → Prop)
    (belongs : E → E → Prop)
    (act : earns person ∧ ¬ earns limb)
    (membership : belongs limb person)
    (integrity : ∀ l p, belongs l p → earns p → restored l)
    : restored limb ∧ ¬ earns limb := ⟨integrity limb person membership act.1,act.2⟩

/-- ST Suppl. 80.2. Common origin of residues (objection 1). -/
theorem two_residues_from_food_can_differ_in_whether_the_individual_retains_them_for_a_bodily_end
    (E : Type)
    (waste hair : E)
    (residue kept : E → Prop)
    (origin : residue waste ∧ residue hair)
    (contrast : ¬ kept waste ∧ kept hair)
    : ¬ (∀ x y, (residue x ∧ residue y) → (kept x ↔ kept y)) := fun h => contrast.1 ((h waste hair origin).mpr contrast.2)

/-- ST Suppl. 80.2. A substance needed for a different end (objection 2). -/
theorem a_ranking_by_value_for_the_species_cannot_by_itself_determine_a_ranking_by_integrity_of_this_individual
    (E : Type)
    (seed hair : E)
    (speciesRole individualRole : E → Prop)
    (functions : speciesRole seed ∧ ¬ individualRole seed)
    (protection : individualRole hair)
    : (∃ x, individualRole x) ∧ ¬ (∀ x, speciesRole x → individualRole x) := ⟨⟨hair,protection⟩,fun h => functions.2 (h seed functions.1)⟩

/-- ST Suppl. 80.2. Sensory activity as a purported membership test (objection 3). -/
theorem lack_of_sensation_would_exclude_a_part_only_if_every_part_formed_by_the_soul_had_to_sense
    (E : Type)
    (nail : E)
    (senses participates restored : E → Prop)
    (insensible : ¬ senses nail)
    (major : ∀ x, participates x → senses x)
    (criterion : ∀ x, restored x → participates x)
    : ¬ restored nail := fun h => insensible (major nail (criterion nail h))

/-- ST Suppl. 80.2. Luke 21:18 (contrary argument 1). -/
theorem the_promise_about_a_hair_extends_to_the_hair_in_its_stated_scope_under_its_literal_reading
    (E : Type)
    (hair : E)
    (counted lost : E → Prop)
    (luke : ∀ x, counted x → ¬ lost x)
    (scope : counted hair)
    : ¬ lost hair := luke hair scope

/-- ST Suppl. 80.2. Ornament as a ground in the contrary (contrary argument 2). -/
theorem a_requirement_to_restore_appropriate_ornament_covers_hair_and_nails_if_they_are_among_the_appropriate_ornaments
    (E : Type)
    (hair nail : E)
    (ornament restored : E → Prop)
    (fitting : ornament hair ∧ ornament nail)
    (rule : ∀ x, ornament x → restored x)
    : restored hair ∧ restored nail := ⟨rule hair fitting.1,rule nail fitting.2⟩

/-- ST Suppl. 80.2. Primary and protective bodily parts (co.). -/
theorem secondary_protection_places_a_part_inside_the_integrity_condition_even_when_it_is_not_a_primary_working_organ
    (E : Type)
    (nail working : E)
    (protects : E → E → Prop)
    (primary required restored : E → Prop)
    (secondaryPart : protects nail working ∧ primary working)
    (protectiveOrder : ∀ x y, protects x y → primary y → required x)
    (fullIntegrity : ∀ x, required x → restored x)
    : required nail ∧ restored nail := by
  have h := protectiveOrder nail working secondaryPart.1 secondaryPart.2
  exact ⟨h,fullIntegrity nail h⟩

/-- ST Suppl. 80.2. Retention and expulsion (reply 1). -/
theorem a_substance_retained_to_protect_the_body_differs_by_function_from_a_substance_expelled_as_useless
    (E : Type)
    (retained discarded : E)
    (useful : E → Prop)
    (ends : useful retained ∧ ¬ useful discarded)
    : retained ≠ discarded := fun h => ends.2 (h ▸ ends.1)

/-- ST Suppl. 80.2. The beneficiary of the relevant function (reply 2). -/
theorem species_preservation_in_another_individual_and_current_integrity_are_distinct_criteria
    (E : Type)
    (seed : E)
    (species individual : E → Prop)
    (distinction : species seed ∧ ¬ individual seed)
    : ¬ (∀ x, species x → individual x) := fun h => distinction.2 (h seed distinction.1)

/-- ST Suppl. 80.2. Different operations of one soul (reply 3). -/
theorem participation_in_growth_can_witness_formation_by_the_one_soul_without_sensory_operation_in_that_part
    (E : Type)
    (hair : E)
    (grows senses formedBySoul : E → Prop)
    (activities : grows hair ∧ ¬ senses hair)
    (unity : ∀ x, grows x → formedBySoul x)
    : formedBySoul hair ∧ ¬ senses hair := ⟨unity hair activities.1,activities.2⟩

/-- ST Suppl. 80.3. Flesh and blood in 1 Corinthians 15:50 (objection 1). -/
theorem treating_flesh_and_blood_as_physical_substances_in_pauls_exclusion_yields_the_objections_conclusion_about_blood
    (E : Type)
    (blood : E)
    (fleshOrBlood entersKingdom : E → Prop)
    (literal : fleshOrBlood blood)
    (paul : ∀ x, fleshOrBlood x → ¬ entersKingdom x)
    : ¬ entersKingdom blood := paul blood literal

/-- ST Suppl. 80.3. Loss and replenishment (objection 2). -/
theorem absence_of_further_loss_excludes_a_replenishing_function_but_not_every_integrity_function_of_a_humor
    (E : Type)
    (humor : E)
    (replacesLoss contributes : E → Prop)
    (condition : ¬ replacesLoss humor ∧ contributes humor)
    : ¬ (∀ x, contributes x → replacesLoss x) := fun h => condition.1 (h humor condition.2)

/-- ST Suppl. 80.3. Potential tissue and current formation (objection 3). -/
theorem being_in_potency_to_become_tissue_would_exclude_present_formation_only_if_the_two_predicates_were_incompatible
    (E : Type)
    (humor : E)
    (canBecomeTissue formed eligible : E → Prop)
    (potential : canBecomeTissue humor)
    (opposition : ∀ x, canBecomeTissue x → ¬ formed x)
    (criterion : ∀ x, eligible x → formed x)
    : ¬ eligible humor := fun h => opposition humor potential (criterion humor h)

/-- ST Suppl. 80.3. A historically attributed account of bodily composition (contrary argument 1). -/
theorem the_constitutive_chain_from_humors_through_homogeneous_parts_to_organs_supports_completeness_under_its_own_premises
    (E : Type)
    (fluid tissue organ : E)
    (constitutes : E → E → Prop)
    (included : E → Prop)
    (levels : constitutes fluid tissue ∧ constitutes tissue organ)
    (member : included organ)
    (closure : ∀ x y, constitutes x y → included y → included x)
    : included fluid := closure fluid tissue levels.1 (closure tissue organ levels.2 member)

/-- ST Suppl. 80.3. The Eucharist as the premise of the contrary (contrary argument 2). -/
theorem the_sacramental_premise_supplies_christs_risen_blood_and_the_exemplar_premise_extends_the_conclusion
    (E : Type)
    (christ rest : E)
    (hasBlood celebrated : E → Prop)
    (sacrament : celebrated christ)
    (presence : ∀ x, celebrated x → hasBlood x)
    (exemplar : hasBlood christ → hasBlood rest)
    : hasBlood christ ∧ hasBlood rest := ⟨presence christ sacrament,exemplar (presence christ sacrament)⟩

inductive BodilyMoistureRole where
  | expelled | forAnother | determinateHumor | inTransit | incorporated
  deriving DecidableEq

def retainedMoisture : BodilyMoistureRole → Bool
  | .determinateHumor | .incorporated => true
  | .expelled | .forAnother | .inTransit => false

/-- ST Suppl. 80.3. The retained branches of the historical five-way refinement. -/
theorem the_medieval_classification_retains_determinate_constituents_and_incorporated_moisture_while_excluding_waste_export_and_transit
    (r : BodilyMoistureRole) :
    retainedMoisture r = true ↔ r = .determinateHumor ∨ r = .incorporated := by
  cases r <;> simp [retainedMoisture]

/-- ST Suppl. 80.3. Acts of the flesh or its present corruption (reply 1). -/
theorem reading_pauls_exclusion_as_concerning_corruption_can_preserve_the_substance_while_excluding_the_defect
    (E : Type)
    (blood : E)
    (substance corrupt : E → Prop)
    (reading : substance blood ∧ ¬ corrupt blood)
    : ∃ x, substance x ∧ ¬ corrupt x := ⟨blood,reading⟩

/-- ST Suppl. 80.3. The analogy with an unused bodily member (reply 2). -/
theorem a_part_can_testify_to_a_power_and_contribute_to_integrity_without_restoring_an_actual_loss
    (E : Type)
    (fluid : E)
    (integrity displays repairs : E → Prop)
    (situation : (integrity fluid ∧ displays fluid) ∧ ¬ repairs fluid)
    : ¬ (∀ x, integrity x ∧ displays x → repairs x) := fun h => situation.2 (h fluid situation.1)

/-- ST Suppl. 80.3. Matter for a future change and matter now changing (reply 3). -/
theorem potentiality_for_another_form_is_compatible_with_a_determinate_current_form_without_actual_transition
    (E : Type)
    (part : E)
    (determinate inTransition potential : E → Prop)
    (condition : determinate part ∧ potential part ∧ ¬ inTransition part)
    : (∃ x, potential x ∧ determinate x) ∧ ¬ (∀ x, potential x → inTransition x) := ⟨⟨part,condition.2.1,condition.1⟩,fun h => condition.2.2 (h part condition.2.1)⟩

end Aquinas.Supplement
