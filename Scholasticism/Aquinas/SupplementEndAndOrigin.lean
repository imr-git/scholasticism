import Scholasticism.Aquinas.SupplementWholeAndEnd

namespace Aquinas.Supplement

/-- ST Suppl. 75.3. Universality and the maxim attributed to Damascene (objection 1). -/
theorem a_trait_found_in_every_individual_need_not_arise_from_a_created_natural_principle
    (E : Type)
    (witness : E)
    (sharesTrait fromNature : E → Prop)
    (uniform : ∀ x, sharesTrait x)
    (extrinsicCase : ¬ fromNature witness)
    : (∀ x, sharesTrait x) ∧ ¬ (∀ x, sharesTrait x → fromNature x) := ⟨uniform,fun h => extrinsicCase (h witness (uniform witness))⟩

/-- ST Suppl. 75.3. Gregory on light, plants and seeds (objection 2). -/
theorem resemblance_to_an_observed_change_can_support_an_analogy_without_transferring_its_efficient_cause
    (E : Type)
    (seed rising : E)
    (naturalSource : E → Prop)
    (resembles : E → E → Prop)
    (seedCase : naturalSource seed ∧ resembles seed rising)
    (restriction : ¬ naturalSource rising)
    : ¬ (∀ x y, naturalSource x → resembles x y → naturalSource y) := fun h => restriction (h seed rising seedCase.1 seedCase.2)

/-- ST Suppl. 75.3. Duration and violence (objection 3). -/
theorem enduring_only_what_is_nonviolent_excludes_a_violent_state_but_leaves_open_a_supernatural_cause_of_that_state
    (E : Type)
    (rising : E)
    (enduring violent : E → Prop)
    (lasts : enduring rising)
    (incompatibility : ∀ x, violent x → ¬ enduring x)
    : ¬ violent rising := fun h => incompatibility rising h lasts

/-- ST Suppl. 75.3. The expectation of creation in Romans 8 (objection 4). -/
theorem expectation_of_an_end_does_not_make_nature_capable_of_efficiently_producing_every_end_it_expects
    (E : Type)
    (glory : E)
    (expected attainableByNature : E → Prop)
    (romans : expected glory)
    (higherAgency : ¬ attainableByNature glory)
    : ¬ (∀ x, expected x → attainableByNature x) := fun h => higherAgency (h glory romans)

/-- ST Suppl. 75.3. From an end-state to its cause (objection 5). -/
theorem affirming_a_natural_rest_at_the_end_does_not_validate_the_converse_of_the_rule_about_natural_motion
    (E : Type)
    (rising : E)
    (naturalMotion naturalRest : E → Prop)
    (distinction : naturalRest rising ∧ ¬ naturalMotion rising)
    : ¬ (∀ x, naturalRest x → naturalMotion x) := fun h => distinction.2 (h rising distinction.1)

/-- ST Suppl. 75.3. Death as privation (contrary argument 1). -/
theorem the_maxim_against_natural_recovery_from_a_privation_applies_only_when_death_is_such_a_privation
    (E : Type)
    (resurrection : E)
    (fromPrivation natural : E → Prop)
    (death : fromPrivation resurrection)
    (maxim : ∀ x, fromPrivation x → ¬ natural x)
    : ¬ natural resurrection := maxim resurrection death

/-- ST Suppl. 75.3. One natural mode of origin for a species (contrary argument 2). -/
theorem excluding_the_ordinary_mode_of_generation_excludes_a_natural_origin_under_the_asserted_single_origin_rule
    (E : Type)
    (rising : E)
    (seminal natural : E → Prop)
    (observation : ¬ seminal rising)
    (maxim : ∀ x, natural x → seminal x)
    : ¬ natural rising := fun h => observation (maxim rising h)

inductive NaturalSourceEnd where
  | bothNatural | endOnly | neither
  deriving DecidableEq

def naturalSourceEnd (sourceNatural endNatural : Bool) : Option NaturalSourceEnd :=
  match sourceNatural, endNatural with
  | true, true => some .bothNatural
  | false, true => some .endOnly
  | false, false => some .neither
  | true, false => none

/-- ST Suppl. 75.3. The three admitted profiles and the fourth profile excluded by the stated limit on natural causes. -/
theorem the_three_admissible_combinations_of_natural_source_and_natural_end_and_the_excluded_fourth :
    naturalSourceEnd true true = some .bothNatural ∧
    naturalSourceEnd false true = some .endOnly ∧
    naturalSourceEnd false false = some .neither ∧
    naturalSourceEnd true false = none := by decide

/-- ST Suppl. 75.3. The natural end and the missing natural source (co.). -/
theorem the_lack_of_both_an_active_natural_cause_and_a_naturally_sufficient_disposition_places_resurrection_in_the_natural_end_only_class
    (E : Type)
    (rising : E)
    (naturalEnd naturalSource activeCause sufficientDisposition : E → Prop)
    (endFitting : naturalEnd rising)
    (classification : ∀ x, naturalSource x → activeCause x ∨ sufficientDisposition x)
    (limits : ¬ activeCause rising ∧ ¬ sufficientDisposition rising)
    : naturalEnd rising ∧ ¬ naturalSource rising := ⟨endFitting,fun h => (classification rising h).elim limits.1 limits.2⟩

/-- ST Suppl. 75.3. Two hypothetical uniformities (reply 1). -/
theorem one_common_location_produced_from_outside_can_be_shared_by_every_member_without_characterizing_their_species
    (E : Type)
    (person : E)
    (atSite : E → Prop)
    (speciesProperty : Prop)
    (commonSite : ∀ x, atSite x)
    (extrinsic : ¬ speciesProperty)
    : atSite person ∧ ¬ speciesProperty := ⟨commonSite person,extrinsic⟩

/-- ST Suppl. 75.3. Persuasive reasoning and demonstration (reply 2). -/
theorem an_analogy_can_have_persuasive_force_under_the_source_without_entailing_demonstrative_necessity
    (E : Type)
    (seed : E)
    (persuasive entailsClaim : E → Prop)
    (analogy : persuasive seed)
    (limitation : ¬ entailsClaim seed)
    : ¬ (∀ x, persuasive x → entailsClaim x) := fun h => limitation (h seed analogy)

/-- ST Suppl. 75.3. Restricting the duration argument (reply 3). -/
theorem a_restored_end_that_is_fitting_for_the_nature_escapes_a_rule_restricted_to_contrary_end_states
    (E : Type)
    (risenLife : E)
    (contraryEnd shortLived : E → Prop)
    (fitting : ¬ contraryEnd risenLife)
    (stable : ¬ shortLived risenLife)
    : ¬ (contraryEnd risenLife ∨ shortLived risenLife) := fun h => h.elim fitting stable

/-- ST Suppl. 75.3. An end ordered by a higher art (reply 4). -/
theorem the_work_of_a_lower_craft_can_be_ordered_to_a_result_achievable_only_by_the_higher_craft
    (E : Type)
    (lower higher : E)
    (aimsAt canComplete : E → Prop)
    (arrangement : aimsAt lower ∧ ¬ canComplete lower)
    (higherArt : canComplete higher)
    : lower ≠ higher ∧ ¬ (∀ x, aimsAt x → canComplete x) := ⟨fun h => arrangement.2 (h ▸ higherArt),fun h => arrangement.2 (h lower arrangement.1)⟩

end Aquinas.Supplement
