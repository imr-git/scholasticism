import Scholasticism.Aquinas.Paradise
import Scholasticism.Aquinas.MaterialDescentAndTheActiveLineOfGeneration

namespace Aquinas.TheCounterfactualOfEveAndThePurityOfMary

/-- I-II.81.5, arg. 1. The objection reads Romans 5:12 as a statement about being in an ancestor and extends that relation in the same sense to both parents. -/
theorem presence_in_both_parents_requires_a_rule_identifying_the_relevant_kind_of_presence_to_yield_the_same_transmission
    {P : Type}
    (father mother : P)
    (preexistsIn transmits : P → Prop)
    (descent : preexistsIn father ∧ preexistsIn mother)
    (rule : ∀ p, preexistsIn p → transmits p) :
    transmits father ∧ transmits mother := ⟨rule _ descent.1,rule _ descent.2⟩

/-- I-II.81.5, ad 1. The answer distinguishes the active and the material senses under an Aristotelian account of generation. It takes active origin to be a necessary qualification for this inference. -/
theorem the_two_parents_can_share_the_predicate_of_ancestral_presence_without_both_satisfying_the_active_role_required_in_the_historical_argument
    {P : Type}
    (father mother : P)
    (preexists active material transmits : P → Prop)
    (presence : preexists father ∧ preexists mother)
    (roles : active father ∧ material mother ∧ ¬ active mother)
    (condition : ∀ p, transmits p → active p) :
    (active father ∧ material mother ∧ ¬ transmits mother) ∧ ¬ (∀ p, preexists p → transmits p) := by
  have n := fun t => roles.2.2 (condition _ t)
  exact ⟨⟨roles.1,roles.2.1,n⟩,fun all => n (all _ presence.2)⟩

/-- I-II.81.5, arg. 2. The objection takes material susceptibility to imply necessary mortality, reads the latter as a penalty, and infers the fault to which it belongs. -/
theorem the_objection_from_maternal_matter_to_inherited_fault_depends_on_the_inference_from_natural_susceptibility_to_actual_penal_mortality
    {P : Type}
    (child : P)
    (susceptible mustDie penalty inherited : P → Prop)
    (matter : susceptible child)
    (necessity : ∀ p, susceptible p → mustDie p)
    (penal : ∀ p, mustDie p → penalty p)
    (liability : ∀ p, penalty p → inherited p) :
    mustDie child ∧ inherited child := ⟨necessity _ matter,liability _ (penal _ (necessity _ matter))⟩

/-- I-II.81.5, ad 2. The reported alternative grants innocence with mortality as a natural defect. Aquinas instead reapplies the Prima’s distinction of bodily susceptibility and the protection of original justice to the child supposed to retain that justice. -/
theorem the_preservation_attached_to_original_justice_blocks_necessary_mortality_even_where_the_childs_body_is_materially_dissoluble
    {P : Type}
    (child : P)
    (obedient endowed preserved dissoluble mustDie exposedToHarm : P → Prop)
    (order : obedient child)
    (justice : endowed child)
    (matter : dissoluble child)
    (protection : ∀ p, obedient p → endowed p → preserved p)
    (life : ∀ p, preserved p → ¬ mustDie p ∧ ¬ exposedToHarm p) :
    (dissoluble child ∧ ¬ mustDie child ∧ ¬ exposedToHarm child) ∧ ¬ (∀ p, dissoluble p → mustDie p) := by
  have r := Aquinas.Prima.conditional_preservation_differs_from_intrinsic_indissolubility P child obedient endowed preserved dissoluble order justice matter protection
  have h := life _ r.1
  exact ⟨⟨r.2,h⟩,fun all => h.1 (all _ r.2)⟩

/-- I-II.81.5, arg. 3. The Damascene reports that the Spirit came upon the Virgin and purified her. The objector adds a counterfactual about what would have been needed in the absence of maternal transmission. -/
theorem the_purification_in_john_damascene_yields_a_maternal_route_only_if_the_need_for_purification_has_no_independent_ground
    {P : Type}
    (mary : P)
    (purificationNeeded maternalRoute : P → Prop)
    (reported : purificationNeeded mary)
    (exclusive : ∀ p, ¬ maternalRoute p → ¬ purificationNeeded p) :
    maternalRoute mary := by
  apply Classical.byContradiction
  exact fun n => exclusive _ n reported

/-- I-II.81.5, ad 3. Psalm 92:5 supplies the fittingness of holiness in the dwelling of God. Aquinas applies this to divine maternity. This is sufficient to refute the exclusive-purpose premise. -/
theorem the_holiness_befitting_gods_house_supplies_a_ground_for_purification_even_when_no_maternal_transmission_requires_it
    {P : Type}
    (mary : P)
    (receivesGod purityFitting purified maternalRoute : P → Prop)
    (motherhood : receivesGod mary)
    (psalm : ∀ p, receivesGod p → purityFitting p)
    (preparation : ∀ p, purityFitting p → purified p)
    (generation : ¬ maternalRoute mary) :
    (purityFitting mary ∧ purified mary ∧ ¬ maternalRoute mary) ∧ ¬ (∀ p, purified p → maternalRoute p) := by
  have f := psalm _ motherhood
  have h := preparation _ f
  exact ⟨⟨f,h,generation⟩,fun all => generation (all _ h)⟩

/-- I-II.81.5, s. c.. Romans 5:12 speaks of one human being and 5:14 names Adam. Aquinas further assumes that, if both transmitted the condition in the sense at issue, Paul would have included both, or singled out the woman as the first to transgress. -/
theorem pauls_one_ancestor_identified_as_adam_excludes_a_second_transmitting_ancestor_under_the_reading_assumed_by_the_counterauthority
    {P : Type}
    (adam eve : P)
    (transmits counted : P → Prop)
    (persons : eve ≠ adam)
    (apostle : ∀ p, counted p → p = adam)
    (wording : ∀ p, transmits p → counted p)
    (named : counted adam) :
    (counted adam ∧ ¬ transmits eve) ∧ ¬ (∀ p, p = eve ∨ p = adam → transmits p) := by
  have n := fun t => persons (apostle _ (wording _ t))
  exact ⟨⟨named,n⟩,fun all => n (all _ (Or.inl rfl))⟩

/-- I-II.81.5, co.. Aquinas applies the preceding distinction of material and active descent to two counterfactual children under the philosophers’ account of their parents’ causal roles. The argument is conditional on that account. -/
theorem the_two_parental_counterfactuals_give_opposite_results_only_under_the_active_source_account_of_ancestry
    {P : Type}
    (eveOnly adamOnly : P)
    (paternalFault maternalFault activeLine contracts : P → Prop)
    (eveCase : ¬ paternalFault eveOnly ∧ maternalFault eveOnly)
    (adamCase : paternalFault adamOnly ∧ ¬ maternalFault adamOnly)
    (historical : ∀ p, activeLine p ↔ paternalFault p)
    (transmission : ∀ p, contracts p ↔ activeLine p) :
    (¬ contracts eveOnly ∧ contracts adamOnly) ∧ ¬ (∀ p, maternalFault p ↔ contracts p) := by
  have n := Aquinas.MoralOriginalTransmission.the_parental_counterfactual_depends_on_the_historical_generation_model paternalFault activeLine contracts eveOnly eveCase.1 (fun p => (historical p).mp) (fun p => (transmission p).mp)
  have h := (transmission _).mpr ((historical _).mpr adamCase.1)
  exact ⟨⟨n,h⟩,fun all => n ((all _).mp eveCase.2)⟩

end Aquinas.TheCounterfactualOfEveAndThePurityOfMary
