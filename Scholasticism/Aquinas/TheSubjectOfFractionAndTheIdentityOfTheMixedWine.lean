import Scholasticism.Aquinas.TheMatterOfGenerationAndTheTwoSensesOfBread

namespace Aquinas.TheSubjectOfFractionAndTheIdentityOfTheMixedWine

/-- III.77.7, arg. 1. The objector invokes the disposition of pores in Meteorology IV and denies that it can be predicated of the sacramental species. The reply contests that denial along with its consequences. -/
theorem excluding_the_physical_disposition_associated_with_a_break_would_exclude_breakability_on_the_objections_rule
    {E : Type}
    (species : E)
    (porous breakable : E → Prop)
    (excluded : ¬ porous species)
    (requirement : ∀ x, breakable x → porous x) :
    ¬ breakable species := fun h => excluded (requirement _ h)

/-- III.77.7, ad 1. Aquinas invokes the account of remaining qualities already given in article 2. Applying that account to the disposition of pores brings breakability within the same causal explanation. -/
theorem the_assumed_persistence_of_density_and_rarity_can_preserve_the_porous_disposition_on_which_the_objection_relies
    {E : Type}
    (species : E)
    (densityProfile porous breakable : E → Prop)
    (remaining : densityProfile species)
    (arrangement : ∀ x, densityProfile x → porous x)
    (susceptibility : ∀ x, porous x → breakable x) :
    porous species ∧ breakable species := ⟨arrangement _ remaining,susceptibility _ (arrangement _ remaining)⟩

/-- III.77.7, arg. 2. The objection invokes Aristotle’s account of a sounding hard body and denies that the species can qualify. On those premises exclusion of sound rules out the proposed fracture. -/
theorem the_objection_from_sound_requires_sound_to_follow_the_breaking_and_the_species_to_be_incapable_of_sound
    {E : Type}
    (species : E)
    (breakable capableOfSound : E → Prop)
    (sequence : ∀ x, breakable x → capableOfSound x)
    (exclusion : ¬ capableOfSound species) :
    ¬ breakable species := fun h => exclusion (sequence _ h)

/-- III.77.7, ad 2. The reply gives the sequence from density to hardness to capacity for sound. It concerns causal capacities in the physics Aquinas assumes. -/
theorem preserved_density_can_furnish_the_hardness_that_underwrites_the_expected_sound
    {E : Type}
    (species : E)
    (dense hard resonant : E → Prop)
    (density : dense species)
    (hardness : ∀ x, dense x → hard x)
    (sound : ∀ x, hard x → resonant x) :
    ∃ x, dense x ∧ hard x ∧ resonant x := ⟨species,density,hardness _ density,sound _ (hardness _ density)⟩

/-- III.77.7, arg. 3. John 6 and the confession attest a real gift. The objection extends the description of chewing to essential division of the thing received, without distinguishing the sacramental mode in which it is eaten. -/
theorem the_appeal_to_john_and_berengar_would_assign_fracture_to_the_body_if_the_predicates_of_eating_and_breaking_had_one_subject_in_one_mode
    {E : Type}
    (body : E)
    (eaten chewed broken : E → Prop)
    (john : eaten body)
    (singleMode : ∀ x, eaten x → chewed x)
    (mechanical : ∀ x, chewed x → broken x) :
    broken body := mechanical _ (singleMode _ john)

/-- III.77.7, ad 3. Aquinas cites Augustine on the flesh in John 6. The real handling confessed by Berengar and the attribution of breaking to the species can be made together under the distinction proved at Lombard IV.12. -/
theorem the_real_reception_confessed_by_berengar_allows_the_fracture_to_be_referred_to_the_species
    {E : Type}
    (body species : E)
    (handled fractured : E → Prop)
    (handling : handled body)
    (intact : ¬ fractured body)
    (division : fractured species) :
    (∃ x, handled x ∧ ¬ fractured x) ∧ (∃ x, fractured x) ∧ body ≠ species := Lombard.berengars_description_of_handling_and_of_breaking_does_not_require_identical_subjects_of_all_the_predicates body species handled fractured handling intact division

/-- III.77.7, s. c.. The counterargument exhausts the proposed quantitative bearers. The former bread has ceased and the risen body is incorruptible. Thus the observed break has a determinate subject. -/
theorem the_observed_quantitative_division_must_fall_on_the_species_after_bread_and_the_glorified_body_are_excluded
    {E : Type}
    (bread body species : E)
    (divided : E → Prop)
    (observed : ∃ x, divided x)
    (bearers : ∀ x, divided x → x = bread ∨ x = body ∨ x = species)
    (noBread : ¬ divided bread)
    (intact : ¬ divided body) :
    divided species := by
  rcases observed with ⟨x,h⟩
  rcases bearers _ h with rfl | rfl | rfl
  · exact (noBread h).elim
  · exact (intact h).elim
  · exact h

/-- III.77.7, co.. Aquinas agrees with Lombard IV.12 that the species really break and the incorruptible body remains undivided. He assigns the real fracture a further sacramental significance referring to the historical Passion. -/
theorem a_true_break_of_the_species_can_signify_an_earlier_passion_while_the_risen_body_receives_no_new_break
    {E H : Type}
    (species body : E)
    (passion : H)
    (broken incorruptible : E → Prop)
    (signifies : E → H → Prop)
    (division : broken species)
    (risen : incorruptible body)
    (integrity : ∀ x, incorruptible x → ¬ broken x)
    (figure : ∀ x, x = species → broken x → signifies x passion) :
    (broken species ∧ ¬ broken body ∧ species ≠ body) ∧ signifies species passion := by
  have distinction := Lombard.a_true_breaking_of_the_species_leaves_the_incorruptible_body_undivided species body broken incorruptible division risen integrity
  exact ⟨distinction,figure _ rfl distinction.1⟩

/-- III.77.8, arg. 1. The objection speaks of the other liquid receiving the quality of the species. The reply distinguishes acquisition of a like quality by causal action from numerical migration of one accident. -/
theorem a_demand_for_transfer_of_the_numerically_same_quality_would_exclude_mixing_if_transfer_between_subjects_is_impossible
    {E : Type}
    (added : E)
    (receivesSame mixes : E → Prop)
    (requirement : ∀ x, mixes x → receivesSame x)
    (noTransfer : ¬ receivesSame added) :
    ¬ mixes added := fun h => noTransfer (requirement _ h)

/-- III.77.8, ad 1. Aquinas interprets the decretal’s change of subject as the agency of the remaining qualities upon the added liquid. Two quality instances can share a flavor and belong to distinct subjects. -/
theorem a_new_subject_can_acquire_the_same_flavor_without_the_numerically_same_accident_migrating_between_subjects
    {Q S F : Type}
    (prior received : Q)
    (bearer : Q → S)
    (flavor : Q → F)
    (differentSubjects : bearer prior ≠ bearer received)
    (likeness : flavor prior = flavor received) :
    prior ≠ received ∧ flavor prior = flavor received := ⟨fun h => differentSubjects (congrArg bearer h),likeness⟩

/-- III.77.8, arg. 2. The objection posits these two options and denies the possibility of each. The response introduces another respect of unity, continuous dimension. -/
theorem if_mixture_required_unification_with_either_bare_accidents_or_the_incorruptible_blood_then_excluding_both_would_exclude_mixture
    (mixture withBareQualities withBlood : Prop)
    (exhaustion : mixture → withBareQualities ∨ withBlood)
    (disparate : ¬ withBareQualities)
    (incorruptibility : ¬ withBlood) :
    ¬ mixture := fun h => (exhaustion h).elim disparate incorruptibility

/-- III.77.8, ad 2. Aquinas compares the quantity of a composite of two metals. When the adding reaches only part, the entire extent is continuous although one segment is in a subject while another is sustained without one. -/
theorem one_continuous_dimension_can_have_two_portions_with_different_modes_of_subsistence
    {P L : Type}
    (mixed intact : P)
    (extent : P → L)
    (inSubject : P → Prop)
    (continuity : extent mixed = extent intact)
    (conditions : inSubject mixed ∧ ¬ inSubject intact) :
    extent mixed = extent intact ∧ mixed ≠ intact ∧ ¬ (∀ x y, extent x = extent y → (inSubject x ↔ inSubject y)) := by
  refine ⟨continuity,fun h => conditions.2 (h ▸ conditions.1),?_⟩
  exact fun h => conditions.2 ((h _ _ continuity).1 conditions.1)

/-- III.77.8, arg. 3. The objector transfers a rule for simple blessing to the eucharistic conversion. With the further premise that becoming blood requires consecration, contact alone would appear sufficient. -/
theorem the_analogy_to_blessed_water_would_consecrate_added_wine_only_if_contact_transferred_substantial_consecration
    {E : Type}
    (added : E)
    (contacts consecrated becomesBlood : E → Prop)
    (touch : contacts added)
    (transfer : ∀ x, contacts x → consecrated x)
    (consequence : ∀ x, consecrated x → becomesBlood x) :
    becomesBlood added := consequence _ (transfer _ touch)

/-- III.77.8, ad 3. Innocent’s qualified example concerns added wine surrounding the species. Aquinas distinguishes sacramental from bodily dimensions. Blessing water makes no analogous substantial change. -/
theorem contact_of_the_added_wine_with_the_dimensions_of_the_sign_does_not_provide_contact_with_the_bodys_proper_dimensions_or_a_new_consecration
    {E : Type}
    (added : E)
    (touchesSign touchesBody newlyConsecrated : E → Prop)
    (contact : touchesSign added)
    (properDimensions : ¬ touchesBody added)
    (conversion : ¬ newlyConsecrated added) :
    (touchesSign added ∧ ¬ touchesBody added) ∧ ¬ (∀ x, touchesSign x → newlyConsecrated x) := ⟨⟨contact,properDimensions⟩,fun h => conversion (h _ contact)⟩

/-- III.77.8, arg. 4. The objection infers destruction of the whole species from any addition by supposing it disperses everywhere. Aquinas contests the unrestricted diffusion premise. -/
theorem universal_diffusion_of_every_addition_would_make_the_loss_of_the_original_numerical_identity_global
    {P : Type}
    (reached unchanged : P → Prop)
    (diffuses : ∀ p, reached p)
    (changed : ∀ p, reached p → ¬ unchanged p) :
    ¬ (∃ p, unchanged p) := by
  rintro ⟨p,h⟩
  exact changed _ (diffuses _) h

/-- III.77.8, ad 4. The size of the additional liquid need not determine a new essence of dimension or entail entire diffusion. The relevant continuity criterion is the numerical identity of these consecrated species in each portion. -/
theorem when_an_addition_reaches_only_one_portion_the_presence_test_has_different_results_in_the_two_portions
    {P : Type}
    (changed untouched : P)
    (numericallySame remainsPresent : P → Prop)
    (localLoss : ¬ numericallySame changed)
    (localContinuity : numericallySame untouched)
    (criterion : ∀ p, remainsPresent p ↔ numericallySame p) :
    ¬ remainsPresent changed ∧ remainsPresent untouched := Aquinas.Tertia.loss_of_wine_species_in_one_portion_need_not_affect_another_portion P changed untouched numericallySame remainsPresent localLoss localContinuity criterion

/-- III.77.8, s. c.. The counterargument appeals to the possibility made evident to sense after as well as before consecration. Its scope concerns possibility, leaving the theological consequences of different mixtures open. -/
theorem an_observation_of_genuine_mixing_both_before_and_after_consecration_refutes_the_exclusion_of_all_later_mixing
    {T E : Type}
    (before after : T)
    (addition : E)
    (mixes : T → E → Prop)
    (ordinary : mixes before addition)
    (observed : mixes after addition) :
    (∃ x, mixes before x ∧ mixes after x) ∧ ¬ (∀ x, ¬ mixes after x) := ⟨⟨addition,ordinary,observed⟩,fun h => h _ observed⟩

/-- III.77.8, co.. The institution concerns this bread and this wine. When two wines intermingle throughout, the kind can persist even though the particular original wine does not. The article’s stronger numerical identity test then yields the distinct judgment. -/
theorem preserving_the_species_of_wine_is_insufficient_when_the_identifying_numerical_species_of_this_consecration_is_lost
    {P : Type}
    (mingled : P)
    (stillWine sameConsecratedWine presence : P → Prop)
    (kind : stillWine mingled)
    (identityLoss : ¬ sameConsecratedWine mingled)
    (reference : ∀ p, presence p → sameConsecratedWine p) :
    (stillWine mingled ∧ ¬ presence mingled) ∧ ¬ (∀ p, stillWine p → presence p) := by
  have ended := fun h => identityLoss (reference _ h)
  exact ⟨⟨kind,ended⟩,fun h => ended (h _ kind)⟩

end Aquinas.TheSubjectOfFractionAndTheIdentityOfTheMixedWine
