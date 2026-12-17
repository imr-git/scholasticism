import Scholasticism.Aquinas.MotivesAndTheThreeOrdersOfHumanAction

namespace Aquinas.ThePrincipleOfRepairAndTheModesOfActing

/-- I-II.72.5, arg. 1. Deuteronomy 25:2 makes the penalty proportional to fault. The objection treats the difference of temporal and eternal as a difference transmitted through every specific classification. -/
theorem the_objection_from_deuteronomy_needs_the_specific_kind_of_the_act_to_preserve_the_difference_in_the_duration_of_the_penalty
    {A K : Type}
    (venial mortal : A)
    (endless : A → Prop)
    (kind : A → K)
    (temporal : ¬ endless venial)
    (eternal : endless mortal)
    (transfer : ∀ x y, kind x = kind y → endless x → endless y) :
    kind mortal ≠ kind venial := fun eq => temporal (transfer mortal venial eq eternal)

/-- I-II.72.5, ad 1. Aquinas places the infinite difference on the side of aversion. The object toward which a movement tends can remain the same, as in the first movement of the kind of adultery. -/
theorem the_same_object_of_conversion_can_be_present_in_a_venial_first_movement_and_in_a_mortal_completed_choice
    {A O K : Type}
    (first consented : A)
    (objectOf : A → O)
    (kindOf : O → K)
    (turnsFromEnd : A → Prop)
    (same : objectOf first = objectOf consented)
    (degrees : ¬ turnsFromEnd first ∧ turnsFromEnd consented) :
    (kindOf (objectOf first) = kindOf (objectOf consented) ∧ first ≠ consented) ∧ ¬ (∀ x y, objectOf x = objectOf y → turnsFromEnd y → turnsFromEnd x) := ⟨⟨congrArg kindOf same,fun eq => degrees.1 (eq ▸ degrees.2)⟩,fun all => degrees.1 (all first consented same degrees.2)⟩

/-- I-II.72.5, arg. 2. Adultery and idle speech provide the objector with two different usual classifications. This comparison does not yet settle which feature constitutes the species. -/
theorem named_kinds_with_unlike_usual_gravity_yield_at_least_two_examples_of_diverse_gravity
    {A : Type}
    (adultery idleSpeech : A)
    (mortalByKind venialByKind : A → Prop)
    (examples : mortalByKind adultery ∧ venialByKind idleSpeech)
    (exclusion : ∀ a, mortalByKind a → ¬ venialByKind a) :
    adultery ≠ idleSpeech := fun eq => exclusion adultery examples.1 (eq ▸ examples.2)

/-- I-II.72.5, ad 2. The reply accepts kinds typically mortal or venial while allowing further cases within one kind of object to differ in gravity. -/
theorem different_gravity_can_follow_different_objects_in_typical_cases_without_gravity_partitioning_every_case_of_a_single_kind
    {A K : Type}
    (usual exceptional : A)
    (kind : A → K)
    (mortal : A → Prop)
    (same : kind usual = kind exceptional)
    (gravity : ¬ mortal usual ∧ mortal exceptional) :
    ¬ (∀ x y, kind x = kind y → mortal x = mortal y) := fun all => gravity.1 ((all usual exceptional same).symm ▸ gravity.2)

/-- I-II.72.5, arg. 3. The objection takes the penalty as end by analogy with the reward sought in virtuous action, then specifies acts by ends. -/
theorem the_analogy_of_reward_and_punishment_gives_specific_difference_only_if_the_penalty_is_itself_the_intended_end
    {A G K : Type}
    (x y : A)
    (penalty endOf : A → G)
    (kind : A → K)
    (analogy : ∀ a, endOf a = penalty a)
    (penalties : penalty x ≠ penalty y)
    (specific : ∀ u v, kind u = kind v → endOf u = endOf v) :
    kind x ≠ kind y := fun eq => penalties ((analogy x).symm.trans ((specific x y eq).trans (analogy y)))

/-- I-II.72.5, ad 3. The agents stand differently to what follows each act. The difference blocks the transfer of the reward premise to the punishment. -/
theorem a_reward_intended_by_the_agent_and_a_penalty_resisted_by_the_agent_do_not_supply_the_same_intentional_relation
    {A : Type}
    (goodAct fault : A)
    (intendsConsequence resistsConsequence : A → Prop)
    (reward : intendsConsequence goodAct)
    (penalty : resistsConsequence fault)
    (opposed : ∀ a, resistsConsequence a → ¬ intendsConsequence a) :
    (intendsConsequence goodAct ∧ ¬ intendsConsequence fault) ∧ goodAct ≠ fault := ⟨⟨reward,opposed fault penalty⟩,fun eq => opposed fault penalty (eq ▸ reward)⟩

/-- I-II.72.5, s. c.. A constitutive difference precedes what it specifies. Punishment follows the fault as an effect. -/
theorem a_penalty_that_is_posterior_to_the_fault_cannot_stand_to_it_as_an_anterior_specific_difference
    {T : Type}
    (penalty fault : T)
    (before specifies : T → T → Prop)
    (effect : before fault penalty)
    (asymmetry : ∀ x y, before x y → ¬ before y x)
    (priority : ∀ x y, specifies x y → before x y) :
    ¬ specifies penalty fault := fun h => asymmetry fault penalty effect (priority penalty fault h)

/-- I-II.72.5, co.. Death and sickness, then denial of a first principle and a mistake made while retaining it, illustrate the difference. The irreparability asserted here is relative to the nature of the disorder itself. -/
theorem retaining_the_last_end_supplies_an_internal_principle_of_repair_that_aversion_from_the_end_removes
    {A : Type}
    (venial mortal : A)
    (retainsEnd repairFromEnd turnsAway : A → Prop)
    (retained : retainsEnd venial)
    (remedy : ∀ a, retainsEnd a → repairFromEnd a)
    (aversion : turnsAway mortal)
    (loss : ∀ a, turnsAway a → ¬ retainsEnd a)
    (requiresPrinciple : ∀ a, repairFromEnd a → retainsEnd a) :
    (repairFromEnd venial ∧ ¬ repairFromEnd mortal) ∧ venial ≠ mortal := by
  have result := Aquinas.MoralSinSpecies.preserving_the_end_leaves_a_principle_of_repair retainsEnd repairFromEnd turnsAway venial mortal retained remedy aversion loss
  exact ⟨⟨result.1,fun h => result.2 (requiresPrinciple mortal h)⟩,fun eq => result.2 (eq ▸ retained)⟩

/-- I-II.72.6, arg. 1. Lombard on Ephesians gives the same interpretation of the two words, while Sentences II.42.5 reports a second reading by knowledge or ignorance. The readings come apart for a knowing omission and an unknowing commission. -/
theorem the_gloss_on_ephesians_distinguishes_an_omitted_command_from_a_prohibited_deed_without_making_omission_equivalent_to_ignorance
    {A : Type}
    (withheld performed : A)
    (omission ignorant delictInGloss : A → Prop)
    (knowingOmission : omission withheld ∧ ¬ ignorant withheld)
    (unknowingAct : ¬ omission performed ∧ ignorant performed)
    (gloss : ∀ a, delictInGloss a ↔ omission a) :
    (delictInGloss withheld ∧ ¬ delictInGloss performed) ∧ ¬ (∀ a, omission a → ignorant a) ∧ ¬ (∀ a, ignorant a → omission a) := by
  have readings := Lombard.the_omission_and_ignorance_readings_of_delict_can_classify_the_same_case_differently withheld performed omission ignorant knowingOmission.1 knowingOmission.2 unknowingAct.1 unknowingAct.2
  exact ⟨⟨(gloss withheld).2 knowingOmission.1,fun h => unknowingAct.1 ((gloss performed).1 h)⟩,readings.2⟩

/-- I-II.72.6, ad 1. Keeping what is due and taking more than is due fall on opposite sides of the distinction of material performance. One aim can inform both. -/
theorem the_two_material_sides_of_the_pauline_gloss_can_share_one_formal_order_to_the_same_end
    {A G K : Type}
    (omission commission : A)
    (endOf : A → G)
    (classOf : G → K)
    (performs : A → Prop)
    (matter : ¬ performs omission ∧ performs commission)
    (object : endOf omission = endOf commission) :
    omission ≠ commission ∧ classOf (endOf omission) = classOf (endOf commission) := ⟨fun eq => matter.1 (eq ▸ matter.2),congrArg classOf object⟩

/-- I-II.72.6, arg. 2. The objector appeals to the reference to divine law in the definition of fault. Transferring the polarity of the precept to the species requires an additional premise. -/
theorem classification_by_the_precept_violated_would_separate_the_omission_of_a_positive_precept_from_the_commission_against_a_negative_one
    {A P K : Type}
    (omission commission : A)
    (command : A → P)
    (kind : A → K)
    (affirmative : P → Prop)
    (opposition : affirmative (command omission) ∧ ¬ affirmative (command commission))
    (transfer : ∀ x y, kind x = kind y → command x = command y) :
    kind omission ≠ kind commission := fun eq => opposition.2 (transfer omission commission eq ▸ opposition.1)

/-- I-II.72.6, ad 2. Aquinas distinguishes negative precepts directing abstention and positive precepts directing accomplishment. One virtue can order both stages, and its object can specify the contrary fault. -/
theorem abstaining_from_injustice_and_fulfilling_what_is_due_can_be_successive_stages_in_one_virtue
    {S V : Type}
    (abstention fulfillment : S)
    (virtue : S → V)
    (negative positive : S → Prop)
    (stages : negative abstention ∧ positive fulfillment)
    (difference : ∀ s, negative s → ¬ positive s)
    (oneVirtue : virtue abstention = virtue fulfillment) :
    (abstention ≠ fulfillment ∧ virtue abstention = virtue fulfillment) ∧ ¬ (∀ x y, virtue x = virtue y → x = y) := by
  have d : abstention ≠ fulfillment := fun eq => difference abstention stages.1 (eq ▸ stages.2)
  exact ⟨⟨d,oneVirtue⟩,fun all => d (all abstention fulfillment oneVirtue)⟩

/-- I-II.72.6, arg. 3. The objection uses the contrast between affirmation and negation under direct natural predication. -/
theorem if_negation_has_no_direct_species_a_pure_negation_and_a_positive_act_cannot_share_a_direct_natural_species
    {A K : Type}
    (omission commission : A)
    (naturalSpecies : A → K → Prop)
    (privative : ∀ k, ¬ naturalSpecies omission k)
    (positive : ∃ k, naturalSpecies commission k) :
    (∃ k, naturalSpecies commission k) ∧ ¬ (∃ k, naturalSpecies commission k ∧ naturalSpecies omission k) := ⟨positive,fun ⟨k,h⟩ => privative k h.2⟩

/-- I-II.72.6, ad 3. Negation can be referred to the affirmation on which it depends. This grants a derivative attribution without predicating a direct natural species of a negation. -/
theorem indirect_classification_through_a_positive_ground_is_compatible_with_lacking_a_direct_natural_species
    {A K : Type}
    (omission positive : A)
    (kind : K)
    (follows : A → A → Prop)
    (direct reduced : A → K → Prop)
    (dependence : follows omission positive)
    (actual : direct positive kind)
    (indirect : ∀ a p k, follows a p → direct p k → reduced a k)
    (privation : ¬ direct omission kind) :
    (reduced omission kind ∧ ¬ direct omission kind) ∧ ¬ (∀ a k, reduced a k → direct a k) := by
  have r := indirect omission positive kind dependence actual
  exact ⟨⟨r,privation⟩,fun all => privation (all omission kind r)⟩

/-- I-II.72.6, s. c.. The counterexample uses two ways of keeping wealth. Its sole common formal object is compatible with opposite material descriptions. -/
theorem taking_anothers_goods_and_withholding_what_is_due_oppose_one_another_in_performance_but_can_share_the_aim_of_avarice
    {A G : Type}
    (taking withholding : A)
    (performs : A → Prop)
    (endOf : A → G)
    (takes : performs taking)
    (withholds : ¬ performs withholding)
    (accumulation : endOf taking = endOf withholding) :
    (taking ≠ withholding ∧ endOf taking = endOf withholding) ∧ ¬ (∀ a b, endOf a = endOf b → performs a → performs b) := ⟨Aquinas.MoralSinSpecies.commission_and_omission_can_share_an_end performs endOf taking withholding takes withholds accumulation,fun all => withholds (all taking withholding accumulation takes)⟩

/-- I-II.72.6, co.. The example of gluttony replicates the end-based analysis of avarice with different matter. Formal classification factors through the proper object or end. -/
theorem eating_to_excess_and_omitting_a_due_fast_can_share_a_formal_kind_through_the_same_appetite_despite_their_different_natural_forms
    {A M G K : Type}
    (excessiveFood omittedFast : A)
    (naturalForm : A → M)
    (endOf : A → G)
    (moralForm : G → K)
    (material : naturalForm excessiveFood ≠ naturalForm omittedFast)
    (appetite : endOf excessiveFood = endOf omittedFast) :
    (naturalForm excessiveFood ≠ naturalForm omittedFast ∧ moralForm (endOf excessiveFood) = moralForm (endOf omittedFast)) ∧ ¬ (∀ x y, moralForm (endOf x) = moralForm (endOf y) → naturalForm x = naturalForm y) := by
  have same := congrArg moralForm appetite
  exact ⟨⟨material,same⟩,fun all => material (all excessiveFood omittedFast same)⟩

end Aquinas.ThePrincipleOfRepairAndTheModesOfActing
