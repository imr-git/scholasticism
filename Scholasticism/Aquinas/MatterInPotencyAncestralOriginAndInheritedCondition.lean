import Scholasticism.Aquinas.LegalFiliationTheEvangelistsListsAndBodilyPresence

namespace Aquinas.MatterInPotencyAncestralOriginAndInheritedCondition

/-- III.31.5, arg. 1. The collect says that the Word took flesh from the Virgin. The objection excludes blood because it differs from flesh. It therefore presupposes that the material must already possess the form named in describing the resulting body. -/
theorem taking_flesh_from_the_virgin_requires_material_already_flesh_only_under_a_premise_of_unchanged_form
    {M : Type}
    (source alreadyFlesh blood : M → Prop)
    (matter : M)
    (received : source matter)
    (unchanged : ∀ m, source m → alreadyFlesh m)
    (different : ∀ m, alreadyFlesh m → ¬ blood m) :
    ¬ blood matter := different _ (unchanged _ received)

/-- III.31.5, ad 1. In Aquinas’s Aristotelian account the material can be potentially flesh without being a piece of existing flesh or bone. Removing an actual integral part would diminish the mother’s integrity. The distinction is a premise in the medieval account of formation. -/
theorem matter_potentially_flesh_can_account_for_the_result_without_removal_of_an_actual_integral_part
    {M : Type}
    (ableToBecomeFlesh integral removableWithoutLoss : M → Prop)
    (matter part : M)
    (source : ableToBecomeFlesh matter ∧ ¬ integral matter)
    (actual : integral part)
    (loss : ∀ m, integral m → ¬ removableWithoutLoss m) :
    (ableToBecomeFlesh matter ∧ ¬ integral matter) ∧ ¬ removableWithoutLoss part := ⟨source,loss _ actual⟩

/-- III.31.5, arg. 2. Genesis names bone and flesh in the origin of Eve. The objection requires more than miraculous origin in both cases in order to transfer the same description of proximate matter to Christ’s birth. -/
theorem using_eves_formation_to_identify_the_material_of_the_incarnation_requires_the_same_material_in_both_miracles
    {E : Type}
    (miraculous fromBone : E → Prop)
    (eve christ : E)
    (first : miraculous eve ∧ fromBone eve)
    (second : miraculous christ)
    (parity : ∀ a b, miraculous a → miraculous b → fromBone a → fromBone b) :
    fromBone christ := parity _ _ first.1 second first.2

/-- III.31.5, ad 2. Aquinas proposes that the matter taken from Adam did not belong to his personal bodily integrity in the relevant sense. He declines to apply that supposition to Mary. A case with the special condition and another without it defeats unrestricted transfer. -/
theorem adams_special_status_as_a_principle_of_human_nature_prevents_the_rib_example_from_determining_marys_material_contribution
    {P : Type}
    (materialProvided specialReserve : P → Prop)
    (adam mary : P)
    (origin : materialProvided adam ∧ specialReserve adam)
    (mother : materialProvided mary ∧ ¬ specialReserve mary) :
    (materialProvided adam ∧ materialProvided mary) ∧ ¬ (∀ p, materialProvided p → specialReserve p) := ⟨⟨origin.1,mother.1⟩,fun all => mother.2 (all _ mother.1)⟩

/-- III.31.5, arg. 3. The third objection compares what it takes to be the material in other conceptions with Damascene’s description of this one. The conclusion depends on whether the common species fixes every circumstance of preparation. -/
theorem sharing_the_human_species_requires_the_same_material_preparation_only_if_the_mode_of_preparation_is_fixed_by_species
    {B S : Type}
    (species : B → S)
    (usualPreparation : B → Prop)
    (christ other : B)
    (nature : species christ = species other)
    (ordinary : usualPreparation other)
    (fixed : ∀ a b, species a = species b → usualPreparation b → usualPreparation a) :
    usualPreparation christ := fixed _ _ nature ordinary

/-- III.31.5, ad 3. Within the physiology he adopts Aquinas distinguishes what is prepared for formation from matter eliminated as a residue. He further denies the ordinary agency in this conception. The model records the distinction Aquinas invokes to read Damascene, independently of its historical physiology. -/
theorem the_difference_between_matter_prepared_for_a_form_and_what_is_discarded_limits_the_objections_comparison
    {M : Type}
    (prepared discarded furnished : M → Prop)
    (source residue : M)
    (chosen : prepared source ∧ furnished source)
    (waste : discarded residue)
    (opposition : ∀ m, discarded m → ¬ prepared m) :
    (furnished source ∧ prepared source) ∧ ¬ prepared residue := ⟨⟨chosen.2,chosen.1⟩,opposition _ waste⟩

/-- III.31.5, s. c.. The quotation from John Damascene names material taken from Mary and flesh animated by a rational soul. It supplies one witness satisfying both descriptions without distinguishing a stage at which the flesh is assumed without that soul. -/
theorem damascenes_description_joins_maternal_origin_and_rational_animation_in_the_same_assumed_flesh
    {B : Type}
    (receivedFromMary rationallyAnimated : B → Prop)
    (flesh : B)
    (damascene : receivedFromMary flesh ∧ rationallyAnimated flesh) :
    ∃ b, receivedFromMary b ∧ rationallyAnimated b := ⟨flesh,damascene⟩

/-- III.31.6, arg. 1. The objection understands bodily substance in Adam as the actual presence of an identifiable piece of matter destined to be Christ’s body. The latter is an interpretation of ancestral presence. -/
theorem augustines_reference_to_bodily_substance_implies_a_designated_parcel_in_adam_only_on_a_stronger_reading_of_in
    {P : Type}
    (bodilyOrigin designatedParcel : P → Prop)
    (ancestor : P)
    (augustine : bodilyOrigin ancestor)
    (reading : ∀ p, bodilyOrigin p → designatedParcel p) :
    designatedParcel ancestor := reading _ augustine

/-- III.31.6, ad 1. Aquinas describes Adam as an ancestral active principle of the succession ending in Mary, not a store of already designated material. He distinguishes that antecedent causal role from the formative agency in Christ’s own conception. -/
theorem ancestral_preparation_can_explain_a_material_origin_without_forming_this_body_by_the_ancestors_immediate_agency
    {P : Type}
    (ancestralCause immediateAgent materialStored : P → Prop)
    (adam : P)
    (succession : ancestralCause adam)
    (extraordinary : ¬ immediateAgent adam)
    (noParcel : ¬ materialStored adam) :
    (ancestralCause adam ∧ ¬ immediateAgent adam) ∧ ¬ (∀ p, ancestralCause p → materialStored p) := ⟨⟨succession,extraordinary⟩,fun rule => noParcel (rule _ succession)⟩

/-- III.31.6, arg. 2. The objection calls the seed a determinate thing in David and infers a determinate piece remaining the same through the succession. The inference depends on transferring the designation at the ancestor to the material present in the later child. -/
theorem the_phrase_seed_of_david_does_not_by_its_grammar_identify_a_numerically_permanent_piece_of_matter
    {P : Type}
    (namedSeed permanentParcel : P → Prop)
    (david : P)
    (paul : namedSeed david)
    (identityRule : ∀ p, namedSeed p → permanentParcel p) :
    permanentParcel david := identityRule _ paul

/-- III.31.6, ad 2. The text distinguishes the manner of Mary’s descent from Christ’s manner of origin in her. The central inference composes the line through Mary even though a numerically identical designated parcel is absent. -/
theorem mary_can_mediate_davidic_descent_without_transmitting_a_permanent_parcel_from_david
    {P : Type}
    (child mary david : P)
    (descended sameParcel : P → P → Prop)
    (birth : descended child mary)
    (parentage : descended mary david)
    (line : ∀ x y z, descended x y → descended y z → descended x z)
    (noPiece : ¬ sameParcel child david) :
    (descended child mary ∧ descended child david) ∧ ¬ sameParcel child david := by
  have prior := Aquinas.Tertia.mediated_descent_need_not_preserve_a_designated_portion_of_matter P child mary david descended sameParcel birth parentage line noPiece
  exact ⟨⟨birth,prior.1⟩,prior.2⟩

/-- III.31.6, arg. 3. The objection would dissolve relation to the human race if the very same matter were absent from Adam. Kinship therefore proves a designated parcel only after adopting this material criterion. -/
theorem the_objector_makes_a_permanent_piece_of_matter_a_necessary_condition_of_human_kinship
    {P : Type}
    (humanKin sameMatter : P → Prop)
    (child : P)
    (kin : humanKin child)
    (criterion : ∀ p, humanKin p → sameMatter p) :
    sameMatter child := criterion _ kin

/-- III.31.6, ad 3. Aquinas bases human kinship on likeness of species and the proximate material and generative origin. He therefore allows differences in the remote material. In a case meeting the proximate standard, lack of remote identity does not exclude the shared kinship. -/
theorem a_difference_of_remote_material_source_does_not_defeat_kinship_grounded_in_species_and_proximate_origin
    {P : Type}
    (commonSpecies proximate sameRemote kin : P → Prop)
    (child : P)
    (nature : commonSpecies child)
    (mother : proximate child)
    (remote : ¬ sameRemote child)
    (affinity : ∀ p, commonSpecies p → proximate p → kin p) :
    kin child ∧ ¬ (∀ p, kin p → sameRemote p) := by
  have k := affinity _ nature mother
  exact ⟨k,fun all => remote (all _ k)⟩

/-- III.31.6, s. c.. Aquinas uses Augustine’s one-way inclusion: whichever mode of ancestral presence belongs to Christ also belongs to others, while the converse may fail. If others lacked presence as a designated portion, that mode is excluded in Christ by the stated direction. -/
theorem augustines_asymmetry_of_ancestral_presence_allows_a_property_to_be_ruled_out_by_the_comparison_with_other_descendants
    {M : Type}
    (inChrist inOthers : M → Prop)
    (asParcel : M)
    (augustine : ∀ m, inChrist m → inOthers m)
    (ordinary : ¬ inOthers asParcel) :
    ¬ inChrist asParcel := fun h => ordinary (augustine _ h)

end Aquinas.MatterInPotencyAncestralOriginAndInheritedCondition
