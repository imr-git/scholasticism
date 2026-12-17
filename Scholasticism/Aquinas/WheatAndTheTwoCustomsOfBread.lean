import Scholasticism.Aquinas.TertiaConfirmationAndEucharist
import Scholasticism.Aquinas.TheEndsOfTheEucharisticMatterAndTheQuestionOfQuantity

namespace Aquinas.WheatAndTheTwoCustomsOfBread

/-- III.74.3, arg. 1. The objection joins the harshness of barley and its use to feed the multitude in John 6, then treats them as the criteria of the memorial. -/
theorem hard_barley_at_the_feeding_favors_barley_only_with_a_rule_selecting_eucharistic_matter
    {F : Type}
    (barley : F)
    (usedAtFeeding harsh preferred : F → Prop)
    (meal : usedAtFeeding barley)
    (quality : harsh barley)
    (criterion : ∀ f, usedAtFeeding f → harsh f → preferred f) :
    preferred barley := criterion _ meal quality

/-- III.74.3, ad 1. Augustine offers either earlier outward rites covering inward nourishment or a people attached to bodily desire. In either case the sign refers primarily to that earlier condition. Reading the husk this way supplies no prescription for the material of the new rite. -/
theorem both_readings_of_the_barley_husk_can_refer_to_an_earlier_dispensation
    {M : Type}
    (selected law people : M)
    (figuresEarlier identifiesNewMatter : M → Prop)
    (alternatives : selected = law ∨ selected = people)
    (lawReading : figuresEarlier law)
    (peopleReading : figuresEarlier people)
    (scope : ∀ x, figuresEarlier x → ¬ identifiesNewMatter x) :
    figuresEarlier selected ∧ ¬ identifiesNewMatter selected := by
  have earlier : figuresEarlier selected := alternatives.elim (fun h => h.symm ▸ lawReading) (fun h => h.symm ▸ peopleReading)
  exact ⟨earlier,scope _ earlier⟩

/-- III.74.3, arg. 2. The objection invokes the like appearance of far and spelta and reports local use. Its inference needs appearance to distinguish species decisively. -/
theorem like_appearance_can_establish_the_same_grain_only_if_appearance_identifies_species
    {G S K : Type}
    (grain wheat : G)
    (shape : G → S)
    (species : G → K)
    (appearance : shape grain = shape wheat)
    (ruleGiven : ∀ x y, shape x = shape y → species x = species y) :
    species grain = species wheat := ruleGiven _ _ appearance

/-- III.74.3, ad 2. Dog and wolf illustrate a similar outline in distinct kinds. Aquinas judges grains in light of his account of what can grow from wheat seed. -/
theorem a_shared_outline_can_signify_kinship_without_identifying_the_kind_of_grain
    {O S K : Type}
    (dog wolf : O)
    (outline : O → S)
    (kind : O → K)
    (similarity : outline dog = outline wolf)
    (distinction : kind dog ≠ kind wolf) :
    ¬ (∀ x y, outline x = outline y → kind x = kind y) := fun same => distinction (same _ _ similarity)

/-- III.74.3, arg. 3. The objection combines the frequent presence of other grain with a universal rule about mixture losing the species. -/
theorem treating_every_admixture_as_species_change_would_disqualify_each_ordinary_mixed_loaf
    {F : Type}
    (common mixed retainsWheatKind : F → Prop)
    (observation : ∀ x, common x → mixed x)
    (allMixtures : ∀ x, mixed x → ¬ retainsWheatKind x) :
    ∀ x, common x → ¬ retainsWheatKind x := fun x hx => allMixtures x (observation x hx)

/-- III.74.3, ad 3. Aquinas distinguishes negligible admixture from one extensive enough to change the kind. The judgment about use follows from the specified kind of bread. -/
theorem minor_admixture_and_species_change_fall_on_different_sides_of_the_material_requirement
    {F : Type}
    (slight extensive : F)
    (wheatBread properMatter : F → Prop)
    (dominance : wheatBread slight)
    (alteration : ¬ wheatBread extensive)
    (enough : ∀ f, wheatBread f → properMatter f)
    (required : ∀ f, properMatter f → wheatBread f) :
    properMatter slight ∧ ¬ properMatter extensive := ⟨enough _ dominance,Aquinas.Tertia.a_loaf_of_another_grain_fails_the_specified_species_of_matter F extensive wheatBread properMatter alteration required⟩

/-- III.74.3, arg. 4. The objection appeals to reported practice and a comprehensive rule about corruption. The reply distinguishes a disposition toward corruption from the loss of the species. -/
theorem a_report_about_corrupted_bread_conflicts_with_the_species_requirement_if_every_alteration_changes_kind
    {B : Type}
    (loaf : B)
    (altered breadKind validMatter : B → Prop)
    (observation : altered loaf)
    (absoluteChange : ∀ x, altered x → ¬ breadKind x)
    (reportGiven : validMatter loaf) :
    ¬ (∀ x, validMatter x → breadKind x) := fun h => absoluteChange _ observation (h _ reportGiven)

/-- III.74.3, ad 4. Some deterioration leaves bread present, whereas further change can dissolve its species. Irreverence concerns a separate norm. Aquinas applies his diagnosis to amidum while reporting a dissent. -/
theorem the_kind_can_remain_in_changed_bread_even_when_the_use_of_it_is_irreverent
    {F : Type}
    (altered destroyed : F)
    (breadKind validMatter usedIrreverently : F → Prop)
    (remains : breadKind altered)
    (irreverence : usedIrreverently altered)
    (loss : ¬ breadKind destroyed)
    (criterion : ∀ x, breadKind x ↔ validMatter x) :
    (validMatter altered ∧ usedIrreverently altered) ∧ ¬ validMatter destroyed ∧ ¬ (∀ x, validMatter x → ¬ usedIrreverently x) := by
  have valid := (criterion _).1 remains
  exact ⟨⟨valid,irreverence⟩,fun h => loss ((criterion _).2 h),fun h => h _ valid irreverence⟩

/-- III.74.3, s. c.. John 12 relates the falling grain to Christ’s death. The step to the fitness of its bread relies on the sacrament’s containing that same Christ. -/
theorem the_dying_grain_in_john_supplies_a_likeness_for_the_eucharistic_bread
    {E : Type}
    (wheatGrain : E)
    (christComparedTo breadFits : E → Prop)
    (john : christComparedTo wheatGrain)
    (interpretation : ∀ x, christComparedTo x → breadFits x) :
    christComparedTo wheatGrain ∧ breadFits wheatGrain := ⟨john,interpretation _ john⟩

/-- III.74.4, arg. 1. The objection reads the Johannine before-Passover dating as excluding the supper from the observance. The reply contests that dating inference. -/
theorem a_supper_wholly_outside_the_period_of_unleavened_bread_would_escape_its_legal_requirement
    {T : Type}
    (evening : T)
    (withinObservance unleavenedRequired : T → Prop)
    (reading : ¬ withinObservance evening)
    (legalScope : ∀ t, unleavenedRequired t → withinObservance t) :
    ¬ unleavenedRequired evening := fun h => reading (legalScope _ h)

/-- III.74.4, ad 1. Aquinas expressly returns to III.46.9. Its evening-based reckoning permits the Synoptics to place the meal in the observance while John calls it before the ensuing day. -/
theorem the_supper_can_precede_the_festive_day_and_belong_to_the_observance_during_which_leaven_is_removed
    {T : Type}
    (meal : T)
    (beforeDay observance evening : T → Prop)
    (dateGiven : evening meal)
    (civilReckoning : ∀ t, evening t → beforeDay t)
    (festalReckoning : ∀ t, evening t → observance t) :
    (beforeDay meal ∧ observance meal) ∧ ¬ (∀ t, beforeDay t → ¬ observance t) := Aquinas.TheCalendarsOfPassoverAndThePlaceOfTheOffering.the_same_evening_can_precede_a_festive_day_by_one_reckoning_and_begin_its_observance_by_another meal beforeDay observance evening dateGiven civilReckoning festalReckoning

/-- III.74.4, arg. 2. Exodus 12 requires unleavened bread. The objection treats every later instance of that material use as observance of the ceremony. -/
theorem a_prohibition_of_an_earlier_ceremony_reaches_the_new_rite_only_if_material_resemblance_identifies_the_observance
    {A : Type}
    (supper : A)
    (usesUnleavened observesEarlier lawful : A → Prop)
    (bread : usesUnleavened supper)
    (sameObservance : ∀ a, usesUnleavened a → observesEarlier a)
    (boundary : ∀ a, observesEarlier a → ¬ lawful a) :
    ¬ lawful supper := boundary _ (sameObservance _ bread)

/-- III.74.4, ad 2. The firstfruits offering used leavened loaves. Each ecclesial custom overlaps with an earlier usage. The purpose of following Christ’s institution distinguishes the object of observance. -/
theorem prior_uses_of_both_forms_of_bread_prevent_material_similarity_from_selecting_one_church_for_the_charge
    {A : Type}
    (latin greek : A)
    (hasEarlierParallel intendsEarlierCeremony : A → Prop)
    (twoParallels : hasEarlierParallel latin ∧ hasEarlierParallel greek)
    (latinPurpose : ¬ intendsEarlierCeremony latin) :
    (hasEarlierParallel latin ∧ hasEarlierParallel greek) ∧ ¬ (∀ a, hasEarlierParallel a → intendsEarlierCeremony a) := ⟨twoParallels,fun h => latinPurpose (h _ twoParallels.1)⟩

/-- III.74.4, arg. 3. The gloss on Matthew 13 supplies the association with fervor. A further rule gives that association priority over other uses of leaven. -/
theorem the_image_of_charity_yields_a_preference_if_a_rite_of_charity_must_select_that_image
    {M : Type}
    (leaven : M)
    (signifiesFervor preferredForCharity : M → Prop)
    (gloss : signifiesFervor leaven)
    (choiceRule : ∀ m, signifiesFervor m → preferredForCharity m) :
    preferredForCharity leaven := choiceRule _ gloss

/-- III.74.4, ad 3. Increase and savor give an image of fervor while leaven’s own change is taken as an image of corruption. The two grounds of interpretation are formally distinct. -/
theorem leavens_effect_and_what_aquinas_calls_its_kind_furnish_different_significations
    {G S : Type}
    (effect kindGround : G)
    (charity corruption : S)
    (meaning : G → S)
    (effectReading : meaning effect = charity)
    (kindReading : meaning kindGround = corruption)
    (different : charity ≠ corruption) :
    effect ≠ kindGround := fun h => different (effectReading.symm.trans ((congrArg meaning h).trans kindReading))

/-- III.74.4, arg. 4. The objection invokes baptismal water of different temperatures or salinity. The comparison treats the accidents alike for liturgical selection. -/
theorem the_water_temperature_analogy_requires_that_the_two_accidents_have_the_same_relevance
    {A : Type}
    (warmth leaven : A)
    (requiresDistinction : A → Prop)
    (baptism : ¬ requiresDistinction warmth)
    (analogy : requiresDistinction leaven → requiresDistinction warmth) :
    ¬ requiresDistinction leaven := fun h => baptism (analogy h)

/-- III.74.4, ad 4. Aquinas relates the concern about leaven to the limit reached when corruption destroys the kind of bread. An actual leavened loaf can remain sound. -/
theorem further_corruption_can_destroy_the_matter_although_a_sound_leavened_loaf_is_bread
    {F : Type}
    (sound destroyed : F)
    (breadKind validMatter : F → Prop)
    (soundLoaf : breadKind sound)
    (loss : ¬ breadKind destroyed)
    (criterion : ∀ f, breadKind f ↔ validMatter f) :
    validMatter sound ∧ ¬ validMatter destroyed := ⟨(criterion _).1 soundLoaf,fun h => loss ((criterion _).2 h)⟩

/-- III.74.4, s. c.. The Litteras case reports leavened bread and a wooden cup. The discipline of the reported case and the possibility of another community’s use of leaven can coexist. -/
theorem discipline_in_the_decretal_is_consistent_with_the_possibility_of_eastern_celebration
    {C : Type}
    (cited eastern : C)
    (usesLeaven sanctioned possible : C → Prop)
    (reportGiven : usesLeaven cited ∧ sanctioned cited)
    (greek : usesLeaven eastern ∧ possible eastern) :
    (usesLeaven cited ∧ sanctioned cited) ∧ ¬ (∀ c, usesLeaven c → ¬ possible c) := ⟨reportGiven,fun h => h _ greek.1 greek.2⟩

/-- III.74.4, co.. Both kinds satisfy the shared wheat requirement. The obligation to follow a custom is indexed to the celebrant’s church. Aquinas argues separately for his preference for the Latin custom. -/
theorem the_two_churches_can_require_different_customs_while_each_bread_remains_possible_matter
    {B : Type}
    (risen flat : B)
    (wheatBread possible latinUses greekUses : B → Prop)
    (first : wheatBread risen)
    (nextBread : wheatBread flat)
    (common : ∀ b, wheatBread b → possible b)
    (latin : latinUses flat ∧ ¬ latinUses risen)
    (greek : greekUses risen ∧ ¬ greekUses flat) :
    (possible risen ∧ possible flat) ∧ ¬ (∀ b, possible b → latinUses b) ∧ ¬ (∀ b, possible b → greekUses b) := by
  have both := Aquinas.Tertia.leavening_custom_and_the_kind_of_bread_are_distinct_conditions B risen flat wheatBread possible first nextBread common
  exact ⟨both,fun h => latin.2 (h _ both.1),fun h => greek.2 (h _ both.2)⟩

end Aquinas.WheatAndTheTwoCustomsOfBread
