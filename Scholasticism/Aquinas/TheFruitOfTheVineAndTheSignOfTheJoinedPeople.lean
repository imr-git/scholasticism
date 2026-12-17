import Scholasticism.Aquinas.WheatAndTheTwoCustomsOfBread

namespace Aquinas.TheFruitOfTheVineAndTheSignOfTheJoinedPeople

/-- III.74.5, arg. 1. The objection compares the variety of baptismal waters to drinks called wines made from pomegranates and other fruits. It requires the common name to impose the same material status. -/
theorem the_water_analogy_would_admit_fruit_drinks_if_every_analogically_named_wine_were_wine_in_the_same_sense
    {D : Type}
    (fruitDrink : D)
    (calledWine allowed : D → Prop)
    (nameGiven : calledWine fruitDrink)
    (transfer : ∀ d, calledWine d → allowed d) :
    allowed fruitDrink := transfer _ nameGiven

/-- III.74.5, ad 1. Non-vine drinks can bear the name by likeness. Aquinas further notes that wine can be brought to places without vines. The exclusion relies on the article’s requirement of fruit from the vine. -/
theorem the_name_wine_used_by_resemblance_does_not_extend_the_kind_required_by_the_institution
    {D : Type}
    (fruitDrink : D)
    (calledWine fromVine allowed : D → Prop)
    (nameGiven : calledWine fruitDrink)
    (origin : ¬ fromVine fruitDrink)
    (institution : ∀ d, allowed d → fromVine d) :
    (calledWine fruitDrink ∧ ¬ allowed fruitDrink) ∧ ¬ (∀ d, calledWine d → allowed d) := by
  have boundary := Aquinas.Tertia.the_source_restricts_wine_in_the_proper_sense_to_the_product_of_the_vine D fruitDrink fromVine allowed origin institution
  exact ⟨⟨nameGiven,boundary⟩,fun h => boundary (h _ nameGiven)⟩

/-- III.74.5, arg. 2. The objection accepts the exclusion of vinegar and its origin in vine wine. The counterexample tests sufficiency of origin rather than the necessity of vine origin. -/
theorem vinegar_is_a_counterexample_to_an_origin_only_rule_if_descent_from_the_vine_is_enough
    {D : Type}
    (vinegar : D)
    (vineOrigin allowed : D → Prop)
    (origin : vineOrigin vinegar)
    (excluded : ¬ allowed vinegar) :
    ¬ (∀ d, vineOrigin d → allowed d) := fun h => excluded (h _ origin)

/-- III.74.5, ad 2. III.74.3 distinguished an altered but subsisting kind from a destroyed one. Aquinas applies that inference to wine beginning to sour and vinegar, including the separate judgment of irreverent use. -/
theorem wine_beginning_to_sour_and_vinegar_are_discriminated_by_the_same_retention_of_kind_argument_as_bread
    {D : Type}
    (souring vinegar : D)
    (wineKind allowed irreverent : D → Prop)
    (remains : wineKind souring)
    (disrespect : irreverent souring)
    (loss : ¬ wineKind vinegar)
    (criterion : ∀ d, wineKind d ↔ allowed d) :
    (allowed souring ∧ irreverent souring) ∧ ¬ allowed vinegar ∧ ¬ (∀ d, allowed d → ¬ irreverent d) := Aquinas.WheatAndTheTwoCustomsOfBread.the_kind_can_remain_in_changed_bread_even_when_the_use_of_it_is_irreverent souring vinegar wineKind allowed irreverent remains disrespect loss criterion

/-- III.74.5, arg. 3. The objection cites a conciliar prohibition on jointly distributing grapes and the offering, then brings in the prohibition on pressed wine attributed to Julius. Whole fruit, pressed must and unmatured juice are distinct cases in the reply. -/
theorem prohibiting_grapes_together_with_the_offering_reaches_all_must_only_if_the_prohibition_has_that_scope
    {C : Type}
    (grapes must : C)
    (prohibited : C → Prop)
    (council : prohibited grapes)
    (extension : prohibited grapes → prohibited must) :
    prohibited must := extension council

/-- III.74.5, ad 3. The reply says must already counts as wine and agresta is still on the way. It allows a necessity exception for newly pressed must. The case distinguishes material species, unqualified customary use and necessity. -/
theorem material_sufficiency_of_must_can_coexist_with_an_ordinary_restriction_on_its_presentation
    {D : Type}
    (must unripe : D)
    (wineKind allowed ordinarilyOffered canUseInNeed : D → Prop)
    (maturity : wineKind must ∧ ¬ wineKind unripe)
    (criterion : ∀ d, wineKind d ↔ allowed d)
    (ruleGiven : ¬ ordinarilyOffered must)
    (exceptionGiven : canUseInNeed must) :
    (allowed must ∧ ¬ ordinarilyOffered must ∧ canUseInNeed must) ∧ ¬ allowed unripe := ⟨⟨(criterion _).1 maturity.1,ruleGiven,exceptionGiven⟩,fun h => maturity.2 ((criterion _).2 h)⟩

/-- III.74.5, s. c.. Aquinas places John 15 beside the comparison with the grain in John 12. The parallel is an argument for appropriateness under Christ’s two comparisons. -/
theorem johns_true_vine_and_the_earlier_wheat_analogy_support_parallel_signs
    {I : Type}
    (grain vine : I)
    (christCompared suited : I → Prop)
    (testimony : christCompared grain ∧ christCompared vine)
    (analogy : ∀ x, christCompared x → suited x) :
    suited grain ∧ suited vine := ⟨analogy _ testimony.1,analogy _ testimony.2⟩

/-- III.74.6, arg. 1. Genesis 14 mentions the bread and wine of Melchizedek. The negative inference requires the figure to be exhaustive for all ritual details. -/
theorem silence_about_water_in_melchizedeks_gift_excludes_water_only_if_one_figure_lists_every_required_detail
    {E : Type}
    (water : E)
    (recorded prescribed : E → Prop)
    (silence : ¬ recorded water)
    (exhaustive : ∀ x, prescribed x → recorded x) :
    ¬ prescribed water := fun h => silence (exhaustive _ h)

/-- III.74.6, ad 1. With Ambrose, Aquinas draws on 1 Corinthians 10 and the water from the rock. Material absent from one figure can appear in a second figure of the same sacrifice. -/
theorem the_rock_of_the_desert_supplies_a_water_figure_missing_from_the_record_of_melchizedeks_gifts
    {F M : Type}
    (melchizedek rock : F)
    (water : M)
    (depicts : F → M → Prop)
    (absence : ¬ depicts melchizedek water)
    (exodus : depicts rock water) :
    (∃ f, depicts f water) ∧ ¬ (∀ m, (∃ f, depicts f m) → depicts melchizedek m) := ⟨⟨rock,exodus⟩,fun h => absence (h _ ⟨rock,exodus⟩)⟩

/-- III.74.6, arg. 2. The objector assumes material disjointness across different rites. This is stronger than distinguishing the acts for which a shared substance is used. -/
theorem distinguishing_sacraments_by_disjoint_material_lists_would_exclude_any_role_for_baptismal_water_in_the_cup
    {R M : Type}
    (baptism eucharist : R)
    (water : M)
    (used : R → M → Prop)
    (washing : used baptism water)
    (difference : baptism ≠ eucharist)
    (disjointness : ∀ x y m, used x m → used y m → x = y) :
    ¬ used eucharist water := fun h => difference (disjointness _ _ _ washing h)

/-- III.74.6, ad 2. Water enters baptism for washing and the cup as refreshment, under Aquinas’s reading of Psalm 22. The inference indexes the function to its rite. -/
theorem one_substance_can_enter_washing_and_refreshment_without_identifying_the_two_sacramental_uses
    {R U : Type}
    (baptism eucharist : R)
    (wash refresh : U)
    (waterUse : R → U)
    (washing : waterUse baptism = wash)
    (nourishment : waterUse eucharist = refresh)
    (different : wash ≠ refresh) :
    baptism ≠ eucharist := fun h => different (washing.symm.trans ((congrArg waterUse h).trans nourishment))

/-- III.74.6, arg. 3. The objection compares the absence of an addition to the already prepared bread with the proposed addition to the cup. It presupposes parallelism at that particular stage. -/
theorem symmetry_of_the_two_signs_excludes_a_final_addition_only_if_preparation_must_follow_the_same_order
    {M : Type}
    (bread cup : M)
    (addedAtOffering : M → Prop)
    (first : ¬ addedAtOffering bread)
    (symmetry : addedAtOffering cup → addedAtOffering bread) :
    ¬ addedAtOffering cup := fun h => first (symmetry h)

/-- III.74.6, ad 3. Bread already includes water through its preparation. Water added to wine is present through a different step. A conclusion about common composition does not require identical chronology. -/
theorem water_may_be_present_in_both_offerings_despite_different_times_of_addition
    {M : Type}
    (bread cup : M)
    (includesWater earlier later : M → Prop)
    (first : earlier bread)
    (second : later cup)
    (breadRule : ∀ x, earlier x → includesWater x)
    (cupRule : ∀ x, later x → includesWater x) :
    includesWater bread ∧ includesWater cup := ⟨breadRule _ first,cupRule _ second⟩

/-- III.74.6, s. c.. The canonical prescription concerns the offered chalice. Aquinas investigates whether omission destroys the rite separately in the following article. -/
theorem the_prescribed_mixed_offering_from_the_alexander_text_excludes_an_unmixed_offering_as_proper_observance
    {C : Type}
    (plain : C)
    (mixed properlyOffered : C → Prop)
    (unmixed : ¬ mixed plain)
    (canon : ∀ c, properlyOffered c → mixed c) :
    ¬ properlyOffered plain := fun h => unmixed (canon _ h)

/-- III.74.6, co.. Lombard IV.11 c.5 gathers the wine-sign of blood and the water-sign of the people. Aquinas uses their mixture for union with Christ and distinguishes this rationale from his other three grounds. -/
theorem the_sign_of_the_church_joined_to_christ_requires_a_different_relation_than_the_sign_of_his_blood
    {C : Type}
    (plain mixedCup : C)
    (wine water signsBlood signifiesUnion : C → Prop)
    (first : wine plain)
    (absent : ¬ water plain)
    (both : wine mixedCup ∧ water mixedCup)
    (blood : ∀ c, wine c → signsBlood c)
    (unionRule : ∀ c, signifiesUnion c ↔ wine c ∧ water c) :
    (signsBlood plain ∧ ¬ signifiesUnion plain) ∧ signifiesUnion mixedCup := Lombard.the_unmixed_wine_can_signify_the_blood_without_displaying_the_distinct_sign_of_the_people_joined_to_christ plain mixedCup wine water signsBlood signifiesUnion first absent both blood unionRule

end Aquinas.TheFruitOfTheVineAndTheSignOfTheJoinedPeople
