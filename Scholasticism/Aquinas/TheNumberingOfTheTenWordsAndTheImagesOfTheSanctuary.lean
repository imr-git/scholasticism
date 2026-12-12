import Scholasticism.Lombard.DecalogueAndVeracityArguments
import Scholasticism.Aquinas.NaturalPrinciplesInstructionAndThePlaceOfTheTenWords

namespace Aquinas.TheNumberingOfTheTenWordsAndTheImagesOfTheSanctuary

/-- I-II.100.4, arg. 1. The objection assigns the first clause to faith and the image clause to worship. It needs the assumption that the same command cannot express both virtues. -/
theorem different_virtues_of_faith_and_worship_yield_two_counted_commands_only_if_each_command_has_a_unique_virtue
    {C V : Type}
    (first image : C)
    (faith worship : V)
    (addresses : C → V → Prop)
    (attributions : addresses first faith ∧ addresses image worship)
    (distinct : faith ≠ worship)
    (uniqueVirtue : ∀ c v w, addresses c v → addresses c w → v = w) :
    first ≠ image := fun e => distinct (uniqueVirtue image faith worship (e ▸ attributions.1) attributions.2)

/-- I-II.100.4, ad 1. Hebrews 11:6 places belief in God before approaching him. Aquinas treats worship as a public profession of that antecedent faith, so a difference of virtues does not require a separate first command professing bare belief. -/
theorem outward_worship_can_profess_a_faith_already_presupposed_when_the_first_command_is_promulgated
    {P : Type}
    (worshipper : P)
    (worships approaches believes professes : P → Prop)
    (act : worships worshipper)
    (approach : ∀ p, worships p → approaches p)
    (hebrews : ∀ p, approaches p → believes p)
    (profession : ∀ p, worships p → professes p) :
    (believes worshipper ∧ professes worshipper) ∧ ¬ (∀ p, worships p → ¬ believes p) := by
  have f := hebrews worshipper (approach worshipper act)
  exact ⟨⟨f,profession worshipper act⟩,fun all => all worshipper act f⟩

/-- I-II.100.4, arg. 2. The objection extends the formal separation of honoring parents and refraining from homicide to an affirmative and a negative about fidelity to God. It assumes grammatical difference establishes different precepts. -/
theorem the_affirmative_divine_self_identification_and_negative_prohibition_must_be_counted_separately_only_under_a_rule_of_separation_by_grammatical_form
    {C K : Type}
    (profession ban : C)
    (countAs : C → K)
    (affirmative negative : C → Prop)
    (grammar : affirmative profession ∧ negative ban)
    (counting : ∀ a n, affirmative a → negative n → countAs a ≠ countAs n) :
    countAs profession ≠ countAs ban := counting profession ban grammar.1 grammar.2

/-- I-II.100.4, ad 2. The contrast with honoring parents and refraining from homicide concerns whether the contents include one another. The proof shows the condition under which adding a second clause leaves the class of people fulfilling the obligation unchanged. -/
theorem an_affirmative_and_a_negative_clause_can_express_one_obligation_when_the_required_observance_entails_the_other
    {P : Type}
    (obeysAffirmative obeysNegative : P → Prop)
    (contains : ∀ p, obeysAffirmative p → obeysNegative p) :
    ∀ p, (obeysAffirmative p ∧ obeysNegative p) ↔ obeysAffirmative p := fun p => ⟨fun h => h.1,fun h => ⟨h,contains p h⟩⟩

/-- I-II.100.4, arg. 3. Romans 7:7 cites the prohibition by one general name. The objector concludes that two acts under that common name cannot be counted separately. -/
theorem pauls_singular_reference_to_coveting_excludes_two_prohibitions_only_if_the_common_name_determines_the_whole_count
    {A N : Type}
    (spouse goods : A)
    (name : A → N)
    (samePrecept : A → A → Prop)
    (commonWord : name spouse = name goods)
    (enumeration : ∀ x y, name x = name y → samePrecept x y) :
    samePrecept spouse goods := enumeration spouse goods commonWord

/-- I-II.100.4, ad 3. Aquinas appeals to the specification of desires by their objects. The same generic description can cover the desire for a spouse and for a possession, which he distinguishes at the level of the relevant objects and acts. -/
theorem two_different_objects_of_desire_can_fall_under_pauls_singular_name_for_coveting
    {A K G : Type}
    (spouse goods : A)
    (objectKind : A → K)
    (genus : A → G)
    (paul : genus spouse = genus goods)
    (distinction : objectKind spouse ≠ objectKind goods) :
    (genus spouse = genus goods ∧ spouse ≠ goods) ∧ ¬ (∀ a b, genus a = genus b → objectKind a = objectKind b) := ⟨⟨paul,fun e => distinction (congrArg objectKind e)⟩,fun all => distinction (all spouse goods paul)⟩

/-- I-II.100.4, s. c.. Augustine’s Questions on Exodus II.71 reports both numberings and prefers three and seven. The comparison used by Lombard shows why counting the images separately and desires together need not change the acts excluded. Aquinas supplies additional grounds for favoring the grouping. -/
theorem augustines_three_and_seven_division_can_separate_the_two_desires_while_preserving_the_moral_extension_of_the_alternative_four_and_six
    {P : Type}
    (person : P)
    (otherGod imageCult covetsSpouse covetsGoods fourSix threeSeven : P → Prop)
    (firstReading : ∀ p, fourSix p ↔ ((¬ otherGod p ∧ ¬ imageCult p) ∧ ¬ (covetsSpouse p ∨ covetsGoods p)))
    (otherReading : ∀ p, threeSeven p ↔ (¬ (otherGod p ∨ imageCult p) ∧ (¬ covetsSpouse p ∧ ¬ covetsGoods p)))
    (violation : covetsGoods person) :
    (∀ p, fourSix p ↔ threeSeven p) ∧ (¬ fourSix person ∧ ¬ threeSeven person) := by
  have lists := Lombard.separating_the_image_clause_and_joining_the_two_desires_can_leave_unchanged_which_acts_the_commandments_exclude otherGod imageCult covetsSpouse covetsGoods fourSix threeSeven firstReading otherReading
  exact ⟨lists.1,lists.2 person (Or.inr violation)⟩

/-- I-II.100.4, co.. The 1892 main text and Corpus call the commanded image Seraphim, while Exodus 25:18 calls for two cherubim. The premise Aquinas needs is the authorization of a represented object. The comparative proof from the Master’s division and its commentary is applied independently of the angelic label. -/
theorem the_sanctuary_image_named_differently_in_aquinas_and_exodus_still_supplies_a_counterexample_to_prohibiting_all_representation
    {A N : Type}
    (invented portrait image : A)
    (seraphim cherubim : N)
    (hasModel forWorship prohibited represented commanded : A → Prop)
    (usedLabel : N → A → Prop)
    (invention : ¬ hasModel invented)
    (model : hasModel portrait)
    (firstCult : forWorship invented)
    (secondCult : forWorship portrait)
    (precept : ∀ x, forWorship x → prohibited x)
    (ark : commanded image)
    (figured : represented image)
    (coherent : ∀ x, commanded x → ¬ prohibited x)
    (aquinas : usedLabel seraphim image)
    (exodus : usedLabel cherubim image)
    (difference : seraphim ≠ cherubim) :
    (usedLabel seraphim image ∧ usedLabel cherubim image ∧ seraphim ≠ cherubim) ∧ (¬ forWorship image ∧ ¬ (∀ x, represented x → prohibited x)) := by
  have scope := Lombard.the_prohibition_on_setting_up_images_for_worship_does_not_forbid_every_representation_made_by_command invented portrait image hasModel forWorship prohibited represented commanded invention model firstCult secondCult precept ark figured coherent
  exact ⟨⟨aquinas,exodus,difference⟩,scope.2⟩

end Aquinas.TheNumberingOfTheTenWordsAndTheImagesOfTheSanctuary
