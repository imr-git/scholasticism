import Scholasticism.Aquinas.MoralVice

namespace Aquinas.TheOppositesOfVirtueAndTheSensesOfNature

/-- I-II.71.1, arg. 1. The objection invokes Metaphysics X and treats different descriptions of contrariety as instances of one relation. -/
theorem uniqueness_of_the_contrary_excludes_vice_only_if_vice_and_sin_oppose_virtue_in_the_same_respect
    {D : Type}
    (vice sin : D)
    (opposite : D → Prop)
    (sinOpposes : opposite sin)
    (distinct : vice ≠ sin)
    (unique : ∀ x y, opposite x → opposite y → x = y) :
    ¬ opposite vice := fun h => distinct (unique vice sin h sinOpposes)

/-- I-II.71.1, ad 1. Vice opposes due disposition, malice opposes goodness, and sin opposes good operation. Uniqueness applies within each description. -/
theorem the_uniqueness_of_a_contrary_in_one_respect_does_not_identify_opposites_in_distinct_respects
    {D R : Type}
    (vice malice sin : D)
    (disposition goodness operation : R)
    (opposing : D → R → Prop)
    (three : opposing vice disposition ∧ opposing malice goodness ∧ opposing sin operation)
    (distinction : vice ≠ sin)
    (unique : ∀ x y r, opposing x r → opposing y r → x = y) :
    (opposing malice goodness ∧ opposing sin operation) ∧ disposition ≠ operation := ⟨three.2,fun eq => distinction (unique vice sin operation (eq ▸ three.1) three.2.2)⟩

/-- I-II.71.1, arg. 2. The objection proceeds from what the word virtue signifies about a power. It discounts a contrary described through the condition of its bearer. -/
theorem the_language_of_a_perfected_power_would_exclude_vice_only_if_every_opposite_had_to_name_the_power_itself
    {D : Type}
    (vice : D)
    (namesPower opposesVirtue : D → Prop)
    (word : ¬ namesPower vice)
    (requirement : ∀ d, opposesVirtue d → namesPower d) :
    ¬ opposesVirtue vice := fun h => word (requirement vice h)

/-- I-II.71.1, ad 2. The power is a principle of acting. Its perfection therefore includes a due disposition of what has the power. -/
theorem because_operation_depends_on_actual_disposition_a_defect_of_the_bearer_can_obstruct_the_capacity_for_good_operation
    {H : Type}
    (bearer : H)
    (wellDisposed ableToProduceGood defective : H → Prop)
    (fault : defective bearer)
    (privation : ∀ h, defective h → ¬ wellDisposed h)
    (principle : ∀ h, ableToProduceGood h → wellDisposed h) :
    ¬ wellDisposed bearer ∧ ¬ ableToProduceGood bearer := ⟨privation bearer fault,fun h => privation bearer fault (principle bearer h)⟩

/-- I-II.71.1, arg. 3. The objection takes Cicero’s analogy of psychic health as an exact definition and assumes vice names something else. -/
theorem identifying_virtue_with_health_and_taking_disease_as_its_unique_opposite_would_replace_vice_with_disease
    {D : Type}
    (disease vice : D)
    (oppositeHealth oppositeVirtue : D → Prop)
    (ill : oppositeHealth disease)
    (identityOfOppositions : ∀ x, oppositeVirtue x → oppositeHealth x)
    (unique : ∀ x y, oppositeHealth x → oppositeHealth y → x = y)
    (difference : vice ≠ disease) :
    ¬ oppositeVirtue vice := fun h => difference (unique vice disease (identityOfOppositions vice h) ill)

/-- I-II.71.1, ad 3. Cicero distinguishes bodily disturbance, illness accompanied by weakness and disagreement among parts. Aquinas uses the person sinning through weakness or passion to delimit the health analogy. -/
theorem a_disordered_affection_without_the_condition_called_disease_makes_viciousness_a_wider_description
    {H : Type}
    (passionCase : H)
    (vicious diseased ill : H → Prop)
    (caseOfPassion : vicious passionCase ∧ ¬ diseased passionCase)
    (illness : ∀ h, ill h → diseased h) :
    (vicious passionCase ∧ ¬ ill passionCase) ∧ ¬ (∀ h, vicious h → diseased h) := ⟨⟨caseOfPassion.1,fun h => caseOfPassion.2 (illness passionCase h)⟩,fun all => caseOfPassion.2 (all passionCase caseOfPassion.1)⟩

/-- I-II.71.1, s. c.. Augustine answers the fourth argument in the booklet attributed to Caelestius. The defect of the foot can remain at rest; avarice can remain without an act of robbery. Aquinas uses his description of a bad quality. -/
theorem the_avaricious_person_who_is_not_presently_stealing_exemplifies_a_bad_quality_without_its_corresponding_act
    {P : Type}
    (miser : P)
    (avaricious presentlyStealing badlyDisposed : P → Prop)
    (caseOfAvarice : avaricious miser ∧ ¬ presentlyStealing miser)
    (quality : ∀ p, avaricious p → badlyDisposed p) :
    (badlyDisposed miser ∧ ¬ presentlyStealing miser) ∧ ¬ (∀ p, badlyDisposed p → presentlyStealing p) := by
  have b := quality miser caseOfAvarice.1
  exact ⟨⟨b,caseOfAvarice.2⟩,fun all => caseOfAvarice.2 (all miser b)⟩

/-- I-II.71.1, co.. The answer distinguishes a characteristic disposition, the goodness following it, and the ordered act for which it equips its bearer. The direct opposition concerns disposition. -/
theorem the_constitutive_opposition_of_vice_to_virtue_is_explained_by_their_incompatible_relations_to_due_disposition
    {H : Type}
    (disposition : H)
    (virtuous due vicious : H → Prop)
    (fault : vicious disposition)
    (privation : ∀ h, vicious h → ¬ due h)
    (perfection : ∀ h, virtuous h → due h) :
    ¬ due disposition ∧ ¬ virtuous disposition := ⟨privation disposition fault,Aquinas.MoralVice.vice_opposes_the_constitution_of_virtue virtuous due vicious disposition fault privation perfection⟩

/-- I-II.71.2, arg. 1. The objection argues from the mode of production of the contrary virtue. Its inference needs opposition to something naturally produced to be necessary for a vice to be contrary to nature. -/
theorem a_virtues_acquisition_by_training_or_infusion_undermines_an_argument_that_takes_nature_only_as_origin
    {D : Type}
    (habit : D)
    (oppositeInnate contraryToNature : D → Prop)
    (origin : ¬ oppositeInnate habit)
    (originOnly : ∀ d, contraryToNature d → oppositeInnate d) :
    ¬ contraryToNature habit := fun h => origin (originOnly habit h)

/-- I-II.71.2, ad 1. Aquinas invokes Cicero’s rhetorical definition. The established disposition is in conformity with reason despite its origin in repeated acts or infusion. -/
theorem an_acquired_disposition_can_direct_a_person_toward_what_fits_nature_without_itself_being_innate
    {H : Type}
    (trained : H)
    (innate ordersToReason accordsWithNature : H → Prop)
    (acquired : ¬ innate trained ∧ ordersToReason trained)
    (humanForm : ∀ h, ordersToReason h → accordsWithNature h) :
    (accordsWithNature trained ∧ ¬ innate trained) ∧ ¬ (∀ h, accordsWithNature h → innate h) := by
  have fitting := humanForm trained acquired.2
  exact ⟨⟨fitting,acquired.1⟩,fun all => acquired.1 (all trained fitting)⟩

/-- I-II.71.2, arg. 2. The objection from Ethics II combines Aristotle’s rule about natural tendencies with habituation to vice. -/
theorem the_stone_that_cannot_be_trained_to_rise_supplies_a_premise_about_native_tendency_applied_to_a_learned_vice
    {D : Type}
    (vice : D)
    (learned contraryToNature : D → Prop)
    (habit : learned vice)
    (physicalRule : ∀ d, contraryToNature d → ¬ learned d) :
    ¬ contraryToNature vice := fun h => physicalRule vice h habit

/-- I-II.71.2, ad 2. The case of learned vice satisfies the first description. Aristotle’s exclusion of habituation concerns the second. -/
theorem being_opposed_to_the_norm_of_rational_nature_and_being_excluded_by_a_native_tendency_have_different_extensions
    {H : Type}
    (vice : H)
    (learned againstRationalNorm prohibitedByTendency : H → Prop)
    (caseOfVice : learned vice ∧ againstRationalNorm vice)
    (physical : ∀ h, prohibitedByTendency h → ¬ learned h) :
    (againstRationalNorm vice ∧ ¬ prohibitedByTendency vice) ∧ ¬ (∀ h, againstRationalNorm h → prohibitedByTendency h) := by
  have n : ¬ prohibitedByTendency vice := fun h => physical vice h caseOfVice.1
  exact ⟨⟨caseOfVice.2,n⟩,fun all => n (all vice caseOfVice.2)⟩

/-- I-II.71.2, arg. 3. Matthew 7:13 describes many taking the broad way. The objection adds that what is contrary to nature seldom occurs. -/
theorem taking_frequency_as_the_measure_of_nature_would_make_a_widespread_fault_natural
    {D : Type}
    (vice : D)
    (frequent againstNature : D → Prop)
    (many : frequent vice)
    (frequency : ∀ d, againstNature d → ¬ frequent d) :
    ¬ againstNature vice := fun h => frequency vice h many

/-- I-II.71.2, ad 3. Sensible activity comes earlier in human development than rational completion. The text locates vice in following sensible attraction against reason, rather than in the mere occurrence of sensation. -/
theorem the_frequency_of_sensible_attraction_does_not_make_its_opposition_to_reason_a_rational_perfection
    {A : Type}
    (disordered innocent : A)
    (followsSense opposesReason vicious : A → Prop)
    (cases : followsSense disordered ∧ opposesReason disordered ∧ followsSense innocent ∧ ¬ opposesReason innocent)
    (definitionOfCase : ∀ a, followsSense a → (vicious a ↔ opposesReason a)) :
    (vicious disordered ∧ ¬ vicious innocent) ∧ ¬ (∀ a, followsSense a → vicious a) := by
  have d := (definitionOfCase disordered cases.1).2 cases.2.1
  have n : ¬ vicious innocent := fun h => cases.2.2.2 ((definitionOfCase innocent cases.2.2.1).1 h)
  exact ⟨⟨d,n⟩,fun all => n (all innocent cases.2.2.1)⟩

/-- I-II.71.2, arg. 4. The objection sets the relation to God’s law against the relation to nature without considering dependence between the rules. -/
theorem augustines_definition_against_eternal_law_would_displace_the_natural_standard_only_if_the_superior_law_excluded_it
    {A : Type}
    (fault : A)
    (againstLaw againstNature : A → Prop)
    (augustine : againstLaw fault)
    (exclusive : ∀ a, againstLaw a → ¬ againstNature a) :
    ¬ againstNature fault := exclusive fault augustine

/-- I-II.71.2, ad 4. The analogy of art and artifact allows one disorder to be measured by a proximate and an originating standard. Augustine supplies the claim that natures come from the divine art. -/
theorem a_deviation_from_the_derived_rational_order_can_also_be_a_deviation_from_the_art_that_establishes_it
    {A : Type}
    (fault : A)
    (againstReason contraryToExemplar againstLaw : A → Prop)
    (disorder : againstReason fault)
    (derived : ∀ a, againstReason a → contraryToExemplar a)
    (art : ∀ a, contraryToExemplar a → againstLaw a) :
    againstReason fault ∧ againstLaw fault := ⟨disorder,art fault (derived fault disorder)⟩

/-- I-II.71.2, s. c.. On Free Choice III describes vice as contrary to nature precisely as vice. Its application assumes an existing nature whose proper perfection is the measure of the privation. -/
theorem the_augustinian_privation_argument_requires_a_nature_in_which_the_due_good_is_missing
    {H : Type}
    (defect : H)
    (missingDue contraryToNature : H → Prop)
    (privation : missingDue defect)
    (measure : ∀ d, missingDue d → contraryToNature d) :
    missingDue defect ∧ contraryToNature defect := ⟨privation,measure defect privation⟩

/-- I-II.71.2, co.. Aquinas applies the general account of due disposition to the rational nature in which a person is specified. Dionysius locates the relevant human good in accordance with reason. -/
theorem the_rational_form_supplies_the_specifically_human_measure_for_a_vicious_disposition
    {H : Type}
    (habit : H)
    (againstReason fittingHuman vice : H → Prop)
    (fault : vice habit)
    (disorder : ∀ h, vice h → againstReason h)
    (rationalForm : ∀ h, fittingHuman h → ¬ againstReason h) :
    againstReason habit ∧ ¬ fittingHuman habit := ⟨disorder habit fault,Aquinas.MoralVice.vice_is_contrary_to_specifically_human_nature againstReason fittingHuman vice habit fault disorder rationalForm⟩

end Aquinas.TheOppositesOfVirtueAndTheSensesOfNature
