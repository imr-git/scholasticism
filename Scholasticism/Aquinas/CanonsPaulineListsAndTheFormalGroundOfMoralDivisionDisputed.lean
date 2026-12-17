import Scholasticism.Aquinas.TheFourActsOfPracticalReasonAndIsidoresFourAspectsOfSpeechDisputed

namespace Aquinas.CanonsPaulineListsAndTheFormalGroundOfMoralDivisionDisputed

/-- II-II.154.1, arg. 1. The objection charges the sixfold division with appealing only to a difference of matter. The article’s own account allows a different circumstance to leave the formal object and hence the moral species unchanged. -/
theorem material_variation_alone_cannot_establish_a_new_moral_species_if_the_formal_object_is_preserved
    {A O K : Type}
    (object : A → O)
    (kind : A → K)
    (differs : A → A → Prop)
    (first second : A)
    (circumstances : differs first second)
    (same : object first = object second)
    (form : ∀ a b, object a = object b → kind a = kind b) :
    differs first second ∧ kind first = kind second := Aquinas.KindsAndObjectsOfSexualWrong.a_difference_in_circumstance_need_not_be_a_difference_in_moral_species object kind differs first second circumstances same form

/-- II-II.154.1, arg. 2. The objection appeals to adultery’s further wrong against a spouse. Descriptions of an act under justice and under another virtue can overlap even when an act in the second category exists without that particular injustice. -/
theorem a_breach_of_justice_would_exclude_a_second_classification_only_under_a_disjointness_assumption
    {A : Type}
    (wrongUnderChastity unjust : A → Prop)
    (double other : A)
    (together : wrongUnderChastity double ∧ unjust double)
    (separate : wrongUnderChastity other ∧ ¬ unjust other) :
    (∃ a, wrongUnderChastity a ∧ unjust a) ∧ ¬ (∀ a, wrongUnderChastity a → unjust a) := Aquinas.MoralGoodness.accidentally_conjoined_species_can_diverge wrongUnderChastity unjust double other together separate

/-- II-II.154.1, arg. 3. The objection compares commitment by marriage with dedication to God. An analogical relation between a breach of each bond does not on its own place both under an identical literal title. -/
theorem the_objection_from_a_vow_compares_two_kinds_of_bond_whose_objects_remain_distinct
    {A X : Type}
    (bondTo : A → X)
    (marriage vow : A)
    (spouse god : X)
    (first : bondTo marriage = spouse)
    (second : bondTo vow = god)
    (distinct : spouse ≠ god) :
    bondTo marriage ≠ bondTo vow := fun h => distinct (first.symm.trans (h.trans second))

/-- II-II.154.1, arg. 4. The objection points to wrongdoing within an established marriage. A variation of circumstance is insufficient to distinguish kinds when the comparison retains the same formal object. The claim concerns the classification of this example. -/
theorem a_wrong_circumstance_within_marriage_does_not_by_itself_require_an_additional_species_in_an_object_based_division
    {A O K : Type}
    (object : A → O)
    (kind : A → K)
    (differs : A → A → Prop)
    (first second : A)
    (circumstances : differs first second)
    (same : object first = object second)
    (form : ∀ a b, object a = object b → kind a = kind b) :
    differs first second ∧ kind first = kind second := Aquinas.KindsAndObjectsOfSexualWrong.a_difference_in_circumstance_need_not_be_a_difference_in_moral_species object kind differs first second circumstances same form

/-- II-II.154.1, arg. 5. The objector treats Paul’s three labels as three coordinate species. A single textual list can contain a term for a circumstance as well as one for a species unless its terms are known to have one logical function. -/
theorem three_names_in_second_corinthians_do_not_automatically_denote_three_species_of_one_taxonomic_division
    {W : Type}
    (listed specificKind : W → Prop)
    (lexeme : W)
    (text : listed lexeme)
    (contextual : ¬ specificKind lexeme) :
    ¬ (∀ w, listed w → specificKind w) := fun h => contextual (h lexeme text)

/-- II-II.154.1, arg. 6. The argument applies the rule that a whole is not one of its coordinate species. Aquinas offers a broad gloss on the Pauline term. A general word taking two extensions cannot simply be substituted across the two contexts. -/
theorem a_list_in_galatians_contradicts_a_genus_species_account_only_if_the_disputed_word_has_its_strict_sense_in_both
    {G : Type}
    (broad narrow : G → Prop)
    (exampleCase : G)
    (facts : broad exampleCase ∧ ¬ narrow exampleCase) :
    ¬ (∀ g, broad g ↔ narrow g) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain broad narrow exampleCase facts

inductive HistoricalClass where
  | simpleFornication | adultery | incest | stuprum | raptus | againstNature
  deriving DecidableEq
inductive ClaimedGround where | generativeEnd | upbringing | kinshipHonor | marriageBond | paternalAuthority deriving DecidableEq

def ground : HistoricalClass → ClaimedGround
  | .simpleFornication => .upbringing
  | .adultery => .marriageBond
  | .incest => .kinshipHonor
  | .stuprum | .raptus => .paternalAuthority
  | .againstNature => .generativeEnd

theorem the_six_canonical_labels_have_five_principal_grounds_in_aquinass_explanation_with_a_further_distinction_in_the_guardianship_branch :
    (∀ g, ∃ c, ground c = g) ∧ HistoricalClass.stuprum ≠ .raptus ∧ ground .stuprum = ground .raptus := by
  refine ⟨?_, by decide, rfl⟩
  intro g
  cases g with
  | generativeEnd => exact ⟨.againstNature, rfl⟩
  | upbringing => exact ⟨.simpleFornication, rfl⟩
  | kinshipHonor => exact ⟨.incest, rfl⟩
  | marriageBond => exact ⟨.adultery, rfl⟩
  | paternalAuthority => exact ⟨.stuprum, rfl⟩

/-- II-II.154.1, ad 1. Aquinas identifies several ways an object can conflict with his measure of reason. If identity of species requires identity of formal ground, different grounds ensure a different species. This condition matters to his reply. -/
theorem a_difference_of_matter_can_be_relevant_when_it_changes_the_formal_ground_of_the_moral_classification
    {A R K : Type}
    (formalGround : A → R)
    (kind : A → K)
    (first second : A)
    (different : formalGround first ≠ formalGround second)
    (criterion : ∀ a b, kind a = kind b → formalGround a = formalGround b) :
    kind first ≠ kind second := Aquinas.MoralSinSpecies.a_circumstance_can_supply_a_new_motive formalGround kind first second different criterion

/-- II-II.154.1, ad 2. Aquinas expressly invokes I–II.18.7 for the possibility of concurrent descriptions and identifies the breach of an existing bond as the further ground of injustice. The counterinstance establishes that a general fault against chastity need not include that further injustice. -/
theorem a_chosen_act_can_be_judged_under_chastity_and_the_additional_injustice_of_breaching_an_existing_marital_bond
    {A : Type}
    (wrongUnderChastity unjust : A → Prop)
    (adultery other : A)
    (combined : wrongUnderChastity adultery ∧ unjust adultery)
    (otherCase : wrongUnderChastity other ∧ ¬ unjust other) :
    (∃ a, wrongUnderChastity a ∧ unjust a) ∧ ¬ (∀ a, wrongUnderChastity a → unjust a) := Aquinas.MoralGoodness.accidentally_conjoined_species_can_diverge wrongUnderChastity unjust adultery other combined otherCase

/-- II-II.154.1, ad 3. Aquinas appeals to a spiritual-marriage metaphor for a religious vow. Overlapping descriptions allow a wrong against the dedication to fall under sacrilege as well as the classification at issue. -/
theorem a_violation_of_a_religious_dedication_can_bear_a_second_description_as_sacrilege
    {A : Type}
    (breach violatesDedication sacrilegious : A → Prop)
    (act : A)
    (first : breach act)
    (dedication : violatesDedication act)
    (sacred : ∀ a, violatesDedication a → sacrilegious a) :
    ∃ a, breach a ∧ sacrilegious a := Aquinas.KindsAndObjectsOfSexualWrong.violation_of_a_religious_dedication_can_add_a_sacrilegious_aspect breach violatesDedication sacrilegious act first dedication sacred

/-- II-II.154.1, ad 4. The reply restricts its judgment to circumstances it treats as incidental to the object. The earlier general account of an act’s specification permits different circumstances with the same kind under that condition. -/
theorem where_the_formal_object_remains_fixed_a_change_of_other_circumstances_need_not_add_a_species
    {A O K : Type}
    (object : A → O)
    (kind : A → K)
    (differs : A → A → Prop)
    (first second : A)
    (circumstances : differs first second)
    (same : object first = object second)
    (form : ∀ a b, object a = object b → kind a = kind b) :
    differs first second ∧ kind first = kind second := Aquinas.KindsAndObjectsOfSexualWrong.a_difference_in_circumstance_need_not_be_a_difference_in_moral_species object kind differs first second circumstances same form

/-- II-II.154.1, ad 5. Aquinas gives two interpretations of impudicitia, assigning it to an existing category or to acts surrounding the principal act. Either reading avoids introducing a new independent species in his taxonomy. -/
theorem either_a_reduced_species_or_a_circumstantial_reading_can_explain_a_pauline_word_without_adding_an_independent_species
    {W : Type}
    (coveredByExisting circumstantial newSpecies : W → Prop)
    (word : W)
    (alternatives : coveredByExisting word ∨ circumstantial word)
    (speciesRule : ∀ w, coveredByExisting w → ¬ newSpecies w)
    (scope : ∀ w, circumstantial w → ¬ newSpecies w) :
    ¬ newSpecies word := alternatives.elim (speciesRule word) (scope word)

/-- II-II.154.1, ad 6. Aquinas reads Galatians as using luxuria for excess generally. This draws on the preceding distinction of an extended name from its special sense. -/
theorem the_glosss_broad_sense_of_superfluity_preserves_a_distinction_between_the_pauline_word_and_the_strict_genus
    {G : Type}
    (excess specific : G → Prop)
    (other : G)
    (differentUse : excess other ∧ ¬ specific other) :
    ¬ (∀ g, excess g ↔ specific g) := Aquinas.TheScopesOfANameAndTheDifferenceBetweenSensibleIntensityAndFaultDisputed.augustines_language_of_satiety_and_abundance_in_the_confessions_gives_a_broader_use_of_the_term excess specific other differentUse

end Aquinas.CanonsPaulineListsAndTheFormalGroundOfMoralDivisionDisputed
