import Scholasticism.Lombard.BaptismalMinistryAndConfirmationArguments
import Scholasticism.Aquinas.SignsOfSanctificationAndTheOrderOfTheirObjects

namespace Aquinas.InstitutionWordsAndTheIntegrityOfTheSacramentalSign

/-- III.60.5, arg. 1. Scripture can use stone, lion and sun for divine realities. Two distinct signs of the same object rule out a unique sign simply by natural reference. The objection must then transfer free choice to an instituted rite. -/
theorem the_plurality_of_scriptural_metaphors_shows_that_a_common_referent_need_not_select_one_sensible_sign
    {S O : Type}
    (stone lion : S)
    (god : O)
    (signifies : S → O → Prop)
    (first : signifies stone god)
    (second : signifies lion god)
    (difference : stone ≠ lion) :
    ¬ (∀ x y, signifies x god → signifies y god → x = y) := fun only => difference (only _ _ first second)

/-- III.60.5, ad 1. Aquinas assigns the choice to the one giving the sign. Several metaphors in Scripture or several potentially intelligible materials do not authorize the recipient to replace the sign actually instituted. -/
theorem a_speaker_can_determine_one_sign_from_several_capable_of_signifying_the_same_thing
    {S : Type}
    (water other : S)
    (capable instituted : S → Prop)
    (shared : capable water ∧ capable other)
    (designated : instituted water)
    (limit : ¬ instituted other) :
    (∃ s, capable s ∧ instituted s) ∧ ¬ (∀ s, capable s → instituted s) := ⟨⟨water,shared.1,designated⟩,fun all => limit (all _ shared.2)⟩

/-- III.60.5, arg. 2. The objection takes the availability of equivalent material in healing as a precedent for spiritual medicine. The inferred permission requires transferring the criterion for substitution. -/
theorem replacement_in_a_bodily_remedy_would_license_replacement_in_a_sacrament_only_if_the_relevant_powers_corresponded
    {S : Type}
    (substitute : S)
    (acceptedMedicine acceptedRite : S → Prop)
    (medical : acceptedMedicine substitute)
    (transfer : ∀ s, acceptedMedicine s → acceptedRite s) :
    acceptedRite substitute := transfer _ medical

/-- III.60.5, ad 2. Aquinas distinguishes medicines operating through their natural powers from the determination of sacramental matter by institution. Different selections despite equal natural power defeat a transfer based only on that equality. -/
theorem an_equal_natural_capacity_does_not_confer_an_equal_instituted_office
    {S N : Type}
    (water other : S)
    (capacity : S → N)
    (instituted : S → Prop)
    (sameNatural : capacity water = capacity other)
    (chosen : instituted water)
    (absent : ¬ instituted other) :
    ¬ (∀ a b, capacity a = capacity b → (instituted a ↔ instituted b)) := fun transfer => absent ((transfer _ _ sameNatural).mp chosen)

/-- III.60.5, arg. 3. The objection uses Jacob’s vow in Genesis 28. Its conclusion depends on making the lack of an external prescription at that stage a requirement for every later order. -/
theorem an_earlier_offering_determined_by_vow_would_settle_later_matter_only_if_the_order_of_worship_never_changed
    {T : Type}
    (jacob newLaw : T)
    (externallyFixed : T → Prop)
    (genesis : ¬ externallyFixed jacob)
    (uniform : externallyFixed newLaw → externallyFixed jacob) :
    ¬ externallyFixed newLaw := fun h => genesis (uniform h)

/-- III.60.5, ad 3. Aquinas invokes Augustine on signs suited to different times. He gives the darkening of natural law and clearer signification of Christ’s grace as reasons for an outward determination. The two states consequently cannot be treated as uniform in the relevant respect. -/
theorem the_transition_from_interior_direction_to_an_express_law_can_change_the_mode_of_determining_rites
    {T : Type}
    (old newer : T)
    (outwardLaw : T → Prop)
    (earlier : ¬ outwardLaw old)
    (later : outwardLaw newer) :
    old ≠ newer ∧ ¬ (∀ a b, outwardLaw a ↔ outwardLaw b) := ⟨fun same => earlier (same ▸ later),fun all => earlier ((all _ _).mpr later)⟩

/-- III.60.5, s. c.. John 3:5 supplies water as a determinate sensible element in the passage about rebirth. The counterauthority establishes this particular matter for the example Aquinas uses. -/
theorem water_is_named_in_johns_description_of_rebirth_in_the_spirit
    {E : Type}
    (water : E)
    (namedAsMatter sensible : E → Prop)
    (john : namedAsMatter water)
    (element : sensible water) :
    ∃ e, sensible e ∧ namedAsMatter e := ⟨water,element,john⟩

/-- III.60.6, arg. 1. Augustine’s analogy names bodily rites visible words. The objection infers redundancy from that title by assuming that the material alone supplies all the determination which speech can add. -/
theorem calling_a_bodily_sign_a_visible_word_would_make_spoken_words_redundant_if_the_material_alone_already_determined_the_sense
    {R : Type}
    (washing : R)
    (visibleWord needsSpecification : R → Prop)
    (augustine : visibleWord washing)
    (fullSense : ∀ r, visibleWord r → ¬ needsSpecification r) :
    ¬ needsSpecification washing := fullSense _ augustine

/-- III.60.6, ad 1. The reply distinguishes participating in signification from supplying the principal determination. Water can suggest either cooling or cleansing. The words select cleansing, so the addition has a specific semantic role. -/
theorem the_sensible_sign_of_water_can_leave_open_what_the_words_determine_about_its_use
    {S O : Type}
    (water : S)
    (cleansing cooling : O)
    (suggests specifies : S → O → Prop)
    (wash : suggests water cleansing)
    (cool : suggests water cooling)
    (speech : specifies water cleansing)
    (difference : cleansing ≠ cooling) :
    (∃ a b, suggests water a ∧ suggests water b ∧ a ≠ b) ∧ specifies water cleansing := Aquinas.Tertia.words_can_specify_one_of_several_possible_meanings_of_one_material_sign S O water cleansing cooling suggests specifies wash cool speech difference

/-- III.60.6, arg. 2. The objection identifies natural origin and rational institution as different genera. It rules out the unity of a rite only if its terms must already belong to a common natural genus. -/
theorem the_natural_difference_between_physical_things_and_conventional_words_excludes_unity_only_under_a_one_genus_condition
    {S G : Type}
    (water speech : S)
    (genusOf : S → G)
    (combine : S → S → Prop)
    (differentOrigins : genusOf water ≠ genusOf speech)
    (requirement : ∀ a b, combine a b → genusOf a = genusOf b) :
    ¬ combine water speech := fun h => differentOrigins (requirement _ _ h)

/-- III.60.6, ad 2. Aquinas compares words and sensible action with form and matter. One office of signifying can unite washing and words without assigning water and speech a common natural origin. Anointing also counts as a sensible act. -/
theorem two_naturally_different_terms_can_form_a_single_signifying_act_when_speech_determines_the_material_action
    {E N S : Type}
    (act word : E)
    (naturalKind : E → N)
    (signifyingOffice : E → S)
    (material : naturalKind act ≠ naturalKind word)
    (commonRole : signifyingOffice act = signifyingOffice word) :
    signifyingOffice act = signifyingOffice word ∧ ¬ (∀ a b, signifyingOffice a = signifyingOffice b → naturalKind a = naturalKind b) := ⟨commonRole,fun all => material (all _ _ commonRole)⟩

/-- III.60.6, arg. 3. The objection treats the Old Law as lacking an obligatory formula and infers the same restriction for the new sacraments. It needs an invariant form across the change of dispensation. -/
theorem succession_to_older_rites_would_transfer_the_absence_of_a_prescribed_form_only_if_successors_had_identical_requirements
    {R : Type}
    (old newer : R)
    (fixedWords : R → Prop)
    (premise : ¬ fixedWords old)
    (preservation : fixedWords newer → fixedWords old) :
    ¬ fixedWords newer := fun h => premise (preservation h)

/-- III.60.6, ad 3. Aquinas distinguishes different degrees of explicitness in the two dispensations. Numbers 6 gives words to the priests and Deuteronomy 26 to those bringing their acknowledgment. Both defeat the broader inference that the earlier worship contained no prescribed speech. -/
theorem the_blessing_in_numbers_and_profession_in_deuteronomy_show_verbal_worship_in_the_older_law
    {R : Type}
    (blessing profession : R)
    (earlier usesWords : R → Prop)
    (numbers : earlier blessing ∧ usesWords blessing)
    (deuteronomy : earlier profession ∧ usesWords profession)
    (two : blessing ≠ profession) :
    (∃ x y, x ≠ y ∧ earlier x ∧ usesWords x ∧ earlier y ∧ usesWords y) ∧ ¬ (∀ r, earlier r → ¬ usesWords r) := ⟨⟨blessing,profession,two,numbers.1,numbers.2,deuteronomy⟩,fun all => all _ numbers.1 numbers.2⟩

/-- III.60.6, s. c.. Ephesians 5 and Augustine’s Tractate 80 join water and word. Lombard IV.3 c.1 quotes Augustine’s same passage. His comparison of two washings in the same water distinguishes the instituted sacramental use by the added word. -/
theorem the_same_baptismal_water_with_and_without_the_word_does_not_have_the_same_sacramental_use
    {C W : Type}
    (spoken silent : C)
    (water : C → W)
    (washed words sacrament : C → Prop)
    (same : water spoken = water silent)
    (both : washed spoken ∧ washed silent)
    (distinction : words spoken ∧ ¬ words silent)
    (rite : ∀ x, sacrament x ↔ washed x ∧ words x) :
    sacrament spoken ∧ ¬ sacrament silent := (Lombard.the_same_water_can_be_used_in_a_sacramental_washing_and_in_one_without_the_prescribed_words spoken silent water washed words sacrament same both distinction rite).1

/-- III.60.7, arg. 1. Aristotle’s observation about different spoken sounds and the common end together distinguish sameness of sound from sameness of end. The objection presupposes that determinacy of form requires the former. -/
theorem speech_sounds_differ_between_languages_even_where_the_salvation_sought_is_one
    {U S G : Type}
    (latin greek : U)
    (sound : U → S)
    (sought : U → G)
    (languages : sound latin ≠ sound greek)
    (salvation : sought latin = sought greek) :
    ¬ (∀ a b, sought a = sought b → sound a = sound b) := fun all => languages (all _ _ salvation)

/-- III.60.7, ad 1. Aquinas follows Augustine’s distinction between sound and the word believed. If two formulae express the required content, an account which takes that content as form can recognize both without requiring phonetic identity. -/
theorem translated_words_can_preserve_the_same_believed_sense_despite_different_sounds
    {U S M : Type}
    (a b : U)
    (sound : U → S)
    (meaning : U → M)
    (required : M)
    (acceptable : U → Prop)
    (first : meaning a = required)
    (second : meaning b = required)
    (different : sound a ≠ sound b)
    (standard : ∀ u, meaning u = required → acceptable u) :
    (acceptable a ∧ acceptable b) ∧ ¬ (∀ x y, acceptable x → acceptable y → sound x = sound y) := ⟨⟨standard _ first,standard _ second⟩,fun all => different (all _ _ (standard _ first) (standard _ second))⟩

/-- III.60.7, arg. 2. Several words can signify the same thing. This excludes a uniqueness rule about sheer meaning but leaves open the further question whether a conventional form is appointed. -/
theorem synonymy_rules_out_uniqueness_of_the_sound_that_can_signify_a_given_meaning
    {U M : Type}
    (a b : U)
    (meaning : U → M)
    (different : a ≠ b)
    (synonyms : meaning a = meaning b) :
    ¬ (∀ x y, meaning x = meaning y → x = y) := fun unique => different (unique _ _ synonyms)

/-- III.60.7, ad 2. Aquinas recommends the principal common expression, comparing the common use of water for washing. The choice presupposes a criterion beyond the semantic possibility of a synonym. -/
theorem the_ordinary_word_in_a_language_can_be_selected_from_several_words_with_the_same_meaning
    {U M : Type}
    (ordinary unusual : U)
    (meaning : U → M)
    (common : U → Prop)
    (same : meaning ordinary = meaning unusual)
    (usage : common ordinary)
    (uncommon : ¬ common unusual) :
    meaning ordinary = meaning unusual ∧ ¬ (∀ x y, meaning x = meaning y → (common x ↔ common y)) := ⟨same,fun all => uncommon ((all _ _ same).mp usage)⟩

/-- III.60.7, arg. 3. The objection invokes imperfect pronunciation, including stammering. An acknowledged valid rite with imperfect speech refutes a rule making all such cases defective in substance. -/
theorem a_verbal_fault_in_an_acknowledged_rite_precludes_treating_every_imperfect_pronunciation_as_invalidating
    {R : Type}
    (caseGiven : R)
    (imperfect valid : R → Prop)
    (instanceOf : imperfect caseGiven)
    (accepted : valid caseGiven) :
    ¬ (∀ r, imperfect r → ¬ valid r) := fun all => all _ instanceOf accepted

/-- III.60.7, ad 3. Aquinas distinguishes a deliberate alteration and a slip and then tests whether the sense survives. Lombard IV.6 c.4 reports Zachary’s decision about a priest unfamiliar with Latin. That particular decision supplies a counterexample to requiring repetition on grammatical defect alone. Aquinas makes the size and semantic effect of the change decisive. -/
theorem a_grammatical_fault_preserving_the_intended_sense_does_not_itself_establish_a_need_to_repeat_baptism
    {R : Type}
    (priestCase : R)
    (defective intendsChurch repeatNeeded : R → Prop)
    (wording : defective priestCase)
    (intention : intendsChurch priestCase)
    (ruling : ¬ repeatNeeded priestCase) :
    (∃ r, defective r ∧ intendsChurch r) ∧ ¬ (∀ r, defective r → repeatNeeded r) := Lombard.an_ignorant_grammatical_error_does_not_itself_require_rebaptism priestCase defective intendsChurch repeatNeeded wording intention ruling

/-- III.60.7, s. c.. Matthew 26 records speech over the bread, while Matthew 28 gives the baptismal commission. The two examples together give specific forms for two distinct rites. -/
theorem the_two_matthean_passages_supply_definite_words_for_distinct_sacramental_actions
    {R : Type}
    (eucharist baptism : R)
    (hasWords : R → Prop)
    (matthew26 : hasWords eucharist)
    (matthew28 : hasWords baptism)
    (distinct : eucharist ≠ baptism) :
    ∃ r s, r ≠ s ∧ hasWords r ∧ hasWords s := ⟨eucharist,baptism,distinct,matthew26,matthew28⟩

/-- III.60.8, arg. 1. Deuteronomy and Revelation prohibit adding or taking away. Extending their rule from an integrity of received text to every change of words in a rite presupposes that the two integrity conditions are identical. -/
theorem the_prohibition_of_adding_to_scripture_would_exclude_every_change_to_a_formula_under_a_strict_transfer_of_the_textual_rule
    {U : Type}
    (expression : U)
    (adds prohibited : U → Prop)
    (alteration : adds expression)
    (transfer : ∀ u, adds u → prohibited u) :
    prohibited expression := transfer _ alteration

/-- III.60.8, ad 1. Aquinas permits expository additions while excluding a claim that such words belong to the integrity of Scripture. Similarly, newly claiming that a nonessential phrase is necessary misrepresents the sacramental form. -/
theorem an_explanatory_addition_and_a_false_claim_that_it_belongs_to_the_received_text_are_distinct
    {U : Type}
    (explanation : U)
    (expounds original : U → Prop)
    (doctor : expounds explanation)
    (added : ¬ original explanation) :
    ¬ (∀ u, expounds u → original u) := fun all => added (all _ doctor)

/-- III.60.8, arg. 2. The objection borrows the example of number from Metaphysics VIII. For the analogy to hold, the number of spoken terms would have to be invariant in all formulae of a species. -/
theorem a_change_in_word_count_would_change_sacramental_species_if_species_were_fixed_by_number_of_words
    {U : Type}
    (short longer : U)
    (wordCount : U → Nat)
    (sameSpecies : U → U → Prop)
    (change : wordCount short ≠ wordCount longer)
    (numberRule : ∀ x y, sameSpecies x y → wordCount x = wordCount y) :
    ¬ sameSpecies short longer := fun h => change (numberRule _ _ h)

/-- III.60.8, ad 2. The reply treats content as formal. The positive preservation rule handles a verbal variant with the same sense. The argument of III.60.7 excludes sameness in a variation losing that sense. Both require the specified semantic account of the rite. -/
theorem where_signified_meaning_determines_the_form_a_semantic_change_can_matter_even_when_a_merely_verbal_change_does_not
    {U M : Type}
    (base gloss altered : U)
    (meaning : U → M)
    (sameSpecies : U → U → Prop)
    (incidental : meaning base = meaning gloss)
    (change : meaning base ≠ meaning altered)
    (adequate : ∀ x y, meaning x = meaning y → sameSpecies x y)
    (necessary : ∀ x y, sameSpecies x y → meaning x = meaning y) :
    sameSpecies base gloss ∧ ¬ sameSpecies base altered := ⟨adequate _ _ incidental,Aquinas.Tertia.if_words_determine_the_species_a_change_of_that_determination_changes_the_rite U M base altered meaning sameSpecies change necessary⟩

/-- III.60.8, arg. 3. The objection compares fixed word count with fixed order and continuity. An indiscriminate permission for variants would apply to a rearrangement even where the meaning is lost. -/
theorem licensing_any_verbal_variation_would_license_even_a_change_of_order_destroying_the_meaning
    {U : Type}
    (disrupted : U)
    (varies allowed : U → Prop)
    (reordered : varies disrupted)
    (blanket : ∀ u, varies u → allowed u) :
    allowed disrupted := blanket _ reordered

/-- III.60.8, ad 3. Aquinas evaluates pauses and changes of word order by whether they preserve a connected meaning and intention. On the article’s paired tests, a short pause preserving both can be permissible where an interruption destroying the meaning cannot. -/
theorem the_semantic_and_intentional_tests_distinguish_a_small_pause_from_an_interruption_destroying_the_utterance
    {U : Type}
    (small broken : U)
    (preserves intends allowed : U → Prop)
    (brief : preserves small ∧ intends small)
    (major : ¬ preserves broken)
    (sufficient : ∀ u, preserves u → intends u → allowed u)
    (necessary : ∀ u, allowed u → preserves u) :
    allowed small ∧ ¬ allowed broken := Aquinas.Tertia.a_verbal_change_preserving_intended_meaning_differs_from_a_substantial_change U small broken preserves intends allowed brief major sufficient necessary

/-- III.60.8, s. c.. Aquinas adduces Latin first-person speech and the Greek passive expression. On his stipulation of the validity of both, exact identity of wording is no necessary condition for two true instances of baptism. -/
theorem the_latin_and_greek_baptismal_expressions_supply_distinct_formulations_of_an_accepted_rite
    {R U : Type}
    (latin greek : R)
    (formOf : R → U)
    (valid : R → Prop)
    (west : valid latin)
    (east : valid greek)
    (phrasing : formOf latin ≠ formOf greek) :
    ¬ (∀ x y, valid x → valid y → formOf x = formOf y) := fun all => phrasing (all _ _ west east)

end Aquinas.InstitutionWordsAndTheIntegrityOfTheSacramentalSign
