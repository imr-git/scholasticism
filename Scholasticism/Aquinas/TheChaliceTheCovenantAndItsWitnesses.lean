import Scholasticism.Aquinas.TheSpeakerTheThanksgivingAndThePresentIndicative

namespace Aquinas.TheChaliceTheCovenantAndItsWitnesses

/-- III.78.3, arg. 1. The objector argues from the body named in the nominative to a similar nominative for the blood. The move depends upon requiring parallel grammatical expression for the distinct signs. -/
theorem requiring_parallel_nominatives_for_bread_and_wine_would_exclude_naming_the_chalice_as_the_container
    {W : Type}
    (bread wine : W)
    (nominativeGift fit : W → Prop)
    (first : nominativeGift bread)
    (second : ¬ nominativeGift wine)
    (parallelForm : ∀ w, fit w → (nominativeGift bread → nominativeGift w)) :
    ¬ fit wine := fun h => second (parallelForm _ h first)

/-- III.78.3, ad 1. The metonymy names the contents from their vessel. Matthew’s prayer for the cup to pass supplies a second reading in which the cup signifies the Passion. The interpretations have distinct mediating relations. -/
theorem the_chalice_can_refer_through_its_contents_to_drink_and_through_christs_own_metaphor_to_the_passion
    {V R : Type}
    (cup : V)
    (blood passion : R)
    (contains figures : V → R → Prop)
    (drink : R → Prop)
    (liquid : contains cup blood)
    (use : drink blood)
    (gospel : figures cup passion)
    (distinction : blood ≠ passion) :
    (∃ r, contains cup r ∧ drink r) ∧ (∃ s, figures cup s ∧ s ≠ blood) := ⟨⟨blood,liquid,use⟩,⟨passion,gospel,Ne.symm distinction⟩⟩

/-- III.78.3, arg. 2. The objection transfers the completeness of the shorter bread formula to a parallel clause about the blood. The determination distinguishes what the additional clauses signify. -/
theorem equal_power_in_the_two_consecrations_would_end_both_forms_after_the_shortest_clause_only_if_equal_power_fixed_their_verbal_extent
    {F : Type}
    (bread chalice : F)
    (samePower : F → F → Prop)
    (completeAtFirstClause : F → Prop)
    (powers : samePower bread chalice)
    (breadCase : completeAtFirstClause bread)
    (uniformity : ∀ x y, samePower x y → completeAtFirstClause x → completeAtFirstClause y) :
    completeAtFirstClause chalice := uniformity _ _ powers breadCase

/-- III.78.3, ad 2. Aquinas associates the separate consecration of the blood with the way death was suffered. In III.76.2 the blood and unbroken bones had already shown that bodily membership alone does not determine separate memorial significance. -/
theorem the_separate_sign_of_shed_blood_has_a_reason_to_express_the_effects_of_the_passion_that_the_bodys_role_as_subject_does_not_supply
    {P : Type}
    (blood bone : P)
    (member separated separateMemorial : P → Prop)
    (parts : member blood ∧ member bone)
    (passion : separated blood ∧ ¬ separated bone)
    (significance : ∀ p, separateMemorial p ↔ separated p) :
    (member blood ∧ member bone) ∧ separateMemorial blood ∧ ¬ separateMemorial bone := Aquinas.TheDirectGiftAndTheChangingRelationsOfBodyAndSoul.the_report_of_the_shed_blood_and_the_unbroken_bones_distinguishes_members_that_are_both_parts_of_the_body blood bone member separated separateMemorial parts passion significance

/-- III.78.3, arg. 3. Hebrews 8 quotes Jeremiah 31 on law in the mind. The objection reads interiority as incompatible with any exterior rite being referred to the new covenant. -/
theorem the_inward_law_of_jeremiah_would_exclude_a_visible_covenant_sign_if_interior_efficacy_excluded_every_exterior_presentation
    {R : Type}
    (sign : R)
    (outward refersToInwardCovenant : R → Prop)
    (visible : outward sign)
    (incompatibility : ∀ r, refersToInwardCovenant r → ¬ outward r) :
    ¬ refersToInwardCovenant sign := fun h => incompatibility _ h visible

/-- III.78.3, ad 3. Exodus 24 supplies blood at the earlier dedication. Hebrews 9 joins the mediator’s death with the promised inheritance. The visible exhibition and the interior benefit can therefore be connected at different stages. -/
theorem the_same_inheritance_can_be_figured_in_an_earlier_dedication_and_exhibited_through_the_mediators_death_in_the_new_covenant
    {E G : Type}
    (old newCovenant : E)
    (inheritance : G)
    (figures exhibits : E → G → Prop)
    (deathOfMediator inwardGift : E → Prop)
    (exodus : figures old inheritance)
    (hebrews : deathOfMediator newCovenant)
    (testament : ∀ e, deathOfMediator e → exhibits e inheritance)
    (justification : ∀ e, exhibits e inheritance → inwardGift e) :
    figures old inheritance ∧ exhibits newCovenant inheritance ∧ inwardGift newCovenant := by
  have fulfilled := testament _ hebrews
  exact ⟨exodus,fulfilled,justification _ fulfilled⟩

/-- III.78.3, arg. 4. The objection takes newness as having recently begun and eternity as ruling out a beginning of the very same thing under the same respect. -/
theorem new_and_eternal_contradict_one_another_if_both_are_predicated_of_the_same_temporal_beginning
    {E : Type}
    (covenant : E)
    (newKind eternal begins : E → Prop)
    (newness : ∀ e, newKind e → begins e)
    (perpetuity : ∀ e, eternal e → ¬ begins e) :
    ¬ (newKind covenant ∧ eternal covenant) := fun h => perpetuity _ h.2 (newness _ h.1)

/-- III.78.3, ad 4. Aquinas distinguishes the temporal exhibition, eternal preordination, the eternal inheritance, and the eternal person of Christ. The first and third already suffice to answer the contradiction. -/
theorem a_new_exhibition_and_an_eternal_inheritance_can_belong_to_the_same_covenant_in_different_respects
    {C R : Type}
    (covenant : C)
    (exhibition inheritance : R)
    (begins : C → R → Prop)
    (recent : begins covenant exhibition)
    (perpetual : ¬ begins covenant inheritance) :
    exhibition ≠ inheritance ∧ (∃ r, begins covenant r) ∧ (∃ r, ¬ begins covenant r) := ⟨fun h => perpetual (h ▸ recent),⟨exhibition,recent⟩,⟨inheritance,perpetual⟩⟩

/-- III.78.3, arg. 5. The appeal to Isaiah 57 relies on taking mystery to imply that the presence is only figurative. The reply distinguishes concealment from unreality. -/
theorem a_label_that_necessarily_implied_unreality_would_be_excluded_by_the_rule_against_stumbling_blocks
    {W : Type}
    (mystery : W)
    (impliesUnreality fitting : W → Prop)
    (risk : impliesUnreality mystery)
    (norm : ∀ w, impliesUnreality w → ¬ fitting w) :
    ¬ fitting mystery := norm _ risk

/-- III.78.3, ad 5. Aquinas treats mystery as hiddenness here. In his reading the blood is really present in a hidden mode, and the Passion was prefigured under an earlier covering. -/
theorem concealment_of_a_real_object_supplies_a_counterexample_to_the_inference_from_mystery_to_unreality
    {E : Type}
    (gift : E)
    (hidden real : E → Prop)
    (hiddenMode : hidden gift)
    (presence : real gift) :
    (hidden gift ∧ real gift) ∧ ¬ (∀ e, hidden e → ¬ real e) := ⟨⟨hiddenMode,presence⟩,fun h => h _ hiddenMode presence⟩

/-- III.78.3, arg. 6. The objection proposes charity instead because baptism is already designated the sacrament of faith. This requires an exclusivity of references to faith. -/
theorem reserving_faith_language_to_baptism_requires_exclusive_sacramental_naming
    {R : Type}
    (baptism eucharist : R)
    (calledOfFaith : R → Prop)
    (first : calledOfFaith baptism)
    (distinctRites : baptism ≠ eucharist)
    (exclusive : ∀ x y, calledOfFaith x → calledOfFaith y → x = y) :
    ¬ calledOfFaith eucharist := fun h => distinctRites (exclusive _ _ first h)

/-- III.78.3, ad 6. For Aquinas baptism professes faith while the eucharistic blood is an object admitted by faith. Charity can still be both signified and effected by the Eucharist. -/
theorem faith_as_profession_and_faith_as_the_way_an_object_is_believed_have_distinct_relations_to_the_rites
    {R : Type}
    (baptism eucharist : R)
    (professesFaith objectOfFaith signifiesCharity effectsCharity : R → Prop)
    (profession : professesFaith baptism)
    (object : objectOfFaith eucharist)
    (charitable : signifiesCharity eucharist ∧ effectsCharity eucharist) :
    (∃ r, professesFaith r) ∧ (∃ r, objectOfFaith r ∧ signifiesCharity r ∧ effectsCharity r) := ⟨⟨baptism,profession⟩,⟨eucharist,object,charitable⟩⟩

/-- III.78.3, arg. 7. First Corinthians 11 refers to both eating and drinking in announcing one death. The objection treats their common memorial object as fixing the explicit description of its effects in each form. -/
theorem equal_memorial_reference_would_require_equal_wording_if_the_common_referent_fixed_all_significant_features
    {S E : Type}
    (bread blood : S)
    (referent : S → E)
    (namesEffects : S → Prop)
    (same : referent bread = referent blood)
    (equalWording : ∀ x y, referent x = referent y → (namesEffects x ↔ namesEffects y)) :
    namesEffects bread ↔ namesEffects blood := equalWording _ _ same

/-- III.78.3, ad 7. The same Passion can be the referent of either sign while blood separately offered represents the separation more distinctly. The difference in explicit mention therefore need not imply two objects of remembrance. -/
theorem sharing_a_memorial_referent_need_not_give_the_two_signs_the_same_expressiveness_of_the_separation_at_death
    {S E : Type}
    (bread chalice : S)
    (referent : S → E)
    (explicitlyFiguresSeparation : S → Prop)
    (common : referent bread = referent chalice)
    (difference : ¬ explicitlyFiguresSeparation bread ∧ explicitlyFiguresSeparation chalice) :
    referent bread = referent chalice ∧ ¬ (∀ x y, referent x = referent y → (explicitlyFiguresSeparation x ↔ explicitlyFiguresSeparation y)) := ⟨common,fun h => difference.1 ((h _ _ common).2 difference.2)⟩

/-- III.78.3, arg. 8. The objector opposes sufficiency for all and efficacy in many, treating the addressed group as adding no new beneficiary beyond the many. The inference concerns extension of the words, whereas the reply also accounts for their address. -/
theorem the_sufficiency_and_actual_efficacy_division_would_make_for_you_redundant_only_if_the_words_merely_enumerated_the_total_number_benefited
    {P : Type}
    (addressed many : P → Prop)
    (inclusion : ∀ p, addressed p → many p) :
    ∀ p, (addressed p ∨ many p) ↔ many p := fun p => ⟨fun h => h.elim (inclusion p) id,Or.inr⟩

/-- III.78.3, ad 8. Aquinas offers two readings of the distinction, Jews and Gentiles, or present communicants and others for whom the offering is made. The witness models the second extension without claiming that all beneficiaries actually communicate. -/
theorem persons_for_whom_the_rite_is_offered_can_include_a_person_other_than_those_now_receiving
    {P : Type}
    (recipient absent : P)
    (receives offeredFor : P → Prop)
    (communion : receives recipient)
    (included : offeredFor recipient)
    (otherPerson : offeredFor absent ∧ ¬ receives absent) :
    (∃ p, receives p ∧ offeredFor p) ∧ ¬ (∀ p, offeredFor p → receives p) := ⟨⟨recipient,communion,included⟩,fun h => otherPerson.2 (h _ otherPerson.1)⟩

/-- III.78.3, arg. 9. The objection requires an entire formula to be reported together by one evangelist. Separate scriptural witnesses and tradition are central to the reply. -/
theorem failure_to_find_a_single_complete_evangelical_transcript_would_exclude_institution_only_on_a_single_witness_requirement
    {W : Type}
    (completeWitness : W → Prop)
    (instituted : Prop)
    (silence : ¬ (∃ w, completeWitness w))
    (requirement : instituted → ∃ w, completeWitness w) :
    ¬ instituted := fun h => silence (requirement h)

/-- III.78.3, ad 9. Aquinas locates the cup in Luke and Paul, the remission clause in Matthew, and eternal and mystery of faith in a dominical tradition transmitted through the apostles. Two distinguishable witnesses can cover every clause without either containing the whole. -/
theorem coverage_of_the_formula_by_scripture_and_tradition_does_not_require_one_gospel_containing_all_its_words
    {C W : Type}
    (first second : W)
    (a b : C)
    (supports : W → C → Prop)
    (cover : ∀ c, supports first c ∨ supports second c)
    (missingFirst : ¬ supports first a)
    (missingSecond : ¬ supports second b) :
    (∀ c, ∃ w, supports w c) ∧ ¬ (∀ c, supports first c) ∧ ¬ (∀ c, supports second c) := ⟨fun c => (cover c).elim (fun h => ⟨first,h⟩) (fun h => ⟨second,h⟩),fun h => missingFirst (h a),fun h => missingSecond (h b)⟩

/-- III.78.3, s. c.. The counterauthority is the Church’s use of this text as instructed by the apostles. The inference presupposes the authority attributed to that instruction. -/
theorem the_churchs_received_liturgical_use_supports_the_formula_given_the_articles_premise_of_apostolic_instruction
    {F : Type}
    (formula : F)
    (used taughtByApostles fitting : F → Prop)
    (usage : used formula)
    (teaching : taughtByApostles formula)
    (warrant : ∀ f, used f → taughtByApostles f → fitting f) :
    fitting formula := warrant _ usage teaching

/-- III.78.3, co.. Aquinas judges the qualifiers naming the inheritance, grace through faith and remission to determine the predicate within the liturgical sentence. He assigns the direction for subsequent repetition to the use of the sign. Luke’s placement of the covenant clause inside the statement supplies textual evidence. -/
theorem the_clauses_in_the_chalice_formula_specify_the_poured_blood_by_its_benefits_while_the_repetition_instruction_concerns_subsequent_use
    {C : Type}
    (covenant remission repetition : C)
    (qualifiesBlood ordersUse integral : C → Prop)
    (qualifiers : qualifiesBlood covenant ∧ qualifiesBlood remission)
    (direction : ordersUse repetition)
    (constituent : ∀ c, qualifiesBlood c → integral c)
    (laterUse : ∀ c, ordersUse c → ¬ integral c) :
    (integral covenant ∧ integral remission) ∧ ¬ integral repetition ∧ covenant ≠ repetition := by
  have included := constituent _ qualifiers.1
  have excluded := laterUse _ direction
  exact ⟨⟨included,constituent _ qualifiers.2⟩,excluded,fun h => excluded (h ▸ included)⟩

end Aquinas.TheChaliceTheCovenantAndItsWitnesses
