import Scholasticism.Aquinas.ThePromisedSpiritAndTheConsecrationOfChrism

namespace Aquinas.TheMeaningOfTheFormAndTheOrderOfTheTwoCharacters

/-- III.72.4, arg. 1. The absence of a report that Christ or the apostles used the words would disqualify them under a requirement that all fitting forms appear explicitly in the written sources. -/
theorem silence_about_the_words_would_exclude_their_use_only_given_a_written_record_of_every_received_form
    {F : Type}
    (words : F)
    (fit used recorded : F → Prop)
    (silence : ¬ recorded words)
    (received : ∀ w, fit w → used w)
    (exhaustive : ∀ w, used w → recorded w) :
    ¬ fit words := fun h => silence (exhaustive _ (received _ h))

/-- III.72.4, ad 1. Aquinas invokes 1 Corinthians 11:34 in an argument about the possibility of unwritten transmission. III.64.2 distinguishes such a transmission from a later solemnity. The verse does not itself give the words of confirmation. -/
theorem pauls_deferral_to_a_personal_visit_leaves_room_for_an_unwritten_apostolic_prescription
    {F : Type}
    (formula solemnity : F)
    (essential traditional written : F → Prop)
    (practice : essential formula ∧ traditional formula)
    (silence : ¬ written formula)
    (distinction : ¬ essential solemnity) :
    (traditional formula ∧ formula ≠ solemnity) ∧ ¬ (∀ r, essential r → written r) := Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower.oral_apostolic_transmission_and_later_solemnities_answer_distinct_parts_of_the_scriptural_objection formula solemnity essential traditional written practice silence distinction

/-- III.72.4, arg. 2. The objector infers unity of wording from the unity of a sacrament by form. The differently worded salutis and sanctificationis expose what follows from treating wording itself as individuating. -/
theorem requiring_the_form_to_have_unique_wording_makes_the_two_reported_formulas_incompatible_as_admissible_forms
    {F : Type}
    (salvation sanctification : F)
    (admitted : F → Prop)
    (variant : salvation ≠ sanctification)
    (one : ∀ x y, admitted x → admitted y → x = y) :
    ¬ (admitted salvation ∧ admitted sanctification) := fun h => variant (one _ _ h.1 h.2)

/-- III.72.4, ad 2. Aquinas takes holiness as the cause of salvation and so accepts both wordings. Lombard’s rubric fixes the episcopal act and verbal form. Applied to the stated semantic equivalence, it permits two verbal expressions satisfying the same criterion. -/
theorem holiness_named_as_the_cause_and_salvation_named_as_its_effect_can_express_the_same_sacramental_sense
    {W S : Type}
    (salvation sanctification : W)
    (intended : S)
    (means : W → S)
    (fits : W → Prop)
    (variant : salvation ≠ sanctification)
    (effectName : means salvation = intended)
    (causeName : means sanctification = intended)
    (criterion : ∀ w, fits w ↔ means w = intended) :
    (fits salvation ∧ fits sanctification) ∧ ¬ (∃ only, ∀ w, fits w → w = only) := Lombard.the_rubric_identifies_the_spoken_form_without_deciding_between_two_wordings_of_the_same_signification salvation sanctification intended means fits variant effectName causeName criterion

/-- III.72.4, arg. 3. The objection compares the baptismal form’s omission of an explicit reference to the cross with its presence here. That difference rules out fitness only if fitness requires the two rites to express the same features. -/
theorem the_analogy_to_baptism_excludes_an_explicit_sign_only_if_perfecting_requires_identical_verbal_content
    {F : Type}
    (washing sealing : F)
    (namesCross appropriate : F → Prop)
    (washingWords : ¬ namesCross washing)
    (sealingWords : namesCross sealing)
    (strictLikeness : ∀ f, appropriate f → namesCross f → namesCross washing) :
    ¬ appropriate sealing := fun h => washingWords (strictLikeness _ h sealingWords)

/-- III.72.4, ad 3. Aquinas gives distinct answers for the exterior sign, the signification of washing and the personal pronoun. This inference treats the last one. A grammatical verb can identify its speaker as agent independently of a separately voiced ego. -/
theorem a_first_person_verb_can_indicate_the_minister_despite_omission_of_the_separate_pronoun
    {F : Type}
    (formula : F)
    (firstPerson identifies saysEgo : F → Prop)
    (verb : firstPerson formula)
    (inflection : ∀ f, firstPerson f → identifies f)
    (omission : ¬ saysEgo formula) :
    identifies formula ∧ ¬ (∀ f, identifies f → saysEgo f) := ⟨inflection _ verb,fun h => omission (h _ (inflection _ verb))⟩

/-- III.72.4, s. c.. The common practice warrants a positive instance under the authority to which the counterargument appeals. Uniqueness of all legitimate wording would be a further conclusion. -/
theorem the_churchs_common_use_warrants_the_historical_form_under_the_authority_invoked_in_the_counterargument
    {F : Type}
    (words : F)
    (customary warranted : F → Prop)
    (practice : customary words)
    (authority : ∀ f, customary f → warranted f) :
    ∃ f, customary f ∧ warranted f := ⟨words,practice,authority _ practice⟩

/-- III.72.5, arg. 1. The objection notes that spiritual struggle belongs to all the faithful and baptism already distinguishes the faithful. A purported mark equivalent only to that common duty would distinguish neither of two believers. -/
theorem a_universal_vocation_cannot_itself_distinguish_one_group_of_the_faithful_from_another
    {P : Type}
    (newlyBaptized mature : P)
    (faithful commonDuty marked : P → Prop)
    (believers : faithful newlyBaptized ∧ faithful mature)
    (vocation : ∀ p, faithful p → commonDuty p)
    (reading : ∀ p, marked p ↔ commonDuty p) :
    marked newlyBaptized ∧ marked mature := ⟨(reading _).2 (vocation _ believers.1),(reading _).2 (vocation _ believers.2)⟩

/-- III.72.5, ad 1. Aquinas distinguishes an inward obligation shared by believers from a public confession in the face of opposition. The contrast is with the newly born within the community of faith, not with unbelievers. -/
theorem the_public_profession_asked_of_a_mature_believer_can_distinguish_two_believers_sharing_the_same_inward_duty
    {P : Type}
    (mature infant : P)
    (faithful inwardDuty publicOffice : P → Prop)
    (believers : faithful mature ∧ faithful infant)
    (inward : ∀ p, faithful p → inwardDuty p)
    (distinction : publicOffice mature ∧ ¬ publicOffice infant) :
    (inwardDuty mature ∧ inwardDuty infant) ∧ ¬ (∀ p, inwardDuty p → publicOffice p) := ⟨⟨inward _ believers.1,inward _ believers.2⟩,fun h => distinction.2 (h _ (inward _ believers.2))⟩

/-- III.72.5, arg. 2. The objector uses a disjunction between active and receptive power, and assigns each branch exclusively to one of the existing offices. The conclusion requires both exclusivity claims. -/
theorem assigning_all_active_and_passive_power_exhaustively_to_orders_and_baptism_leaves_no_distinct_confirmation_power
    {P : Type}
    (capacityHere : P)
    (activePower passivePower ofOrders ofBaptism : P → Prop)
    (division : activePower capacityHere ∨ passivePower capacityHere)
    (first : ∀ p, activePower p → ofOrders p)
    (second : ∀ p, passivePower p → ofBaptism p) :
    ofOrders capacityHere ∨ ofBaptism capacityHere := division.elim (fun h => Or.inl (first _ h)) (fun h => Or.inr (second _ h))

/-- III.72.5, ad 2. Receiving further sacraments and publicly professing Christ by words each attest faith in Aquinas’s account. Sharing that object leaves room for distinct kinds of authorized acts. -/
theorem profession_by_receiving_and_profession_by_public_words_can_share_an_object_while_their_offices_differ
    {A : Type}
    (receive speak : A)
    (testifies publicSpeech : A → Prop)
    (reception : testifies receive ∧ ¬ publicSpeech receive)
    (confession : testifies speak ∧ publicSpeech speak) :
    (testifies receive ∧ testifies speak) ∧ receive ≠ speak := ⟨⟨reception.1,confession.1⟩,fun eqn => reception.2 (eqn ▸ confession.2)⟩

/-- III.72.5, arg. 3. The objector uses the bodily sign of circumcision as a precedent. The extension to all bodily signs needs an incompatibility between bodily and spiritual marking. -/
theorem the_case_of_circumcision_generalizes_against_confirmation_only_with_a_rule_excluding_both_marks_together
    {R : Type}
    (circumcision confirmation : R)
    (visible spiritual : R → Prop)
    (first : visible circumcision ∧ ¬ spiritual circumcision)
    (later : visible confirmation)
    (exclusion : ∀ r, visible r → ¬ spiritual r) :
    (visible circumcision ∧ ¬ spiritual circumcision) ∧ ¬ spiritual confirmation := ⟨first,exclusion _ later⟩

/-- III.72.5, ad 3. Aquinas reads Hebrews 9 about the ordinances of the flesh, then distinguishes efficacy under the New Law. In this comparison the outward sign alone does not determine whether a spiritual character is imprinted. -/
theorem the_two_visible_marks_differ_in_their_attributed_inward_effect_under_the_distinction_of_laws
    {R : Type}
    (circumcision confirmation : R)
    (visible oldLaw newLaw spiritualCharacter : R → Prop)
    (earlier : visible circumcision ∧ oldLaw circumcision)
    (later : visible confirmation ∧ newLaw confirmation)
    (earlierEffect : ∀ r, oldLaw r → ¬ spiritualCharacter r)
    (newerEffect : ∀ r, newLaw r → visible r → spiritualCharacter r) :
    (visible circumcision ∧ ¬ spiritualCharacter circumcision) ∧ (visible confirmation ∧ spiritualCharacter confirmation) := ⟨⟨earlier.1,earlierEffect _ earlier.2⟩,later.1,newerEffect _ later.2 later.1⟩

/-- III.72.5, s. c.. Gregory II’s canon prohibits a second confirmation. Lombard IV.7 c.5 extends a consecratory rationale from baptism and orders. Aquinas adds his general principle connecting nonrepetition with character. -/
theorem the_once_conferred_consecration_supplies_the_nonrepetition_premise_for_the_argument_to_character
    {R : Type}
    (baptism ordination confirmation : R)
    (once repeatable character : R → Prop)
    (washing : once baptism)
    (office : once ordination)
    (sealing : once confirmation)
    (honour : ∀ r, once r → ¬ repeatable r)
    (inference : ∀ r, ¬ repeatable r → character r) :
    ¬ repeatable confirmation ∧ character confirmation := by
  have rest := Lombard.the_nonrepetition_rule_extends_to_confirmation_under_the_same_consecratory_ground baptism ordination confirmation once repeatable washing office sealing honour
  exact ⟨rest.2.2,inference _ rest.2.2⟩

/-- III.72.6, arg. 1. The witness who professes faith before baptism would become a counterexample to sacramental order only on the further identification of public witness with actual possession of the character. -/
theorem public_profession_before_baptism_would_disprove_the_order_of_characters_if_profession_proved_confirmation
    {P : Type}
    (witness : P)
    (speaks baptized confirmed : P → Prop)
    (witnessing : speaks witness)
    (before : ¬ baptized witness)
    (inference : ∀ p, speaks p → confirmed p) :
    ¬ (∀ p, confirmed p → baptized p) := fun all => before (all _ (inference _ witnessing))

/-- III.72.6, ad 1. The argument parallels baptism of desire. As III.68.2 supplies an inward union in the absence of the washing, divine bestowal of spiritual strength can precede the outward rite. Aquinas requires the desire for confirmation even in that case. -/
theorem spiritual_strength_before_baptism_remains_compatible_with_the_desire_for_confirmation
    {P : Type}
    (candidate : P)
    (washed desiresBaptism united strong desiresConfirmation : P → Prop)
    (absence : ¬ washed candidate)
    (desire : desiresBaptism candidate)
    (baptismalGift : ∀ p, desiresBaptism p → united p)
    (witness : strong candidate)
    (orientation : ∀ p, strong p → desiresConfirmation p) :
    (united candidate ∧ ¬ washed candidate) ∧ (strong candidate ∧ desiresConfirmation candidate) := ⟨Aquinas.Tertia.want_of_the_rite_is_compatible_with_a_desire_that_unites_to_christ P candidate washed desiresBaptism united absence desire baptismalGift,witness,orientation _ witness⟩

/-- III.72.6, arg. 2. John 4 distinguishes the baptizing disciples from Christ. The objection needs a rule from absence of explicit record of their own baptism to its absence in fact, as well as the identification of Pentecost with reception of the rite. -/
theorem the_apostolic_case_would_refute_the_order_of_rites_only_if_silence_about_baptism_established_its_absence
    {P : Type}
    (disciple : P)
    (recorded baptized confirmed : P → Prop)
    (silence : ¬ recorded disciple)
    (completeness : ∀ p, baptized p → recorded p)
    (pentecost : confirmed disciple) :
    ¬ (∀ p, confirmed p → baptized p) := fun h => silence (completeness _ (h _ pentecost))

/-- III.72.6, ad 2. Augustine reads John 13:10 as evidence of a prior washing. He considers either John’s baptism or that of Christ and finds the second more credible. Agreement of the alternatives on the prior washing leaves their comparative evidential weight outside the deduction. -/
theorem augustines_alternative_accounts_of_the_disciples_prior_baptism_both_support_the_shared_temporal_conclusion
    {P : Type}
    (peter : P)
    (johns christs washed : P → Prop)
    (readings : johns peter ∨ christs peter)
    (first : ∀ p, johns p → washed p)
    (second : ∀ p, christs p → washed p) :
    washed peter := readings.elim (first _) (second _)

/-- III.72.6, arg. 3. The household heard Peter and received the Spirit before he ordered water baptism. Treating this narrative as an instance of the confirmatory rite is the disputed bridge. -/
theorem the_gift_before_water_in_acts_ten_reverses_ordinary_sacramental_order_only_if_the_gift_is_the_rite
    {P : Type}
    (hearer : P)
    (gifted baptized confirmed : P → Prop)
    (acts : gifted hearer ∧ ¬ baptized hearer)
    (reading : ∀ p, gifted p → confirmed p) :
    confirmed hearer ∧ ¬ (∀ p, confirmed p → baptized p) := ⟨reading _ acts.1,fun h => acts.2 (h _ (reading _ acts.1))⟩

/-- III.72.6, ad 3. Aquinas distinguishes order among the effects from order among the rites. Acts 10 supplies a case of strength before water. Each order can therefore hold without making receipt of the outward baptism a necessary condition for that strength. -/
theorem justification_and_spiritual_strength_can_be_present_before_water_while_the_ordinary_rite_still_presupposes_baptism
    {P : Type}
    (hearer : P)
    (strengthened justified confirmed baptized : P → Prop)
    (peter : strengthened hearer ∧ ¬ baptized hearer)
    (gifts : ∀ p, strengthened p → justified p)
    (rites : ∀ p, confirmed p → baptized p) :
    (justified hearer ∧ strengthened hearer) ∧ ¬ confirmed hearer ∧ ¬ (∀ p, strengthened p → baptized p) := ⟨⟨gifts _ peter.1,peter.1⟩,fun h => peter.2 (rites _ h),fun h => peter.2 (h _ peter.1)⟩

/-- III.72.6, s. c.. The text of Rabanus also quoted in Lombard IV.7 c.3 describes a baptized recipient strengthened to preach to others what that person received. There are two related directions of communication, with different beneficiaries. -/
theorem rabanuss_order_of_instruction_places_the_broadcast_of_faith_after_the_gift_received_in_baptism
    {P W : Type}
    (baptized neighbour : P)
    (faith : W)
    (received : P → W → Prop)
    (taught : P → P → W → Prop)
    (gift : received baptized faith)
    (preaching : taught baptized neighbour faith)
    (others : neighbour ≠ baptized) :
    ∃ p, received baptized faith ∧ taught baptized p faith ∧ p ≠ baptized := ⟨neighbour,gift,preaching,others⟩

end Aquinas.TheMeaningOfTheFormAndTheOrderOfTheTwoCharacters
