import Scholasticism.Aquinas.TheKindOfWaterAndTheMeaningOfTheBaptismalForm

namespace Aquinas.OneWashingItsModesAndItsNonrepetition

/-- III.66.7, arg. 1. The objection couples the unity of baptism in Ephesians with the common practice of immersion. The step from common to necessary assumes that every valid rite must conform to that mode. -/
theorem a_common_mode_would_be_the_only_valid_mode_if_the_unity_of_baptism_required_uniformity_of_every_circumstance
    {R : Type}
    (valid hasCommonMode immersed : R → Prop)
    (uniform : ∀ r, valid r → hasCommonMode r)
    (custom : ∀ r, hasCommonMode r → immersed r) :
    ∀ r, valid r → immersed r := fun r h => custom r (uniform r h)

/-- III.66.7, ad 1. Aquinas locates unity in the bodily washing by water and treats the manner as accidental to that washing. Applying the counterexample established in the determination distinguishes a common practice from a universal requirement. -/
theorem a_water_washing_without_immersion_defeats_uniformity_of_mode_while_preserving_the_essential_washing
    {R : Type}
    (pouring : R)
    (bodilyWashing immersed : R → Prop)
    (ablution : bodilyWashing pouring)
    (mode : ¬ immersed pouring) :
    ¬ (∀ r, bodilyWashing r → immersed r) := Aquinas.Tertia.a_valid_washing_without_immersion_refutes_the_claim_that_immersion_is_essential R pouring bodilyWashing immersed ablution mode

/-- III.66.7, arg. 2. The objection draws on Romans 6 and Chrysostom’s description of immersion as burial. The inference to necessity depends on reserving the signification of burial to this one manner of washing. -/
theorem the_image_of_burial_in_romans_six_requires_immersion_only_if_no_other_washing_can_signify_the_burial
    {R : Type}
    (valid signifiesBurial immersed : R → Prop)
    (romans : ∀ r, valid r → signifiesBurial r)
    (exclusivity : ∀ r, signifiesBurial r → immersed r) :
    ∀ r, valid r → immersed r := fun r h => exclusivity r (romans r h)

/-- III.66.7, ad 2. Aquinas grants greater expressiveness to immersion. In the other modes some part of the body still comes under water and can give a less explicit representation of burial. The distinction concerns the degree of a sign’s expressiveness. -/
theorem one_mode_can_be_more_expressive_of_burial_without_being_the_only_way_of_representing_it
    {R : Type}
    (immersion pouring : R)
    (mostExpressive representsBurial : R → Prop)
    (contrastGiven : mostExpressive immersion ∧ ¬ mostExpressive pouring)
    (partialSign : representsBurial pouring) :
    immersion ≠ pouring ∧ ¬ (∀ r, representsBurial r → mostExpressive r) := ⟨fun eqn => contrastGiven.2 (eqn ▸ contrastGiven.1),fun rule => contrastGiven.2 (rule _ partialSign)⟩

/-- III.66.7, arg. 3. Original sin is not restricted to one member. The objection supposes that a partial washing could address only a fault localized to the part. Its inference requires that account of signification. -/
theorem the_objection_to_washing_a_part_would_follow_if_the_extent_of_the_washing_had_to_match_the_seat_of_the_fault
    {R : Type}
    (partWashing : R)
    (faultConfinedToPart adequate : R → Prop)
    (fault : ¬ faultConfinedToPart partWashing)
    (restriction : ∀ r, adequate r → faultConfinedToPart r) :
    ¬ adequate partWashing := fun h => fault (restriction _ h)

/-- III.66.7, ad 3. Aquinas distinguishes the guilt remitted in the baptized person from transmission by generation. His claim about the head concerns manifestation of the soul’s powers. His comparison with circumcision instead refers to a promised birth from Abraham. The proof separates the two effects without equating remission to cessation of transmission. -/
theorem the_person_freed_from_inherited_guilt_can_still_transmit_the_inherited_condition_to_a_child
    {P : Type}
    (parent : P)
    (freed transmits : P → Prop)
    (remission : freed parent)
    (generation : transmits parent) :
    ¬ (∀ p, freed p → ¬ transmits p) := fun rule => rule _ remission generation

/-- III.66.7, s. c.. The counterauthority sets interior sprinkling beside bodily washing. Aquinas takes its paired images into the account of sign and effect. Hebrews does not itself specify the external mode in that sentence. -/
theorem hebrews_ten_associates_a_sprinkled_heart_and_a_body_washed_in_clean_water
    {P : Type}
    (worshipper : P)
    (heartSprinkled bodyWashed : P → Prop)
    (heart : heartSprinkled worshipper)
    (body : bodyWashed worshipper) :
    ∃ p, heartSprinkled p ∧ bodyWashed p := ⟨worshipper,heart,body⟩

/-- III.66.8, arg. 1. The sermon transmitted under Augustine explains why the threefold immersion rightly signifies the Trinity and the three days. To establish necessity, the objector needs the additional claim that the material sign must express those mysteries in this way. -/
theorem a_threefold_sign_of_the_trinity_and_the_three_days_would_be_required_if_both_mysteries_had_to_be_shown_by_that_same_material_gesture
    {R : Type}
    (valid materialMustShowThree immersedThrice : R → Prop)
    (necessity : ∀ r, valid r → materialMustShowThree r)
    (uniqueMode : ∀ r, materialMustShowThree r → immersedThrice r) :
    ∀ r, valid r → immersedThrice r := fun r h => uniqueMode r (necessity r h)

/-- III.66.8, ad 1. Aquinas distinguishes the words, which express the Trinity as principal agent, from a material gesture giving fuller expression. The three days manifest the truth of the death. He expressly treats the shorter burial as sufficient for redemption on the stated counterfactual. -/
theorem the_form_can_express_the_trinity_and_a_single_immersion_the_death_without_counting_three_days_in_the_gesture
    {R : Type}
    (single : R)
    (expressesTrinity figuresDeath countsThreeDays : R → Prop)
    (words : expressesTrinity single)
    (death : figuresDeath single)
    (number : ¬ countsThreeDays single) :
    (expressesTrinity single ∧ figuresDeath single) ∧ ¬ (∀ r, expressesTrinity r → figuresDeath r → countsThreeDays r) := ⟨⟨words,death⟩,fun rule => number (rule _ words death)⟩

/-- III.66.8, arg. 2. The words of Pelagius associate a threefold invocation with a threefold immersion. The objection reads the evangelical command as prescribing each in exactly the sense in which the command names the Trinity. -/
theorem pelagiuss_reference_to_the_gospel_implies_identical_necessity_only_if_the_quoted_command_extends_to_both_word_and_gesture
    {F : Type}
    (invocation gesture : F)
    (commanded essential : F → Prop)
    (parallel : commanded invocation ∧ commanded gesture)
    (universal : ∀ x, commanded x → essential x) :
    essential invocation ∧ essential gesture := ⟨universal _ parallel.1,universal _ parallel.2⟩

/-- III.66.8, ad 2. Aquinas reads Pelagius as appealing to a likeness to the naming of the Trinity. Direct command of the form and likeness of the gesture are different relations. The first does not transfer to everything resembling its object. -/
theorem a_material_gesture_can_resemble_a_commanded_form_without_becoming_the_direct_object_of_that_command
    {F : Type}
    (words gesture : F)
    (resembles : F → F → Prop)
    (directlyCommanded : F → Prop)
    (formGiven : directlyCommanded words)
    (parallel : resembles gesture words)
    (scopeGiven : ¬ directlyCommanded gesture) :
    ¬ (∀ x y, resembles x y → directlyCommanded y → directlyCommanded x) := fun rule => scopeGiven (rule _ _ parallel formGiven)

/-- III.66.8, arg. 3. The objection assumes that if the first immersion suffices, the further immersions must constitute further baptisms. A contradiction with one baptism follows if distinct component gestures necessarily determine distinct sacramental acts. -/
theorem counting_each_immersion_as_an_independent_baptism_would_multiply_baptisms_with_the_immersions
    {G R : Type}
    (first second : G)
    (riteOf : G → R)
    (different : first ≠ second)
    (countedSeparately : ∀ x y, riteOf x = riteOf y → x = y) :
    riteOf first ≠ riteOf second := fun same => different (countedSeparately _ _ same)

/-- III.66.8, ad 3. Aquinas invokes the minister’s intention to give one baptism by three immersions, and Jerome on Philippians. Repeating the form with an intention to give distinct baptisms is a different intended action. The proof uses the common intended whole to refute the objector’s counting rule. -/
theorem distinct_gestures_intended_as_parts_of_one_rite_do_not_count_as_two_baptisms
    {G R : Type}
    (first second : G)
    (whole : R)
    (riteOf : G → R)
    (different : first ≠ second)
    (coordinated : riteOf first = whole ∧ riteOf second = whole) :
    riteOf first = riteOf second ∧ ¬ (∀ x y, riteOf x = riteOf y → x = y) := by
  have same := coordinated.1.trans coordinated.2.symm
  exact ⟨same,fun rule => different (rule _ _ same)⟩

/-- III.66.8, s. c.. The Master IV.3 and the Summa quote Gregory to Leander. One immersion may signify divine unity and three the persons or the three days of burial. Even where a local rule prescribes the threefold custom, it need not define sacramental validity. The same gesture can bear two distinct significations. -/
theorem gregorys_reply_to_leander_allows_the_rites_to_point_to_unity_and_to_distinct_mysteries_without_multiplying_baptisms
    {R M : Type}
    (single three : R)
    (unity persons burial : M)
    (baptism triple followsCustom : R → Prop)
    (signifies : R → M → Prop)
    (rites : baptism single ∧ baptism three)
    (once : ¬ triple single)
    (thrice : triple three)
    (localRule : ∀ r, followsCustom r → triple r)
    (oneSign : ∀ r, baptism r → ¬ triple r → signifies r unity)
    (threeSigns : ∀ r, baptism r → triple r → signifies r persons ∧ signifies r burial)
    (distinction : persons ≠ burial) :
    (signifies single unity ∧ signifies three persons ∧ signifies three burial) ∧ (∃ r, baptism r ∧ ¬ followsCustom r) ∧ ¬ (∀ r x y, signifies r x → signifies r y → x = y) := Lombard.the_two_customs_of_immersion_allow_one_baptism_to_express_more_than_one_mystery single three unity persons burial baptism triple followsCustom signifies rites once thrice localRule oneSign threeSigns distinction

/-- III.66.9, arg. 1. The objection observes that faults recur and appeals to the abundance of Christ’s mercy. Its conclusion needs the premise that remission after a later fault entails another baptism. Mercy alone does not specify that mode of remedy. -/
theorem recurrent_actual_faults_imply_recurrent_baptism_only_if_every_new_fault_requires_repetition_of_its_original_remedy
    {P : Type}
    (penitent : P)
    (renewedFault needsAnotherBaptism : P → Prop)
    (fault : renewedFault penitent)
    (repetition : ∀ p, renewedFault p → needsAnotherBaptism p) :
    needsAnotherBaptism penitent := repetition _ fault

/-- III.66.9, ad 1. Aquinas distinguishes persistence of the Passion’s power and persistence of baptism from the impediment of later actual sin. Penance removes that impediment. The proof compares the same recipient before and after its removal under a retained baptism. -/
theorem removal_of_a_later_impediment_by_penance_allows_the_effect_without_a_second_baptism
    {T : Type}
    (before after : T)
    (holdsBaptism impeded bearsFruit needsNew : T → Prop)
    (retention : holdsBaptism before ∧ holdsBaptism after)
    (stages : impeded before ∧ ¬ impeded after)
    (fruits : ∀ t, holdsBaptism t → ¬ impeded t → bearsFruit t)
    (unity : ∀ t, holdsBaptism t → ¬ needsNew t) :
    (impeded before ∧ holdsBaptism before) ∧ (bearsFruit after ∧ ¬ needsNew after) := ⟨⟨stages.1,retention.1⟩,fruits _ retention.2 stages.2,unity _ retention.2⟩

/-- III.66.9, arg. 2. Acts 19 records baptism after John’s rite. The objection reasons from the high dignity ascribed to John in Matthew 11 to an even stronger need after a sinful minister. The transfer needs a monotone relation between ministerial dignity and the need for another rite. -/
theorem the_comparison_with_john_requires_a_rule_making_the_ministers_dignity_measure_the_rite
    {P : Type}
    (john sinner : P)
    (atLeastAsWorthy : P → P → Prop)
    (furtherRite : P → Prop)
    (commendation : atLeastAsWorthy john sinner)
    (acts : furtherRite john)
    (transfer : ∀ x y, atLeastAsWorthy x y → furtherRite x → furtherRite y) :
    furtherRite sinner := transfer _ _ commendation acts

/-- III.66.9, ad 2. Augustine distinguishes John administering his own baptism from the sinful minister administering Christ’s. The same ministerial comparison proposed in the objection fails because the rites are not specified by the respective personal merits of John and the minister. -/
theorem augustines_contrast_between_john_and_a_sinful_minister_turns_on_whose_baptism_was_given
    {R : Type}
    (johns christs : R)
    (preparatory furtherRite : R → Prop)
    (john : preparatory johns)
    (afterJohn : ∀ r, preparatory r → furtherRite r)
    (christ : ¬ furtherRite christs) :
    furtherRite johns ∧ johns ≠ christs := by
  have later := afterJohn _ john
  exact ⟨later,fun eqn => christ (eqn ▸ later)⟩

/-- III.66.9, arg. 3. The objection ascribes a rule naming Paulianists and Cataphrygians to Nicaea. Both groups occur in Gratian’s version. Extending that rule to all separated communities requires sameness of the relevant ground. The reply identifies that ground more precisely. -/
theorem the_ruling_for_particular_groups_extends_to_all_separated_communities_only_if_the_ground_is_membership_alone
    {C : Type}
    (particular other : C)
    (separated needsBaptism : C → Prop)
    (namedCase : separated particular ∧ needsBaptism particular)
    (additional : separated other)
    (transfer : ∀ x y, separated x → separated y → needsBaptism x → needsBaptism y) :
    needsBaptism other := transfer _ _ namedCase.1 additional namedCase.2

/-- III.66.9, ad 3. Aquinas cites Gregory to Quiricus on groups lacking Trinitarian baptism and distinguishes those who have received it. An earlier result on the returning recipient supplies the latter case. Nicaea 19 names the Paulianists, Gratian names Paulianists and Cataphrygians, and Gregory names Bonosians and Cataphrygians in the passage actually quoted. -/
theorem a_returning_person_with_a_valid_trinitarian_baptism_can_require_reconciliation_without_another_baptism
    {P : Type}
    (returning : P)
    (christForm valid separated reconcile baptizeAgain : P → Prop)
    (givenForm : christForm returning)
    (departure : separated returning)
    (effectiveness : ∀ p, christForm p → valid p)
    (oneBaptism : ∀ p, valid p → ¬ baptizeAgain p)
    (penance : ∀ p, separated p → reconcile p) :
    valid returning ∧ reconcile returning ∧ ¬ baptizeAgain returning := Aquinas.TheSubjectPersistenceAndExtentOfCharacter.the_unchanged_baptism_of_a_returning_recipient_is_compatible_with_the_need_for_reconciliation returning christForm valid separated reconcile baptizeAgain givenForm departure effectiveness oneBaptism penance

/-- III.66.9, arg. 4. The objection invokes necessity in a case of doubt. Treating doubt as a license for unconditional repetition is an additional step. The reply makes provision for doubt conditional on what previously happened. -/
theorem uncertainty_that_a_first_baptism_occurred_would_justify_unconditional_repetition_only_with_a_further_rule_for_doubt
    {P : Type}
    (candidate : P)
    (uncertain needsUnconditional : P → Prop)
    (doubt : uncertain candidate)
    (proposal : ∀ p, uncertain p → needsUnconditional p) :
    needsUnconditional candidate := proposal _ doubt

/-- III.66.9, ad 4. Aquinas cites Alexander III. If there was a first baptism, the form excludes another. If none took place, what now occurs is the first. The proof requires no knowledge which branch is true in the individual case. -/
theorem the_two_branches_of_the_conditional_form_avoid_repetition_whatever_the_truth_of_the_uncertain_history
    {P : Type}
    (previouslyBaptized giveNow : P → Prop)
    (condition : ∀ p, giveNow p ↔ ¬ previouslyBaptized p) :
    (∀ p, previouslyBaptized p → ¬ giveNow p) ∧ (∀ p, ¬ previouslyBaptized p → giveNow p) := ⟨fun p first next => (condition p).1 next first,fun p first => (condition p).2 first⟩

/-- III.66.9, arg. 5. The objection appeals to the previously established primacy of the Eucharist. Its inference needs a separate ordering principle transferring repeatability from the more perfect sacrament to the other. -/
theorem the_repeatability_of_the_more_perfect_eucharist_would_transfer_to_baptism_only_if_dignity_ordered_repeatability
    {R : Type}
    (eucharist baptism : R)
    (morePerfect : R → R → Prop)
    (repeatable : R → Prop)
    (rank : morePerfect eucharist baptism)
    (meals : repeatable eucharist)
    (transfer : ∀ x y, morePerfect x y → repeatable x → repeatable y) :
    repeatable baptism := transfer _ _ rank meals

/-- III.66.9, ad 5. Baptism represents death with Christ and birth to new life. The Eucharist presents the suffering Christ as the Paschal meal in 1 Corinthians 5. The rites can share their ultimate reference and differ between the pattern of birth and that of nourishment. -/
theorem one_birth_and_many_meals_allow_two_rites_to_represent_the_same_passion_with_different_patterns_of_repetition
    {R : Type}
    (baptism eucharist : R)
    (representsPassion repeatable : R → Prop)
    (common : representsPassion baptism ∧ representsPassion eucharist)
    (birth : ¬ repeatable baptism)
    (nourishment : repeatable eucharist) :
    ¬ (∀ x y, representsPassion x → representsPassion y → repeatable x → repeatable y) := fun rule => birth (rule _ _ common.2 common.1 nourishment)

/-- III.66.9, s. c.. Aquinas reads the one baptism of Ephesians 4 by analogy with the one birth of each person. The determination’s uniqueness argument rules out a second distinct regeneration when both acts are alleged to regenerate that same person. -/
theorem one_baptism_in_ephesians_excludes_a_second_distinct_regeneration_of_the_same_person_under_the_articles_reading
    {P R : Type}
    (person : P)
    (first second : R)
    (regenerates : R → P → Prop)
    (oneBirth : ∀ p a b, regenerates a p → regenerates b p → a = b)
    (reception : regenerates first person)
    (alleged : regenerates second person) :
    first = second := Aquinas.Tertia.uniqueness_of_regeneration_excludes_two_distinct_valid_baptisms_of_one_person P R person first second regenerates oneBirth reception alleged

end Aquinas.OneWashingItsModesAndItsNonrepetition
