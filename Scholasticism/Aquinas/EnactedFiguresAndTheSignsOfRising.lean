import Scholasticism.Aquinas.FaithEvidenceDisputed
import Scholasticism.Aquinas.SignsOfCharacterAndTheIntentionOfAProfessionDisputed
import Scholasticism.Aquinas.ChosenWitnessesAndTheOrderOfTheirEvidence

namespace Aquinas.EnactedFiguresAndTheSignsOfRising

/-- III.55.4, arg. 1. Christ is truth and has one identity. To infer false representation from the disciples’ impression the objection takes the sense appearance as a literal assertion of another identity. -/
theorem the_appearance_of_another_form_would_assert_a_falsehood_if_every_appearance_asserted_its_literal_content
    {P : Type}
    (christ stranger : P)
    (assertedTrue : P → Prop)
    (difference : christ ≠ stranger)
    (fidelity : ∀ p, assertedTrue p → p = christ) :
    ¬ assertedTrue stranger := fun h => difference (fidelity _ h).symm

/-- III.55.4, ad 1. Aquinas takes over Augustine’s distinction between a deceitful falsehood and a figure with a true meaning. Applying the earlier account of enacted signs to Gregory’s reading, the gesture signifies the disciples’ estrangement and makes no assertion of a different personal identity. -/
theorem the_action_on_the_emmaus_road_can_signify_the_disciples_estrangement_without_asserting_a_false_identity
    {W T : Type}
    (figure : W)
    (estrangement stranger : T)
    (intended : W → T)
    (asserted : W → T → Prop)
    (meaning : intended figure = estrangement)
    (semantics : ∀ w t, asserted w t ↔ intended w = t)
    (difference : estrangement ≠ stranger) :
    asserted figure estrangement ∧ ¬ asserted figure stranger := Aquinas.SignsOfCharacterAndTheIntentionOfAProfessionDisputed.the_intended_meaning_of_an_enacted_figure_explains_how_ambroses_and_gregorys_readings_avoid_false_assertion figure estrangement stranger intended asserted meaning semantics difference

/-- III.55.4, arg. 2. The objection supposes that every different appearance must come from a prohibited act performed by the one who appears. Under that attribution, the exclusion of the act rules out the alternative appearance. -/
theorem the_exclusion_of_another_appearance_requires_assigning_its_cause_to_the_one_appearing
    {P : Type}
    (christ : P)
    (differentAppearance employsTrick : P → Prop)
    (attribution : ∀ p, differentAppearance p → employsTrick p)
    (exclusion : ¬ employsTrick christ) :
    ¬ differentAppearance christ := fun h => exclusion (attribution _ h)

/-- III.55.4, ad 2. Aquinas distinguishes a possible change of bodily appearance from Augustine’s account of the disciples’ hindered perception in Luke 24. The latter gives an instance of failure to recognize without bodily transformation. -/
theorem failure_of_recognition_can_occur_while_the_form_of_the_person_seen_is_retained
    {E : Type}
    (walk : E)
    (recognize altered : E → Prop)
    (impediment : ¬ recognize walk)
    (retained : ¬ altered walk) :
    ¬ (∀ e, ¬ recognize e → altered e) := fun all => retained (all _ impediment)

/-- III.55.4, arg. 3. Augustine’s concern about allowing a false assertion in Scripture is transferred to the appearances. Under a general condition of total reliability a false report would indeed preclude that reliability. Calling an initial failure to identify someone a false report needs a further premise. -/
theorem the_loss_of_credit_for_all_appearances_depends_on_treating_one_unrecognized_appearance_as_a_false_testimony
    {E : Type}
    (walk : E)
    (trustworthy correctlyRecognized : E → Prop)
    (failure : ¬ correctlyRecognized walk)
    (test : ∀ e, trustworthy e → correctlyRecognized e) :
    ¬ (∀ e, trustworthy e) := fun all => failure (test _ (all _))

/-- III.55.4, ad 3. Aquinas follows Augustine on Luke 24. Their eyes were physically open on the road. Recognition at the breaking of bread supplies a later event at which the former impediment no longer prevents recognition. -/
theorem recognition_in_breaking_the_bread_limits_the_duration_of_the_disciples_earlier_impediment
    {T : Type}
    (road bread : T)
    (sees recognizes : T → Prop)
    (senses : sees road)
    (delay : ¬ recognizes road)
    (luke : recognizes bread) :
    (sees road ∧ ¬ recognizes road) ∧ road ≠ bread := ⟨⟨senses,delay⟩,fun same => delay (same ▸ luke)⟩

/-- III.55.4, s. c.. Mark 16:12 gives the other form and the road to the country as descriptions of the same appearance. This supplies an instance of the disputed manner of appearing. -/
theorem marks_two_travelers_are_a_witness_to_an_appearance_in_another_form
    {E : Type}
    (encounter : E)
    (onRoad otherForm : E → Prop)
    (mark : onRoad encounter ∧ otherForm encounter) :
    ∃ e, onRoad e ∧ otherForm e := ⟨encounter,mark⟩

/-- III.55.5, arg. 1. The objection applies the dictum assigned to Ambrose to the resurrection. A uniform exclusion of every instance of argument would also exclude a sign only if the latter fell under the prohibited sense. -/
theorem a_general_exclusion_of_argument_from_faith_would_also_exclude_sensory_signs_if_both_were_arguments_in_the_same_sense
    {E : Type}
    (sign : E)
    (argument admissible : E → Prop)
    (classification : argument sign)
    (dictum : ∀ e, argument e → ¬ admissible e) :
    ¬ admissible sign := dictum _ classification

/-- III.55.5, ad 1. Thomas restricts the dictum to demonstrations proceeding from unaided human reason. One credible perceptible sign outside the class of such demonstrations refutes an extension of the exclusion to every sign. -/
theorem an_exclusion_of_natural_demonstrations_leaves_other_kinds_of_evidence_undecided
    {E : Type}
    (appearance : E)
    (perceptible demonstrates : E → Prop)
    (sign : perceptible appearance)
    (limit : ¬ demonstrates appearance) :
    ¬ (∀ e, perceptible e → demonstrates e) := fun all => limit (all _ sign)

/-- III.55.5, arg. 2. The objection cites Gregory’s restriction on faith where natural reason makes its object known. If the signs amounted to such science, the proposed exclusion of merit would follow. -/
theorem gregorys_exclusion_of_merit_would_apply_if_the_sensible_sign_made_the_article_demonstratively_known
    {C : Type}
    (resurrection : C)
    (demonstrated meritoriouslyBelieved : C → Prop)
    (classification : demonstrated resurrection)
    (gregory : ∀ c, demonstrated c → ¬ meritoriouslyBelieved c) :
    ¬ meritoriouslyBelieved resurrection := gregory _ classification

/-- III.55.5, ad 2. The reply restricts the exclusion of merit to an argument making the very proposed object evident by science. If the sign is seen and the article remains beyond that evidence, their content is distinguishable. -/
theorem making_a_sign_visible_and_demonstrating_the_proposition_proposed_to_faith_can_have_different_objects
    {C : Type}
    (sign article : C)
    (evident : C → Prop)
    (sight : evident sign)
    (beyond : ¬ evident article) :
    sign ≠ article := fun same => beyond (same ▸ sight)

/-- III.55.5, arg. 3. The objection reads John 20 as a universal obstacle. It adds that use of any visual sign would make belief depend on sight of the content itself. -/
theorem the_blessing_of_those_who_believe_without_seeing_would_rule_out_signs_if_every_sign_made_the_very_object_seen
    {P : Type}
    (disciple : P)
    (usesSign seesArticle hasBlessing : P → Prop)
    (sign : usesSign disciple)
    (transfer : ∀ p, usesSign p → seesArticle p)
    (restriction : ∀ p, seesArticle p → ¬ hasBlessing p) :
    ¬ hasBlessing disciple := restriction _ (transfer _ sign)

/-- III.55.5, ad 3. Gregory’s account of Thomas in II–II.1.4 already distinguishes the sensible humanity from the divinity confessed. Aquinas here uses it to preserve the difference between belief helped by visible signs and a demand to see the very article of belief. -/
theorem thomass_sight_of_the_wounds_and_confession_of_god_do_not_require_seeing_the_object_he_believes
    {C : Type}
    (humanity divinity : C)
    (sees believes : C → Prop)
    (sight : sees humanity)
    (confession : believes divinity)
    (scope : ∀ x, sees x → ¬ believes x) :
    humanity ≠ divinity ∧ ¬ sees divinity := ⟨Aquinas.FaithEvidenceDisputed.thomas_saw_humanity_and_confessed_divinity sees believes humanity divinity sight confession scope,fun h => scope _ h confession⟩

/-- III.55.5, s. c.. Acts 1:3 names signs and speech about the kingdom in its account of the forty days. Aquinas reads the signs as evidence made available to the witnesses. -/
theorem acts_presents_the_appearances_with_signs_and_teaching_about_the_kingdom
    {E : Type}
    (fortyDays : E)
    (signs kingdom : E → Prop)
    (acts : signs fortyDays ∧ kingdom fortyDays) :
    ∃ e, signs e ∧ kingdom e := ⟨fortyDays,acts⟩

/-- III.55.6, arg. 1. Genesis 18 and Tobit give familiar appearances and acts attributed to angels. If the outward sign occurs where there is no risen human body, that sign alone does not entail resurrection. -/
theorem an_angelic_appearance_with_similar_features_prevents_a_single_outward_sign_from_identifying_a_risen_human_body
    {P : Type}
    (angel : P)
    (apparentMeal risenHuman : P → Prop)
    (tobit : apparentMeal angel)
    (nature : ¬ risenHuman angel) :
    ¬ (∀ p, apparentMeal p → risenHuman p) := fun all => nature (all _ tobit)

/-- III.55.6, ad 1. The reply adds bodily life and Christ’s assertion of his humanity to what could be observed. Augustine and Bede distinguish eating freely from eating out of need. Aquinas regards angelic bodily appearance as lacking this living nutritive act. -/
theorem christs_ability_to_eat_and_his_freedom_from_need_are_consistent_with_the_difference_between_his_meal_and_the_angels
    {P : Type}
    (christ angel : P)
    (ate neededFood couldEat : P → Prop)
    (luke : ate christ)
    (power : ∀ p, ate p → couldEat p)
    (glory : ¬ neededFood christ)
    (tobit : ¬ ate angel) :
    (couldEat christ ∧ ¬ neededFood christ) ∧ angel ≠ christ := ⟨(Aquinas.BodilyRealityGloryAndTheWitnessOfTheScars.an_act_of_eating_can_manifest_bodily_power_without_implying_a_need_for_food christ ate neededFood couldEat luke power glory).1,fun same => tobit (same ▸ luke)⟩

/-- III.55.6, arg. 2. The objection regards certain signs as contrary to ordinary bodily experience and others as contrary to glory. Its first inference treats what is unusual in the present state as incompatible with humanity as such. -/
theorem the_apparent_conflict_of_palpability_and_glory_follows_only_if_the_conditions_of_mortal_life_bound_all_human_nature
    {P : Type}
    (christ : P)
    (unusual human : P → Prop)
    (sign : unusual christ)
    (transfer : ∀ p, unusual p → ¬ human p) :
    ¬ human christ := transfer _ sign

/-- III.55.6, ad 2. Aquinas follows Gregory in coordinating two signs of different attributes. Palpability witnesses bodily reality and incorruptibility witnesses glory. An instance of both limits an inference made from the state of familiar mortal bodies. -/
theorem a_body_both_palpable_and_incorruptible_defeats_the_transfer_from_present_weakness_to_every_human_body
    {P : Type}
    (christ : P)
    (palpable incorruptible : P → Prop)
    (senses : palpable christ)
    (glory : incorruptible christ) :
    ¬ (∀ p, palpable p → ¬ incorruptible p) := fun all => all _ senses glory

/-- III.55.6, arg. 3. The objection turns the direction to Mary in John 20 into a universal rule for mortals touching the risen body. The further supposition of uniform scope does the work of extending that particular address. -/
theorem a_direction_given_to_mary_would_exclude_every_disciples_touch_under_a_universal_scope_assumption
    {P : Type}
    (mary disciple : P)
    (forbidden : P → Prop)
    (addressed : forbidden mary)
    (universalizes : forbidden mary → ∀ p, forbidden p) :
    forbidden disciple := universalizes addressed _

/-- III.55.6, ad 3. Augustine reads spiritual touch in relation to faith in Christ’s equality with the Father. Chrysostom reads an expectation of former companionship. Matthew’s women taking hold of the feet provide a limiting instance for a bodily prohibition addressed to everyone. -/
theorem the_womens_contact_in_matthew_precludes_a_universal_prohibition_read_into_the_address_to_mary
    {P : Type}
    (woman : P)
    (touched permissible : P → Prop)
    (matthew : touched woman)
    (reading : permissible woman) :
    (∃ p, touched p ∧ permissible p) ∧ ¬ (∀ p, ¬ permissible p) := ⟨⟨woman,matthew,reading⟩,fun all => all _ reading⟩

/-- III.55.6, arg. 4. The objection treats brightness as the principal gift of the glorious body. It requires a premise linking the absence of this particular manifestation with the failure of the signs taken together. -/
theorem the_absence_of_a_manifestation_of_brightness_counts_against_sufficiency_if_every_complete_sign_must_display_brightness
    {E : Type}
    (appearances : E)
    (showsBrightness sufficient : E → Prop)
    (absence : ¬ showsBrightness appearances)
    (standard : ∀ e, sufficient e → showsBrightness e) :
    ¬ sufficient appearances := fun h => absence (standard _ h)

/-- III.55.6, ad 4. Before the Passion, the Transfiguration anticipates majesty. After it, the disciples need to recognize the same person. Aquinas says a dazzling change of appearance could frustrate that recognition. Other indications can support glory in its place. -/
theorem signs_of_identity_and_signs_of_glory_can_be_chosen_for_different_purposes
    {E : Type}
    (brightness familiar : E)
    (showsGlory permitsRecognition : E → Prop)
    (mount : showsGlory brightness)
    (limit : ¬ permitsRecognition brightness)
    (appearance : permitsRecognition familiar) :
    (∃ e, showsGlory e ∧ ¬ permitsRecognition e) ∧ familiar ≠ brightness := ⟨⟨brightness,mount,limit⟩,fun same => limit (same ▸ appearance)⟩

/-- III.55.6, ad 5. The supplementary fifth objection alleges discord in the number, location and posture of the angels. Augustine’s reply proposes successive moments for John’s seated pair and Luke’s standing pair, and successive stations for the one and the two. The formal deduction concerns posture and depends on the proposed temporal distinction. -/
theorem two_postures_reported_at_the_tomb_can_be_reconciled_if_the_witnesses_see_successive_moments
    {T : Type}
    (john luke : T)
    (seated standing : T → Prop)
    (first : seated john)
    (later : standing luke)
    (exclusive : ∀ t, seated t → ¬ standing t) :
    (∃ t, seated t) ∧ (∃ t, standing t) ∧ john ≠ luke := ⟨⟨john,first⟩,⟨luke,later⟩,fun same => exclusive _ (same ▸ first) later⟩

/-- III.55.6, s. c.. The counterauthority cites Wisdom 8:1. Identifying the signs as the work of the one called divine Wisdom brings this particular disposition under the description of fitting order. -/
theorem wisdoms_universal_disposition_applies_to_the_choice_of_signs_under_the_identification_of_christ_with_divine_wisdom
    {E : Type}
    (signs : E)
    (disposedByWisdom fitting : E → Prop)
    (christology : disposedByWisdom signs)
    (wisdom : ∀ e, disposedByWisdom e → fitting e) :
    fitting signs := wisdom _ christology

end Aquinas.EnactedFiguresAndTheSignsOfRising
