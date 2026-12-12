import Scholasticism.Aquinas.TheWordsOfTheAssemblyAndTheWordsOfConsecration

namespace Aquinas.GestureMemoryAndTheCountingOfSigns

/-- III.83.5, arg. 1. The first objection invokes the Mosaic washing of both hands and feet. Its inference requires the Christian use of water for the hands to count as an observance of the old ceremonial command. -/
theorem the_exodus_handwashing_rule_excludes_the_later_washing_only_if_sharing_the_action_means_observing_the_old_command_as_binding
    {R : Type}
    (washing : R)
    (resemblesMosaic observesAsBinding permitted : R → Prop)
    (likeness : resemblesMosaic washing)
    (identityOfGround : ∀ r, resemblesMosaic r → observesAsBinding r)
    (limit : ∀ r, observesAsBinding r → ¬ permitted r) :
    ¬ permitted washing := limit _ (identityOfGround _ likeness)

/-- III.83.5, ad 1. Physical cleanliness and the figure of cleansing the smallest faults give an independent rationale. Aquinas observes that the new use attends to the hands and omits the washing of feet prescribed in Exodus. -/
theorem the_handwashing_can_recall_the_old_washing_and_be_warranted_for_reverence_without_reinstating_the_entire_mosaic_ordinance
    {R : Type}
    (washing : R)
    (reverent signifiesPurity warranted handsAndFeet reinstates : R → Prop)
    (care : reverent washing)
    (sign : signifiesPurity washing)
    (institution : ∀ r, reverent r → signifiesPurity r → warranted r)
    (omission : ¬ handsAndFeet washing)
    (whole : ∀ r, reinstates r → handsAndFeet r) :
    (warranted washing ∧ ¬ reinstates washing) ∧ ¬ (∀ r, warranted r → reinstates r) := by
  have yes := institution _ care sign
  have no : ¬ reinstates washing := fun h => omission (whole _ h)
  exact ⟨⟨yes,no⟩,fun h => no (h _ yes)⟩

/-- III.83.5, arg. 2. The objection brings forward the fragrant incense at the altar before the propitiatory. A rule about the identity of ceremony must connect that use to the practice now disputed. -/
theorem exoduss_altar_incense_would_make_the_later_incense_an_obsolete_observance_only_if_a_material_in_common_carried_the_prior_obligation
    {R : Type}
    (rite : R)
    (employsOldMaterial fulfillsOldPrecept permitted : R → Prop)
    (incense : employsOldMaterial rite)
    (carryover : ∀ r, employsOldMaterial r → fulfillsOldPrecept r)
    (superseded : ∀ r, fulfillsOldPrecept r → ¬ permitted r) :
    ¬ permitted rite := superseded _ (carryover _ incense)

/-- III.83.5, ad 2. Aquinas sets a sensible use alongside the fragrant field of Genesis 27 and the fragrance spread through God’s ministers in 2 Corinthians 2. The altar and the people occupy different terms of the figural order. -/
theorem incense_can_serve_reverence_at_a_place_and_signify_the_extension_of_grace_from_christ_to_the_faithful
    {O : Type}
    (altar people : O)
    (recallsChrist receivesByMinistry incensed : O → Prop)
    (source : recallsChrist altar)
    (recipients : receivesByMinistry people)
    (altarSign : ∀ x, recallsChrist x → incensed x)
    (peopleSign : ∀ x, receivesByMinistry x → incensed x)
    (distinction : ¬ recallsChrist people) :
    (incensed altar ∧ incensed people) ∧ ¬ (∀ x, incensed x → recallsChrist x) := by
  have h := peopleSign _ recipients
  exact ⟨⟨altarSign _ source,h⟩,fun all => distinction (all _ h)⟩

/-- III.83.5, arg. 3. The objection treats each recurrence of a gesture as an iteration of the sacrament itself. That identification is the contested premise. -/
theorem the_rule_against_repeating_a_sacrament_would_exclude_repeated_cross_signs_if_each_were_a_new_sacrament
    {A : Type}
    (gesture : A)
    (repeatsSign repeatsSacrament admissible : A → Prop)
    (gestureAgain : repeatsSign gesture)
    (sameOrder : ∀ a, repeatsSign a → repeatsSacrament a)
    (once : ∀ a, repeatsSacrament a → ¬ admissible a) :
    ¬ admissible gesture := once _ (sameOrder _ gestureAgain)

/-- III.83.5, ad 3. Aquinas relates threefold signs to several contexts, among them Christ’s prayers on the cross and the three hours described. Their numerical equality cannot make those represented subjects identical. The shorter reading connects the repeated gesture with the one cross as source of consecration, acceptance and fruit. -/
theorem equal_numbers_of_cross_signs_can_refer_to_different_stages_in_the_passion_and_so_do_not_fix_one_meaning
    {G S : Type}
    (prayers hours : G)
    (count : G → Nat)
    (meaning : G → S)
    (petitions duration : S)
    (threePrayers : count prayers = 3)
    (threeHours : count hours = 3)
    (reference : meaning prayers = petitions ∧ meaning hours = duration)
    (distinction : petitions ≠ duration) :
    (count prayers = count hours ∧ meaning prayers ≠ meaning hours) ∧ ¬ (∀ g h, count g = count h → meaning g = meaning h) := by
  have n := threePrayers.trans threeHours.symm
  have d : meaning prayers ≠ meaning hours := fun eq => distinction (reference.1.symm.trans (eq.trans reference.2))
  exact ⟨⟨n,d⟩,fun all => d (all _ _ n)⟩

/-- III.83.5, arg. 4. Hebrews 7:7 supplies an ordering of the giver and recipient of a blessing. The objection assumes that any sign of the cross over the gift has that very function. -/
theorem hebrews_rule_that_the_lesser_is_blessed_by_the_greater_excludes_any_postconsecration_gesture_taken_as_a_new_blessing_of_christ_by_the_priest
    {P : Type}
    (priest christ : P)
    (greater blesses : P → P → Prop)
    (rank : ¬ greater priest christ)
    (rule : ∀ a b, blesses a b → greater a b) :
    ¬ blesses priest christ := fun h => rank (rule _ _ h)

/-- III.83.5, ad 4. The reply reads the gesture as a commemoration of the way of the Passion and the cross’s efficacy. A common outward gesture does not determine whether it confers a blessing. -/
theorem a_cross_sign_after_consecration_can_recall_the_cross_without_being_an_attempt_to_consecrate_christ_again
    {G : Type}
    (later : G)
    (signOfCross recallsPassion confersBlessing : G → Prop)
    (gesture : signOfCross later)
    (interpretation : recallsPassion later)
    (purpose : ¬ confersBlessing later) :
    (signOfCross later ∧ recallsPassion later) ∧ ¬ (∀ g, signOfCross g → confersBlessing g) := ⟨⟨gesture,interpretation⟩,fun h => purpose (h _ gesture)⟩

/-- III.83.5, arg. 5. The objection groups the different hand and arm movements as gesticulation and invokes the exclusion of ridiculous actions. Aquinas answers by discriminating their ends. -/
theorem calling_all_the_movements_ridiculous_presupposes_that_the_apparent_gestures_have_no_fitting_ritual_purpose
    {G : Type}
    (movement : G)
    (appearsGestural ridiculous fitting : G → Prop)
    (appearance : appearsGestural movement)
    (reading : ∀ g, appearsGestural g → ridiculous g)
    (limit : ∀ g, ridiculous g → ¬ fitting g) :
    ¬ fitting movement := limit _ (reading _ appearance)

/-- III.83.5, ad 5. Aquinas connects extended arms with Christ’s cross, raised hands with prayer, and bowed posture with humility. His account of attention to particles adds a practical ground of reverence. -/
theorem a_visible_movement_can_be_proper_either_for_what_it_represents_or_for_its_role_in_guarding_the_gift
    {G : Type}
    (posture care : G)
    (imagesPassion protectsGift fitting : G → Prop)
    (representation : imagesPassion posture)
    (practical : protectsGift care)
    (grounds : ∀ g, imagesPassion g ∨ protectsGift g → fitting g)
    (difference : ¬ imagesPassion care) :
    (fitting posture ∧ fitting care) ∧ ¬ (∀ g, fitting g → imagesPassion g) := by
  have h := grounds _ (Or.inr practical)
  exact ⟨⟨grounds _ (Or.inl representation),h⟩,fun all => difference (all _ h)⟩

/-- III.83.5, arg. 6. The objection treats recurrent turns and greetings as redundant actions. To move from recurrence to impropriety it must exclude a reason for the particular recurrences. -/
theorem repetition_of_a_greeting_would_make_it_inappropriate_only_if_its_later_uses_were_without_distinct_signification
    {G : Type}
    (greeting : G)
    (repeated purposeless proper : G → Prop)
    (occursAgain : repeated greeting)
    (assumption : ∀ g, repeated g → purposeless g)
    (limit : ∀ g, purposeless g → ¬ proper g) :
    ¬ proper greeting := limit _ (assumption _ occursAgain)

/-- III.83.5, ad 6. Aquinas refers to five manifestations on the day of resurrection and sevenfold grace. Five turns count only the greetings accompanied by that action, while two greetings take place without it. -/
theorem five_greetings_with_a_turn_and_two_without_one_explain_why_the_counts_of_greetings_and_turns_are_unequal
    (turned unturned greetings : Nat)
    (turns : turned = 5)
    (noTurns : unturned = 2)
    (partition : greetings = turned + unturned) :
    greetings = 7 ∧ greetings ≠ turned := by
  subst turned
  subst unturned
  subst greetings
  decide

/-- III.83.5, s. c.. The sed contra expressly invokes the Spirit’s instruction. The conditional model exposes the theological warrant Aquinas assigns to the corporate witness. -/
theorem the_inference_from_ecclesial_practice_to_fittingness_depends_on_the_articles_premise_of_the_spirits_guidance
    {R : Type}
    (custom : R)
    (received guided mistaken fitting : R → Prop)
    (practice : received custom)
    (promise : ∀ r, received r → guided r)
    (teaching : ∀ r, guided r → ¬ mistaken r)
    (norm : ∀ r, received r → ¬ mistaken r → fitting r) :
    fitting custom := norm _ practice (teaching _ (promise _ practice))

/-- III.83.5, co.. Aquinas attributes to actions the communication of the Passion, of the mystical body’s condition and of reverence in use. The existence of a nonverbal Passion sign and a separately practical action defeats a restriction of all acts to verbal consecration or to a single figure. -/
theorem a_bodily_sign_of_the_passion_is_one_instance_of_communication_by_deed_and_does_not_exhaust_the_other_purposes_of_ritual_actions
    {G : Type}
    (gesture care : G)
    (bodily verbal representsPassion servesReverence : G → Prop)
    (action : bodily gesture)
    (distinct : ¬ verbal gesture)
    (memorial : representsPassion gesture)
    (practical : bodily care ∧ servesReverence care)
    (otherPurpose : ¬ representsPassion care) :
    (∃ x, bodily x ∧ representsPassion x ∧ ¬ verbal x) ∧ (bodily care ∧ servesReverence care) ∧ ¬ (∀ x, bodily x → representsPassion x) := ⟨Aquinas.Tertia.a_liturgical_action_can_signify_the_passion_without_being_another_verbal_formula G gesture bodily verbal representsPassion action distinct memorial,practical,fun h => otherPurpose (h _ practical.1)⟩

end Aquinas.GestureMemoryAndTheCountingOfSigns
