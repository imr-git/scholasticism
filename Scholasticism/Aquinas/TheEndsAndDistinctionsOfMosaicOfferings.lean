import Scholasticism.Aquinas.WhyAnInstitutedSignCanHaveHistoricalAndFiguralReasons

namespace Aquinas.TheEndsAndDistinctionsOfMosaicOfferings

/-- I-II.102.3, arg. 1. Psalm 49 asks whether God eats flesh or drinks blood. The objection depends on what the food would be for. -/
theorem the_psalms_denial_of_divine_need_excludes_a_sacrifice_of_food_if_its_sole_point_is_to_nourish_the_recipient
    {G : Type}
    (bread : G)
    (suitable neededForNourishment : G → Prop)
    (psalm : ¬ neededForNourishment bread)
    (nutrition : ∀ g, suitable g → neededForNourishment g) :
    ¬ suitable bread := fun fit => psalm (nutrition bread fit)

/-- I-II.102.3, ad 1. Isaiah 1 and the Psalm agree on divine independence. Right ordering of the giver and a figure of redemption supply distinct purposes. -/
theorem a_donors_recognition_and_a_figure_of_redemption_can_give_food_a_ritual_purpose_in_the_absence_of_divine_need
    {G : Type}
    (offering : G)
    (acknowledgesCreator figuresRedemption neededByGod purposeful : G → Prop)
    (recognition : acknowledgesCreator offering)
    (promise : figuresRedemption offering)
    (independence : ¬ neededByGod offering)
    (endRule : ∀ g, acknowledgesCreator g ∨ figuresRedemption g → purposeful g) :
    (purposeful offering ∧ ¬ neededByGod offering ∧ figuresRedemption offering) ∧ ¬ (∀ g, purposeful g → neededByGod g) := by
  have h := endRule offering (Or.inl recognition)
  exact ⟨⟨h,independence,promise⟩,fun all => independence (all offering h)⟩

/-- I-II.102.3, arg. 2. The objector argues from giving the best to including kinds regarded as nobler than the few listed. The purification sparrow is an exceptional case in the inventory. -/
theorem an_unlisted_kind_superior_to_a_listed_animal_tests_the_rule_that_intrinsic_rank_alone_governs_the_divine_gift
    {K : Type}
    (ram other : K)
    (listed : K → Prop)
    (nobler : K → K → Prop)
    (inventory : listed ram ∧ ¬ listed other)
    (rank : nobler other ram) :
    ¬ (∀ a b, listed a → nobler b a → listed b) := fun all => inventory.2 (all ram other inventory.1 rank)

/-- I-II.102.3, ad 2. In the gloss on Leviticus the lamb refers to correction of irrational movements in the giver and to innocence in Christ. The contrast with Egyptian veneration and the ordinary availability of animals supply separate historical reasons. -/
theorem the_one_lamb_can_teach_corrected_desire_and_represent_christian_innocence_under_two_different_respects
    {K M : Type}
    (lamb : K)
    (correctedDesire innocence : M)
    (moralType christologicalType : K → M → Prop)
    (glossMoral : moralType lamb correctedDesire)
    (glossChrist : christologicalType lamb innocence)
    (respects : correctedDesire ≠ innocence) :
    (∃ k, moralType k correctedDesire ∧ christologicalType k innocence) ∧ ¬ (∀ k x y, moralType k x → christologicalType k y → x = y) := ⟨⟨lamb,glossMoral,glossChrist⟩,fun all => respects (all lamb correctedDesire innocence glossMoral glossChrist)⟩

/-- I-II.102.3, arg. 3. Human dominion extends to fish as well as birds and beasts. The objection treats this common relation as sufficient for ritual eligibility. -/
theorem the_human_dominion_extended_to_fish_would_include_them_in_offerings_on_a_rule_of_unrestricted_eligibility
    {K : Type}
    (fish bird : K)
    (entrusted eligible : K → Prop)
    (dominion : entrusted fish ∧ entrusted bird)
    (eligibility : ∀ k, entrusted k → eligible k) :
    eligible fish ∧ eligible bird := ⟨eligibility fish dominion.1,eligibility bird dominion.2⟩

/-- I-II.102.3, ad 3. Aquinas appeals to habitat and availability for presentation in the Temple. The argument tests the inference from dominion given his own premises about availability. -/
theorem dominion_over_fish_and_birds_leaves_open_a_different_judgment_about_availability_for_presentation
    {K : Type}
    (fish bird : K)
    (entrusted available eligible : K → Prop)
    (dominion : entrusted fish ∧ entrusted bird)
    (habitat : ¬ available fish)
    (birdOffering : eligible bird)
    (presentation : ∀ k, eligible k → available k) :
    (entrusted fish ∧ ¬ eligible fish) ∧ available bird ∧ ¬ (∀ k, entrusted k → eligible k) := by
  have noFish := fun (h : eligible fish) => habitat (presentation fish h)
  exact ⟨⟨dominion.1,noFish⟩,presentation bird birdOffering,fun all => noFish (all fish dominion.1)⟩

/-- I-II.102.3, arg. 4. The legal alternative concerns kinds of birds. The objection extends the same alternative to their age. -/
theorem the_inference_from_young_pigeons_to_young_turtledoves_requires_age_to_be_preserved_by_the_substitution
    {K : Type}
    (pigeon turtledove : K)
    (offersYoung : K → Prop)
    (interchangeable : K → K → Prop)
    (choice : interchangeable pigeon turtledove)
    (young : offersYoung pigeon)
    (uniform : ∀ a b, interchangeable a b → offersYoung a → offersYoung b) :
    offersYoung turtledove := uniform pigeon turtledove choice young

/-- I-II.102.3, ad 4. Rabbi Moses supplies the differing age preferences, while the principle of choosing the best applies uniformly. -/
theorem a_single_rule_to_offer_the_better_bird_yields_opposite_age_selections_when_the_two_species_are_ranked_differently
    {K A : Type}
    (pigeon turtledove : K)
    (young mature : A)
    (best : K → A)
    (prescribed : K → A → Prop)
    (pigeons : best pigeon = young)
    (doves : best turtledove = mature)
    (ages : young ≠ mature)
    (rule : ∀ k a, prescribed k a ↔ a = best k) :
    (prescribed pigeon young ∧ prescribed turtledove mature) ∧ ¬ prescribed turtledove young := ⟨⟨(rule pigeon young).2 pigeons.symm,(rule turtledove mature).2 doves.symm⟩,fun h => ages (((rule turtledove young).1 h).trans doves)⟩

/-- I-II.102.3, arg. 5. The Pauline exhortation concerns the bodies of believers. Its extension to every sacrificial animal needs a further premise. -/
theorem reading_the_living_oblation_in_romans_as_a_condition_on_every_bodily_offering_excludes_the_ancient_victim
    {G : Type}
    (body victim : G)
    (living acceptable : G → Prop)
    (paul : acceptable body ∧ living body)
    (death : ¬ living victim)
    (extension : ∀ g, acceptable g → living g) :
    acceptable body ∧ ¬ acceptable victim := ⟨paul.1,fun h => death (extension victim h)⟩

/-- I-II.102.3, ad 5. Aquinas makes the animal figure both destruction of sin and Christ’s death. The object to which the predicate living applies in Romans is the worshipper. -/
theorem the_expiatory_sign_of_an_animals_death_and_the_living_persons_offering_have_distinct_subjects
    {G T : Type}
    (person victim : G)
    (destructionOfFault passion : T)
    (living : G → Prop)
    (signifies : G → T → Prop)
    (romans : living person)
    (victimDatum : ¬ living victim)
    (expiation : signifies victim destructionOfFault)
    (christ : signifies victim passion) :
    (signifies victim destructionOfFault ∧ signifies victim passion) ∧ person ≠ victim ∧ ¬ (∀ x y, signifies x y → living x) := ⟨⟨expiation,christ⟩,fun e => victimDatum (e ▸ romans),fun all => victimDatum (all victim passion christ)⟩

/-- I-II.102.3, arg. 6. The objection argues that the same end leaves the manner indifferent. It presupposes that the end exhausts the grounds for choice. -/
theorem sameness_of_the_endpoint_would_make_all_ritual_forms_equivalent_only_if_their_manner_had_no_independent_bearing
    {R E : Type}
    (prescribed other : R)
    (endpoint : R → E)
    (fit : R → Prop)
    (endEquality : endpoint prescribed = endpoint other)
    (chosen : fit prescribed)
    (soleCriterion : ∀ x y, endpoint x = endpoint y → fit x → fit y) :
    fit other := soleCriterion prescribed other endEquality chosen

/-- I-II.102.3, ad 6. Aquinas distinguishes disassociation from idolatry and Rabbi Moses’s concern for suffering and the giver’s mercy. The latter suffices to discriminate on his stated premises. -/
theorem the_aim_of_reducing_suffering_supplies_a_reason_for_a_determinate_form_beyond_its_common_endpoint
    {R E : Type}
    (gentler other : R)
    (endpoint : R → E)
    (minimizesDistress fitsMercy : R → Prop)
    (same : endpoint gentler = endpoint other)
    (difference : minimizesDistress gentler ∧ ¬ minimizesDistress other)
    (norm : ∀ r, fitsMercy r ↔ minimizesDistress r) :
    endpoint gentler = endpoint other ∧ fitsMercy gentler ∧ ¬ fitsMercy other := ⟨same,(norm gentler).2 difference.1,fun h => difference.2 ((norm other).1 h)⟩

/-- I-II.102.3, arg. 7. The objection compares a preexisting defect with mortality, and claims that the common relation to corruption renders the two equivalent. -/
theorem the_exclusion_of_a_blemish_is_inconsistent_with_accepting_a_mortal_victim_only_if_all_roads_to_corruption_have_one_status
    {K : Type}
    (blemished sound : K)
    (subjectToCorruption accepted : K → Prop)
    (decay : subjectToCorruption blemished ∧ subjectToCorruption sound)
    (offered : accepted sound)
    (equivalence : ∀ x y, subjectToCorruption x → subjectToCorruption y → accepted x → accepted y) :
    accepted blemished := equivalence sound blemished decay.2 decay.1 offered

/-- I-II.102.3, ad 7. The reply appeals to the worth of what is presented and to the undeveloped condition of the very young. Mortality alone does not decide fitness. -/
theorem a_rule_against_presenting_what_is_held_in_contempt_can_distinguish_two_equally_mortal_animals
    {K : Type}
    (sound blemished : K)
    (mortal heldInContempt fit : K → Prop)
    (mortality : mortal sound ∧ mortal blemished)
    (offered : fit sound)
    (exampleDatum : heldInContempt blemished)
    (honor : ∀ k, heldInContempt k → ¬ fit k) :
    (mortal sound ∧ fit sound) ∧ (mortal blemished ∧ ¬ fit blemished) ∧ ¬ (∀ k, mortal k → fit k) := by
  have h := honor blemished exampleDatum
  exact ⟨⟨mortality.1,offered⟩,⟨mortality.2,h⟩,fun all => h (all blemished mortality.2)⟩

/-- I-II.102.3, arg. 8. First Corinthians 10 speaks of participation by those eating. The objection needs the further inference that every portion should go to the giver. -/
theorem the_association_of_the_altar_with_a_shared_meal_supplies_no_particular_portion_without_an_added_rule_of_distribution
    {P : Type}
    (giver : P)
    (sharesAltar takesEveryPortion receivesReserved : P → Prop)
    (paul : sharesAltar giver)
    (extension : ∀ p, sharesAltar p → takesEveryPortion p)
    (partRule : ∀ p, takesEveryPortion p → receivesReserved p) :
    receivesReserved giver := partRule giver (extension giver paul)

inductive Offering where
  | whole | ordinarySin | priestlySin | communalSin | peace
  deriving DecidableEq
inductive Share where
  | altar | priest | giver
  deriving DecidableEq
def shares : Offering → List Share
  | .whole | .priestlySin | .communalSin => [.altar]
  | .ordinarySin => [.altar, .priest]
  | .peace => [.altar, .priest, .giver]

/-- I-II.102.3, ad 8. Three shares belong to the peace offering, two to the ordinary sin offering and only the altar share to the whole offering and the two exceptions. The computation identifies exactly when the giver takes a share. -/
theorem the_three_distributions_of_the_mosaic_offerings_and_the_two_exceptions_to_priestly_participation_identify_the_peace_offering_as_the_givers_meal :
    (shares .ordinarySin).length = 2 ∧ (shares .peace).length = 3 ∧
    shares .priestlySin = shares .whole ∧ shares .communalSin = shares .whole ∧
    (∀ s, Share.giver ∈ shares s ↔ s = .peace) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro s
  cases s <;> decide

/-- I-II.102.3, arg. 9. The objection compares permitted sexes and kinds across the several offerings because their recipient is the same. -/
theorem a_uniform_rule_for_rites_honoring_god_would_transfer_the_whole_offerings_exclusion_to_the_peace_offering
    {R : Type}
    (whole peace : R)
    (honors allowsFemale : R → Prop)
    (worship : honors whole ∧ honors peace)
    (ruleWhole : ¬ allowsFemale whole)
    (uniform : ∀ a b, honors a → honors b → allowsFemale a → allowsFemale b) :
    ¬ allowsFemale peace := fun h => ruleWhole (uniform peace whole worship.2 worship.1 h)

/-- I-II.102.3, ad 9. The reply distinguishes the rationale of the concession for required sacrifices from a voluntary occasion. Its separate hierarchy of male and female animals belongs to Aquinas’s natural philosophy. -/
theorem a_concession_for_a_poor_person_under_an_obligation_does_not_transfer_to_every_voluntary_peace_offering
    {R : Type}
    (requiredRite voluntaryPeace : R)
    (sometimesRequired admitsBird : R → Prop)
    (obligation : sometimesRequired requiredRite)
    (freeGift : ¬ sometimesRequired voluntaryPeace)
    (poverty : ∀ r, sometimesRequired r → admitsBird r)
    (peaceRule : ¬ admitsBird voluntaryPeace) :
    (admitsBird requiredRite ∧ ¬ admitsBird voluntaryPeace) ∧ requiredRite ≠ voluntaryPeace ∧ ¬ (∀ r, admitsBird r) := ⟨⟨poverty requiredRite obligation,peaceRule⟩,fun e => freeGift (e ▸ obligation),fun all => peaceRule (all voluntaryPeace)⟩

/-- I-II.102.3, arg. 10. The two cases are thanksgiving and a vow. Both belong to the same genus, and their periods of use differ. -/
theorem leviticus_seven_conflicts_with_a_rule_that_all_peace_offerings_have_one_time_limit
    {R : Type}
    (thanksgiving vow : R)
    (peace allowedTomorrow : R → Prop)
    (genus : peace thanksgiving ∧ peace vow)
    (times : ¬ allowedTomorrow thanksgiving ∧ allowedTomorrow vow) :
    ¬ (∀ a b, peace a → peace b → allowedTomorrow a → allowedTomorrow b) := fun all => times.1 (all vow thanksgiving genus.2 genus.1 times.2)

/-- I-II.102.3, ad 10. The stages of Aquinas’s order are divine majesty, committed fault, benefit received and benefit hoped for. Two peace offerings can therefore occupy different degrees of this order. -/
theorem a_received_good_and_a_hoped_for_good_give_different_degrees_of_obligation_within_the_same_genus_of_peace_offering
    {R C : Type}
    (thanksgiving vow : R)
    (received hoped : C)
    (peace : R → Prop)
    (cause : R → C)
    (prior : C → C → Prop)
    (species : peace thanksgiving ∧ peace vow)
    (benefit : cause thanksgiving = received ∧ cause vow = hoped)
    (orderDatum : prior received hoped)
    (strict : ∀ x, ¬ prior x x) :
    (peace thanksgiving ∧ peace vow ∧ prior (cause thanksgiving) (cause vow)) ∧ thanksgiving ≠ vow := by
  have h : prior (cause thanksgiving) (cause vow) := by simpa only [benefit.1,benefit.2] using orderDatum
  exact ⟨⟨species.1,species.2,h⟩,fun e => strict _ (e ▸ h)⟩

/-- I-II.102.3, arg. 11. The common description of all sins leaves the degree of fault and status of the offender unspecified. -/
theorem a_shared_aversion_from_god_determines_one_kind_of_offering_only_if_the_common_character_sets_the_entire_rule_of_reconciliation
    {F K : Type}
    (faultOne faultTwo : F)
    (turnsAway : F → Prop)
    (prescribed : F → K)
    (faults : turnsAway faultOne ∧ turnsAway faultTwo)
    (uniform : ∀ x y, turnsAway x → turnsAway y → prescribed x = prescribed y) :
    prescribed faultOne = prescribed faultTwo := uniform faultOne faultTwo faults.1 faults.2

/-- I-II.102.3, ad 11. Rabbi Moses’s account assigns the goat to idolatry and a calf to priestly ignorance. The example is about the relative esteem of kinds and the gravity of offenses in this reading. -/
theorem mosess_comparison_of_the_sin_offerings_reverses_the_supposed_order_from_graver_fault_to_more_esteemed_victim
    {F K : Type}
    (idolatry ignorance : F)
    (goat calf : K)
    (assigned : F → K)
    (graver : F → F → Prop)
    (lessEsteemed : K → K → Prop)
    (laws : assigned idolatry = goat ∧ assigned ignorance = calf)
    (gravity : graver idolatry ignorance)
    (esteem : lessEsteemed goat calf)
    (asymmetry : ∀ x y, lessEsteemed x y → ¬ lessEsteemed y x) :
    graver idolatry ignorance ∧ lessEsteemed (assigned idolatry) (assigned ignorance) ∧ ¬ (∀ x y, graver x y → lessEsteemed (assigned y) (assigned x)) := by
  have h : lessEsteemed (assigned idolatry) (assigned ignorance) := by simpa only [laws.1,laws.2] using esteem
  exact ⟨gravity,h,fun all => asymmetry _ _ h (all idolatry ignorance gravity)⟩

/-- I-II.102.3, arg. 12. The uniformity alleged for animals becomes an objection to distinct presentations of grain only by transferring it to the second class. -/
theorem a_common_form_for_animal_offerings_cannot_alone_supply_a_common_form_for_all_produce
    {F : Type}
    (ears loaf : F)
    (produce : F → Prop)
    (sameForm : F → F → Prop)
    (plantGifts : produce ears ∧ produce loaf)
    (transfer : ∀ x y, produce x → produce y → sameForm x y)
    (forms : ¬ sameForm ears loaf) :
    False := forms (transfer ears loaf plantGifts.1 plantGifts.2)

/-- I-II.102.3, ad 12. Aquinas proceeds from quadruped to bird, bread and flour or ears. The last alternative suffices for the giver who lacks the others. John 6 supplies his distinct Christological reading of bread. -/
theorem the_availability_of_flour_to_a_giver_without_bread_or_a_bird_preserves_a_possible_offering_at_the_end_of_the_poverty_scale
    {P G : Type}
    (poor : P)
    (beast bird bread flour : G)
    (has : P → G → Prop)
    (admitted : G → Prop)
    (resources : ¬ has poor beast ∧ ¬ has poor bird ∧ ¬ has poor bread ∧ has poor flour)
    (grainRule : admitted flour) :
    (∃ g, has poor g ∧ admitted g) ∧ ¬ (∀ g, has poor g → g = beast ∨ g = bird ∨ g = bread) := by
  refine ⟨⟨flour,resources.2.2.2,grainRule⟩,?_⟩
  intro all
  rcases all flour resources.2.2.2 with e | e | e
  · exact resources.1 (e ▸ resources.2.2.2)
  · exact resources.2.1 (e ▸ resources.2.2.2)
  · exact resources.2.2.1 (e ▸ resources.2.2.2)

/-- I-II.102.3, arg. 13. The objection universalizes the command to recognize the giver into a requirement to offer each product separately. -/
theorem acknowledging_every_gift_of_the_earth_requires_every_kind_to_be_presented_only_if_acknowledgment_demands_an_individual_offering
    {G : Type}
    (other : G)
    (received owesRecognition presented : G → Prop)
    (gift : received other)
    (acknowledgment : ∀ g, received g → owesRecognition g)
    (individual : ∀ g, owesRecognition g → presented g) :
    presented other := individual other (acknowledgment other gift)

/-- I-II.102.3, ad 13. Oil and salt share a practical heading. Their spiritual meanings are grace and knowledge. One division therefore cannot be recovered solely from the other. -/
theorem two_items_represent_the_same_ordinary_use_as_seasoning_and_different_spiritual_goods_in_the_typology
    {G U T : Type}
    (oil salt : G)
    (seasoning : U)
    (grace knowledge : T)
    (useOf : G → U)
    (figure : G → T)
    (practical : useOf oil = seasoning ∧ useOf salt = seasoning)
    (spiritual : figure oil = grace ∧ figure salt = knowledge)
    (different : grace ≠ knowledge) :
    (useOf oil = useOf salt ∧ figure oil ≠ figure salt) ∧ ¬ (∀ x y, useOf x = useOf y → figure x = figure y) := by
  have same := practical.1.trans practical.2.symm
  have diff := fun (e : figure oil = figure salt) => different (spiritual.1.symm.trans (e.trans spiritual.2))
  exact ⟨⟨same,diff⟩,fun all => diff (all oil salt same)⟩

/-- I-II.102.3, arg. 14. Sirach 24 compares the sweetness of the Spirit with honey. The objection gives this likeness precedence over every other ground for selection. -/
theorem sweetness_as_a_figure_of_the_spirit_would_require_honey_in_the_offering_only_if_every_resemblance_were_prescribed
    {G : Type}
    (honey : G)
    (resemblesSweetness required : G → Prop)
    (sirach : resemblesSweetness honey)
    (adequate : ∀ g, resemblesSweetness g → required g) :
    required honey := adequate honey sirach

/-- I-II.102.3, ad 14. The reply differentiates bodily pleasure from the sweetness of spirit, yeast from preserving salt, and the customary use of incense from the jealousy offering. -/
theorem the_ordinary_association_of_incense_with_devotion_leaves_a_reason_for_its_absence_from_an_offering_prompted_by_suspicion
    {R : Type}
    (ordinary jealousy : R)
    (proceedsFromDevotion employsIncense : R → Prop)
    (ordinaryDatum : proceedsFromDevotion ordinary ∧ employsIncense ordinary)
    (suspicion : ¬ proceedsFromDevotion jealousy)
    (significance : ∀ r, employsIncense r → proceedsFromDevotion r) :
    (employsIncense ordinary ∧ ¬ employsIncense jealousy) ∧ ordinary ≠ jealousy := ⟨⟨ordinaryDatum.2,fun h => suspicion (significance jealousy h)⟩,fun e => suspicion (e ▸ ordinaryDatum.1)⟩

/-- I-II.102.3, s. c.. Aquinas passes from the pleasing offering of Leviticus 1 and the association of divine love with wisdom in Wisdom 7 to the rationality of the ceremony. -/
theorem leviticuss_acceptable_offering_and_wisdoms_condition_on_divine_approval_supply_a_reason_for_the_rite
    {R : Type}
    (oblation : R)
    (accepted accordingToWisdom hasReason : R → Prop)
    (leviticus : accepted oblation)
    (readingOfWisdom : ∀ r, accepted r → accordingToWisdom r)
    (wisdom : ∀ r, accordingToWisdom r → hasReason r) :
    hasReason oblation := wisdom oblation (readingOfWisdom oblation leviticus)

/-- I-II.102.3, co.. David acknowledges that what the people give came first from God. Hebrews contrasts repeated offerings with the single self-offering of Christ. The earlier distinction of historical and figural reasons is applied to that common subject. -/
theorem the_acknowledgment_of_the_creator_and_the_relation_to_christs_single_offering_supply_two_grounded_readings_of_the_same_sacrifice
    {R : Type}
    (sacrifice : R)
    (worship figures literal figural returnedGift prefiguresChrist : R → Prop)
    (chronicles : returnedGift sacrifice)
    (recognition : ∀ r, returnedGift r → worship r)
    (hebrews : prefiguresChrist sacrifice)
    (typology : ∀ r, prefiguresChrist r → figures r)
    (historical : ∀ r, worship r → literal r)
    (figurative : ∀ r, figures r → figural r) :
    literal sacrifice ∧ figural sacrifice := by
  exact Aquinas.MoralRitualReasons.a_rite_can_admit_literal_and_figurative_reasons worship figures literal figural sacrifice ⟨recognition sacrifice chronicles,typology sacrifice hebrews⟩ historical figurative

end Aquinas.TheEndsAndDistinctionsOfMosaicOfferings
