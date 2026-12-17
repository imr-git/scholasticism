import Scholasticism.Aquinas.PossessionAsAMeansAndTwoSensesOfAvariceDisputed

namespace Aquinas.TheGravityOfAvariceAndTheKindOfPleasureSoughtDisputed

/-- II-II.118.4, arg. 1. The objector connects the inclusion of avarice in Romans 1 with the judgment of death. The reply restricts the description under which a case falls within the list. -/
theorem the_universal_inference_from_romans_requires_the_list_of_grave_faults_to_classify_every_instance_of_avarice
    {A : Type}
    (avaricious underJudgment grave : A → Prop)
    (unrestricted : ∀ a, avaricious a → underJudgment a)
    (death : ∀ a, underJudgment a → grave a) :
    ∀ a, avaricious a → grave a := fun a h => death a (unrestricted a h)

/-- II-II.118.4, arg. 2. The objection cites Basil concerning the hungry, naked and needy. The universal conclusion presupposes that all instances of retention under discussion are injuries of the same kind. -/
theorem basils_judgment_about_retaining_goods_reaches_the_argument_only_where_another_is_injured
    {A : Type}
    (retention wrongsNeighbor grave : A → Prop)
    (extensionRule : ∀ a, retention a → wrongsNeighbor a)
    (charity : ∀ a, wrongsNeighbor a → grave a) :
    ∀ a, retention a → grave a := fun a h => charity a (extensionRule a h)

/-- II-II.118.4, arg. 3. The objector links desire for wealth to darkness of soul and darkness to loss of grace. The decisive question is the extent of the first attribution. -/
theorem chrysostoms_image_of_darkness_implies_grave_fault_under_the_reading_that_it_entails_loss_of_grace
    {A : Type}
    (desiresWealth spiritualDarkness mortal : A → Prop)
    (chrysostomReading : ∀ a, desiresWealth a → spiritualDarkness a)
    (lossOfGrace : ∀ a, spiritualDarkness a → mortal a) :
    ∀ a, desiresWealth a → mortal a := fun a h => lossOfGrace a (chrysostomReading a h)

/-- II-II.118.4, s. c.. The contrary cites the Gloss on 1 Corinthians 3. Its interpretation of material built on a standing foundation supplies an instance in which disordered worldly solicitude remains compatible with salvation through fire. -/
theorem the_gloss_on_pauls_wood_hay_and_stubble_supplies_a_case_of_worldliness_that_retains_the_foundation
    {A : Type}
    (worldlyAttachment retainsFoundation mortal : A → Prop)
    (act : A)
    (gloss : worldlyAttachment act ∧ retainsFoundation act)
    (foundation : ∀ a, retainsFoundation a → ¬ mortal a) :
    ∃ a, worldlyAttachment a ∧ ¬ mortal a := ⟨act,gloss.1,foundation act gloss.2⟩

/-- II-II.118.4, ad 1. Aquinas grants that the grave form of avarice belongs in the list. An instance of attachment retaining charity makes this restricted reading consistent with a venial instance. -/
theorem a_grave_example_in_pauls_list_does_not_assign_the_same_gravity_to_every_instance_of_a_name
    {A : Type}
    (avarice preservesCharity mortal : A → Prop)
    (lesser : A)
    (attachment : avarice lesser)
    (foundation : preservesCharity lesser)
    (incompatible : ∀ a, mortal a → ¬ preservesCharity a) :
    ¬ (∀ a, avarice a → mortal a) := fun h => incompatible lesser (h lesser attachment) foundation

/-- II-II.118.4, ad 2. Aquinas reads Basil under a debt of distribution arising in necessity or superabundance. The theorem on alms establishes the case in which urgent need, lack of other assistance, and a surplus concur under the stated precept. -/
theorem basils_case_can_involve_an_obligation_where_goods_are_available_and_the_needy_person_lacks_other_aid
    {P G : Type}
    (urgent lacksOtherAid : P → Prop)
    (surplus : G → Prop)
    (dutyToGive : G → P → Prop)
    (person : P)
    (goods : G)
    (need : urgent person)
    (unsupported : lacksOtherAid person)
    (available : surplus goods)
    (command : ∀ g p, surplus g → urgent p → lacksOtherAid p → dutyToGive g p) :
    ∃ g, surplus g ∧ dutyToGive g person := Aquinas.CharityAndAlms.an_unmet_extreme_need_can_make_assistance_obligatory urgent lacksOtherAid surplus dutyToGive person goods need unsupported available command

/-- II-II.118.4, ad 3. The reply identifies darkness in the proper sense with preferring love of possessions to divine love. The article’s argument traces the severity through a willingness to act against that higher good. -/
theorem the_strong_reading_of_spiritual_darkness_applies_when_the_love_of_wealth_displaces_charity
    {A : Type}
    (wealthPreferred willingToWrong grave : A → Prop)
    (desire : A)
    (preference : wealthPreferred desire)
    (choice : ∀ a, wealthPreferred a → willingToWrong a)
    (gravity : ∀ a, willingToWrong a → grave a) :
    grave desire := Aquinas.AvariceAndWealth.preference_for_wealth_over_charity_grounds_gravity_in_the_case_of_attachment wealthPreferred willingToWrong grave desire preference choice gravity

/-- II-II.118.5, arg. 1. The objection cites Sirach 10 and Cicero on being subject to money. The inference to the gravest sin assumes that the degradation emphasized by these texts supplies the exhaustive standard. -/
theorem the_superlatives_in_sirach_and_cicero_would_rank_avarice_highest_only_if_the_measure_of_baseness_were_the_measure_of_gravity
    {A : Type}
    (basestOrientation gravestFault : A → Prop)
    (avarice : A)
    (texts : basestOrientation avarice)
    (transfer : ∀ a, basestOrientation a → gravestFault a) :
    gravestFault avarice := transfer avarice texts

/-- II-II.118.5, arg. 2. The argument transfers Augustine’s severe judgment to avarice in particular. It requires the cupidity referred to in the premise to be precisely love of wealth. -/
theorem the_appeal_to_augustines_poison_of_charity_requires_taking_cupidity_in_its_special_sense
    {A : Type}
    (cupidity mostOpposedToCharity gravest : A → Prop)
    (avarice : A)
    (identification : cupidity avarice)
    (augustineReading : ∀ a, cupidity a → mostOpposedToCharity a)
    (criterion : ∀ a, mostOpposedToCharity a → gravest a) :
    gravest avarice := criterion avarice (augustineReading avarice identification)

/-- II-II.118.5, arg. 3. The objector compares avarice with sin against the Holy Spirit in terms of incurability. The inference assumes the same explanation and measure of gravity wherever a cure is difficult. -/
theorem the_argument_from_difficulty_of_cure_identifies_two_different_explanations_of_resistance_to_a_remedy
    {A : Type}
    (difficultToCure maximalGravity : A → Prop)
    (avarice : A)
    (aristotle : difficultToCure avarice)
    (comparison : ∀ a, difficultToCure a → maximalGravity a) :
    maximalGravity avarice := comparison avarice aristotle

/-- II-II.118.5, arg. 4. The objection uses Ephesians 5 on the service of idols. The transition from the comparison to equal moral gravity requires a premise about the respect of the likeness. -/
theorem the_argument_from_ephesians_requires_a_comparison_with_idolatry_to_preserve_its_gravity
    {A : Type}
    (likeInService : A → A → Prop)
    (gravity : A → Nat)
    (avarice idolatry : A)
    (ephesians : likeInService avarice idolatry)
    (measure : ∀ a b, likeInService a b → gravity a = gravity b) :
    gravity avarice = gravity idolatry := measure avarice idolatry ephesians

/-- II-II.118.5, s. c.. The contrary adduces Proverbs 6 regarding adultery and theft, with the latter counted as an instance of avarice. The result concerns the judgment that every instance of avarice would be maximal. -/
theorem the_comparison_in_proverbs_supplies_a_fault_graver_than_the_specified_avaricious_act
    {A : Type}
    (avaricious : A → Prop)
    (graver : A → A → Prop)
    (theft adultery : A)
    (property : avaricious theft)
    (proverbs : graver adultery theft) :
    ¬ (∀ a b, avaricious a → ¬ graver b a) := fun h => h theft adultery property proverbs

/-- II-II.118.5, ad 1. Aquinas reads Sirach and Cicero as considering the low good to which someone submits. The earlier distinction in the answer exposes why such a judgment alone need not rank cases by the greater good damaged. -/
theorem the_lowliness_of_the_good_pursued_and_the_greatness_of_the_good_lost_can_rank_cases_differently
    {A : Type}
    (lowerEnd damagesGreaterGood : A → A → Prop)
    (avarice other : A)
    (desire : lowerEnd avarice other)
    (greaterLoss : damagesGreaterGood other avarice)
    (asymmetry : ∀ a b, damagesGreaterGood a b → ¬ damagesGreaterGood b a) :
    ¬ (∀ a b, lowerEnd a b → damagesGreaterGood a b) := Aquinas.AvariceAndWealth.lowliness_of_the_good_desired_does_not_rank_every_sin_by_gravity lowerEnd damagesGreaterGood avarice other desire greaterLoss asymmetry

/-- II-II.118.5, ad 2. Aquinas reads the poison of charity as attachment to any temporal good for which the divine good is despised. The earlier distinction of general and strict avarice then applies. -/
theorem augustines_general_cupidity_can_include_a_temporal_attachment_outside_strict_love_of_wealth
    {A : Type}
    (inordinateTemporal seeksWealth strictAvarice : A → Prop)
    (attachment : A)
    (disorder : inordinateTemporal attachment)
    (nonmonetary : ¬ seeksWealth attachment)
    (specification : ∀ a, strictAvarice a → seeksWealth a) :
    ∃ a, inordinateTemporal a ∧ ¬ strictAvarice a := Aquinas.PossessionAsAMeansAndTwoSensesOfAvariceDisputed.something_purchasable_can_be_desired_for_honor_or_pleasure_without_being_desired_as_wealth inordinateTemporal seeksWealth strictAvarice attachment disorder nonmonetary specification

/-- II-II.118.5, ad 3. The reply distinguishes contempt of the means of healing from vulnerability through a sense of need. In the latter case persistent danger and deliberate contempt need not coincide. -/
theorem difficulty_of_cure_arising_from_need_does_not_establish_contempt_for_the_remedy
    {A : Type}
    (difficultToCure fromVulnerability rejectsRemedy : A → Prop)
    (desire : A)
    (need : fromVulnerability desire)
    (consequence : ∀ a, fromVulnerability a → difficultToCure a)
    (noContempt : ¬ rejectsRemedy desire) :
    ¬ (∀ a, difficultToCure a → rejectsRemedy a) := fun h => noContempt (h desire (consequence desire need))

/-- II-II.118.5, ad 4. Aquinas identifies the common feature underlying Ephesians 5 as submission to a creature. The point of the analogy permits that common feature while distinguishing the relation of worship. -/
theorem attachment_to_a_created_good_for_use_and_offering_it_divine_worship_are_different_relations
    {A : Type}
    (submitsToCreature worshipsCreature : A → Prop)
    (avarice idolatry : A)
    (attachment : submitsToCreature avarice)
    (worship : submitsToCreature idolatry ∧ worshipsCreature idolatry)
    (useOnly : ¬ worshipsCreature avarice) :
    (∃ a, submitsToCreature a ∧ worshipsCreature a) ∧ (∃ a, submitsToCreature a ∧ ¬ worshipsCreature a) := ⟨⟨idolatry,worship⟩,⟨avarice,attachment,useOnly⟩⟩

/-- II-II.118.6, arg. 1. The first objection takes the material object of avarice to determine its classification. The reply asks where the pleasure terminates. -/
theorem an_external_corporeal_object_excludes_a_spiritual_fault_only_if_the_material_object_fixes_the_kind_of_pleasure
    {A : Type}
    (bodilyObject spiritualFault : A → Prop)
    (desire : A)
    (wealth : bodilyObject desire)
    (assumedRule : ∀ a, spiritualFault a → ¬ bodilyObject a) :
    ¬ spiritualFault desire := fun h => assumedRule desire h wealth

/-- II-II.118.6, arg. 2. The objector treats a perceived bodily need as settling the classification. Its inference presupposes that an origin in bodily need makes the vice carnal. -/
theorem the_argument_from_a_bodily_origin_requires_the_starting_point_to_determine_the_kind_of_the_act
    {A : Type}
    (bodilyOrigin carnal : A → Prop)
    (desire : A)
    (origin : bodilyOrigin desire)
    (classification : ∀ a, bodilyOrigin a → carnal a) :
    carnal desire := classification desire origin

/-- II-II.118.6, arg. 3. The objector treats Chrysostom’s comparison with the afflicted figure in Mark 5 as a transfer of bodily disturbance. The reply reads the actual point of comparison differently. -/
theorem the_comparison_in_chrysostom_would_classify_the_fault_by_bodily_distress_only_under_a_particular_reading
    {A : Type}
    (comparedWithAfflicted bodilyDistress carnal : A → Prop)
    (avarice : A)
    (chrysostom : comparedWithAfflicted avarice)
    (interpretation : ∀ a, comparedWithAfflicted a → bodilyDistress a)
    (classification : ∀ a, bodilyDistress a → carnal a) :
    carnal avarice := classification avarice (interpretation avarice chrysostom)

/-- II-II.118.6, s. c.. The contrary cites Gregory’s Moralia. The classification is attributed to his list, while the article’s answer argues for it from the kind of delight. -/
theorem gregorys_list_classifies_avarice_under_spiritual_vices
    {V : Type}
    (inSpiritualList treatedAsSpiritual : V → Prop)
    (avarice : V)
    (gregory : inSpiritualList avarice)
    (reading : ∀ v, inSpiritualList v → treatedAsSpiritual v) :
    treatedAsSpiritual avarice := reading avarice gregory

/-- II-II.118.6, ad 1. Aquinas locates the pleasure in awareness that one possesses the wealth. The earlier classification by the term of delight therefore coexists with a corporeal object. -/
theorem delight_in_the_knowledge_of_ownership_can_be_spiritual_in_its_term_while_the_thing_owned_is_bodily
    {A : Type}
    (bodilyObject awareness cognitionTerm spiritual : A → Prop)
    (delight : A)
    (thing : bodilyObject delight)
    (possession : awareness delight)
    (apprehension : ∀ a, awareness a → cognitionTerm a)
    (rule : ∀ a, cognitionTerm a → spiritual a) :
    bodilyObject delight ∧ spiritual delight := ⟨thing,Aquinas.AvariceAndWealth.delight_in_knowing_oneself_a_possessor_is_intellectual_in_its_term awareness cognitionTerm spiritual delight possession apprehension rule⟩

/-- II-II.118.6, ad 2. Aquinas explicitly appeals to the principle that a movement is specified by its term. The general form shows why sharing the same sort of starting condition cannot guarantee identity of species. -/
theorem two_motions_with_a_common_origin_can_be_specified_by_different_termini
    {A O T K : Type}
    (origin : A → O)
    (terminus : A → T)
    (classify : T → K)
    (first second : A)
    (sameOrigin : origin first = origin second)
    (differentKinds : classify (terminus first) ≠ classify (terminus second)) :
    ¬ (∀ a b, origin a = origin b → classify (terminus a) = classify (terminus b)) := fun h => differentKinds (h first second sameOrigin)

/-- II-II.118.6, ad 3. Aquinas reads Chrysostom as contrasting what is thrown off in Mark 5 and what is excessively accumulated. A comparison drawn from opposite descriptions does not entail identity of those descriptions. -/
theorem chrysostoms_comparison_can_run_by_contrast_between_divesting_and_overburdening
    {A : Type}
    (divests burdens : A → Prop)
    (gospel avaricious : A)
    (mark : divests gospel)
    (difference : ¬ divests avaricious)
    (excess : burdens avaricious) :
    divests gospel ∧ burdens avaricious ∧ gospel ≠ avaricious := ⟨mark,excess,fun h => difference (h ▸ mark)⟩

end Aquinas.TheGravityOfAvariceAndTheKindOfPleasureSoughtDisputed
