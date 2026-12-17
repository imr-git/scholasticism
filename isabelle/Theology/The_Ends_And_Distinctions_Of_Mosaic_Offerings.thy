theory The_Ends_And_Distinctions_Of_Mosaic_Offerings
  imports Why_An_Instituted_Sign_Can_Have_Historical_And_Figural_Reasons
begin

lemma the_psalms_denial_of_divine_need_excludes_a_sacrifice_of_food_if_its_sole_point_is_to_nourish_the_recipient:
  fixes bread :: "'g"
    and suitable neededForNourishment :: "'g \<Rightarrow> bool"
  assumes "\<not> neededForNourishment bread"
    "\<forall> g. suitable g \<longrightarrow> neededForNourishment g"
  shows "\<not> suitable bread"
  using assms by blast

lemma a_donors_recognition_and_a_figure_of_redemption_can_give_food_a_ritual_purpose_in_the_absence_of_divine_need:
  fixes offering :: "'g"
    and acknowledgesCreator figuresRedemption neededByGod purposeful :: "'g \<Rightarrow> bool"
  assumes "acknowledgesCreator offering"
    "figuresRedemption offering"
    "\<not> neededByGod offering"
    "\<forall> g. acknowledgesCreator g \<or> figuresRedemption g \<longrightarrow> purposeful g"
  shows "(purposeful offering \<and> \<not> neededByGod offering \<and> figuresRedemption offering) \<and> \<not> (\<forall> g. purposeful g \<longrightarrow> neededByGod g)"
  using assms by blast

lemma an_unlisted_kind_superior_to_a_listed_animal_tests_the_rule_that_intrinsic_rank_alone_governs_the_divine_gift:
  fixes ram other :: "'k"
    and listed :: "'k \<Rightarrow> bool"
    and nobler :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "listed ram \<and> \<not> listed other"
    "nobler other ram"
  shows "\<not> (\<forall> a b. listed a \<longrightarrow> nobler b a \<longrightarrow> listed b)"
  using assms by blast

lemma the_one_lamb_can_teach_corrected_desire_and_represent_christian_innocence_under_two_different_respects:
  fixes lamb :: "'k"
    and correctedDesire innocence :: "'m"
    and moralType christologicalType :: "'k \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "moralType lamb correctedDesire"
    "christologicalType lamb innocence"
    "correctedDesire \<noteq> innocence"
  shows "(\<exists> k. moralType k correctedDesire \<and> christologicalType k innocence) \<and> \<not> (\<forall> k x y. moralType k x \<longrightarrow> christologicalType k y \<longrightarrow> x = y)"
  using assms by metis

lemma the_human_dominion_extended_to_fish_would_include_them_in_offerings_on_a_rule_of_unrestricted_eligibility:
  fixes fish bird :: "'k"
    and entrusted eligible :: "'k \<Rightarrow> bool"
  assumes "entrusted fish \<and> entrusted bird"
    "\<forall> k. entrusted k \<longrightarrow> eligible k"
  shows "eligible fish \<and> eligible bird"
  using assms by blast

lemma dominion_over_fish_and_birds_leaves_open_a_different_judgment_about_availability_for_presentation:
  fixes fish bird :: "'k"
    and entrusted available eligible :: "'k \<Rightarrow> bool"
  assumes "entrusted fish \<and> entrusted bird"
    "\<not> available fish"
    "eligible bird"
    "\<forall> k. eligible k \<longrightarrow> available k"
  shows "(entrusted fish \<and> \<not> eligible fish) \<and> available bird \<and> \<not> (\<forall> k. entrusted k \<longrightarrow> eligible k)"
  using assms by blast

lemma the_inference_from_young_pigeons_to_young_turtledoves_requires_age_to_be_preserved_by_the_substitution:
  fixes pigeon turtledove :: "'k"
    and offersYoung :: "'k \<Rightarrow> bool"
    and interchangeable :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "interchangeable pigeon turtledove"
    "offersYoung pigeon"
    "\<forall> a b. interchangeable a b \<longrightarrow> offersYoung a \<longrightarrow> offersYoung b"
  shows "offersYoung turtledove"
  using assms by blast

lemma a_single_rule_to_offer_the_better_bird_yields_opposite_age_selections_when_the_two_species_are_ranked_differently:
  fixes pigeon turtledove :: "'k"
    and young mature :: "'a"
    and best :: "'k \<Rightarrow> 'a"
    and prescribed :: "'k \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "best pigeon = young"
    "best turtledove = mature"
    "young \<noteq> mature"
    "\<forall> k a. prescribed k a \<longleftrightarrow> a = best k"
  shows "(prescribed pigeon young \<and> prescribed turtledove mature) \<and> \<not> prescribed turtledove young"
  using assms by metis

lemma reading_the_living_oblation_in_romans_as_a_condition_on_every_bodily_offering_excludes_the_ancient_victim:
  fixes body victim :: "'g"
    and living acceptable :: "'g \<Rightarrow> bool"
  assumes "acceptable body \<and> living body"
    "\<not> living victim"
    "\<forall> g. acceptable g \<longrightarrow> living g"
  shows "acceptable body \<and> \<not> acceptable victim"
  using assms by blast

lemma the_expiatory_sign_of_an_animals_death_and_the_living_persons_offering_have_distinct_subjects:
  fixes person victim :: "'g"
    and destructionOfFault passion :: "'t"
    and living :: "'g \<Rightarrow> bool"
    and signifies :: "'g \<Rightarrow> 't \<Rightarrow> bool"
  assumes "living person"
    "\<not> living victim"
    "signifies victim destructionOfFault"
    "signifies victim passion"
  shows "(signifies victim destructionOfFault \<and> signifies victim passion) \<and> person \<noteq> victim \<and> \<not> (\<forall> x y. signifies x y \<longrightarrow> living x)"
  using assms by metis

lemma sameness_of_the_endpoint_would_make_all_ritual_forms_equivalent_only_if_their_manner_had_no_independent_bearing:
  fixes prescribed other :: "'r"
    and endpoint :: "'r \<Rightarrow> 'e"
    and fit :: "'r \<Rightarrow> bool"
  assumes "endpoint prescribed = endpoint other"
    "fit prescribed"
    "\<forall> x y. endpoint x = endpoint y \<longrightarrow> fit x \<longrightarrow> fit y"
  shows "fit other"
  using assms by blast

lemma the_aim_of_reducing_suffering_supplies_a_reason_for_a_determinate_form_beyond_its_common_endpoint:
  fixes gentler other :: "'r"
    and endpoint :: "'r \<Rightarrow> 'e"
    and minimizesDistress fitsMercy :: "'r \<Rightarrow> bool"
  assumes "endpoint gentler = endpoint other"
    "minimizesDistress gentler \<and> \<not> minimizesDistress other"
    "\<forall> r. fitsMercy r \<longleftrightarrow> minimizesDistress r"
  shows "endpoint gentler = endpoint other \<and> fitsMercy gentler \<and> \<not> fitsMercy other"
  using assms by blast

lemma the_exclusion_of_a_blemish_is_inconsistent_with_accepting_a_mortal_victim_only_if_all_roads_to_corruption_have_one_status:
  fixes blemished sound :: "'k"
    and subjectToCorruption accepted :: "'k \<Rightarrow> bool"
  assumes "subjectToCorruption blemished \<and> subjectToCorruption sound"
    "accepted sound"
    "\<forall> x y. subjectToCorruption x \<longrightarrow> subjectToCorruption y \<longrightarrow> accepted x \<longrightarrow> accepted y"
  shows "accepted blemished"
  using assms by blast

lemma a_rule_against_presenting_what_is_held_in_contempt_can_distinguish_two_equally_mortal_animals:
  fixes sound blemished :: "'k"
    and mortal heldInContempt fit :: "'k \<Rightarrow> bool"
  assumes "mortal sound \<and> mortal blemished"
    "fit sound"
    "heldInContempt blemished"
    "\<forall> k. heldInContempt k \<longrightarrow> \<not> fit k"
  shows "(mortal sound \<and> fit sound) \<and> (mortal blemished \<and> \<not> fit blemished) \<and> \<not> (\<forall> k. mortal k \<longrightarrow> fit k)"
  using assms by blast

lemma the_association_of_the_altar_with_a_shared_meal_supplies_no_particular_portion_without_an_added_rule_of_distribution:
  fixes giver :: "'p"
    and sharesAltar takesEveryPortion receivesReserved :: "'p \<Rightarrow> bool"
  assumes "sharesAltar giver"
    "\<forall> p. sharesAltar p \<longrightarrow> takesEveryPortion p"
    "\<forall> p. takesEveryPortion p \<longrightarrow> receivesReserved p"
  shows "receivesReserved giver"
  using assms by blast

datatype mosaic_offering = MosaicWhole | OrdinarySin | PriestlySin | CommunalSin | MosaicPeace
datatype mosaic_share = ShareAltar | SharePriest | ShareGiver
fun mosaic_shares :: "mosaic_offering \<Rightarrow> mosaic_share list" where
  "mosaic_shares MosaicWhole = [ShareAltar]"
| "mosaic_shares OrdinarySin = [ShareAltar, SharePriest]"
| "mosaic_shares PriestlySin = [ShareAltar]"
| "mosaic_shares CommunalSin = [ShareAltar]"
| "mosaic_shares MosaicPeace = [ShareAltar, SharePriest, ShareGiver]"

lemma the_three_distributions_of_the_mosaic_offerings_and_the_two_exceptions_to_priestly_participation_identify_the_peace_offering_as_the_givers_meal:
  "length (mosaic_shares OrdinarySin) = 2 \<and> length (mosaic_shares MosaicPeace) = 3 \<and>
   mosaic_shares PriestlySin = mosaic_shares MosaicWhole \<and> mosaic_shares CommunalSin = mosaic_shares MosaicWhole \<and>
   (\<forall>s. ShareGiver \<in> set (mosaic_shares s) \<longleftrightarrow> s = MosaicPeace)"
proof -
  have each: "\<And>s. ShareGiver \<in> set (mosaic_shares s) \<longleftrightarrow> s = MosaicPeace"
    by (case_tac s; simp)
  then show ?thesis by simp
qed
lemma a_uniform_rule_for_rites_honoring_god_would_transfer_the_whole_offerings_exclusion_to_the_peace_offering:
  fixes whole peace :: "'r"
    and honors allowsFemale :: "'r \<Rightarrow> bool"
  assumes "honors whole \<and> honors peace"
    "\<not> allowsFemale whole"
    "\<forall> a b. honors a \<longrightarrow> honors b \<longrightarrow> allowsFemale a \<longrightarrow> allowsFemale b"
  shows "\<not> allowsFemale peace"
  using assms by blast

lemma a_concession_for_a_poor_person_under_an_obligation_does_not_transfer_to_every_voluntary_peace_offering:
  fixes requiredRite voluntaryPeace :: "'r"
    and sometimesRequired admitsBird :: "'r \<Rightarrow> bool"
  assumes "sometimesRequired requiredRite"
    "\<not> sometimesRequired voluntaryPeace"
    "\<forall> r. sometimesRequired r \<longrightarrow> admitsBird r"
    "\<not> admitsBird voluntaryPeace"
  shows "(admitsBird requiredRite \<and> \<not> admitsBird voluntaryPeace) \<and> requiredRite \<noteq> voluntaryPeace \<and> \<not> (\<forall> r. admitsBird r)"
  using assms by metis

lemma leviticus_seven_conflicts_with_a_rule_that_all_peace_offerings_have_one_time_limit:
  fixes thanksgiving vow :: "'r"
    and peace allowedTomorrow :: "'r \<Rightarrow> bool"
  assumes "peace thanksgiving \<and> peace vow"
    "\<not> allowedTomorrow thanksgiving \<and> allowedTomorrow vow"
  shows "\<not> (\<forall> a b. peace a \<longrightarrow> peace b \<longrightarrow> allowedTomorrow a \<longrightarrow> allowedTomorrow b)"
  using assms by blast

lemma a_received_good_and_a_hoped_for_good_give_different_degrees_of_obligation_within_the_same_genus_of_peace_offering:
  fixes thanksgiving vow :: "'r"
    and received hoped :: "'c"
    and peace :: "'r \<Rightarrow> bool"
    and cause :: "'r \<Rightarrow> 'c"
    and prior :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "peace thanksgiving \<and> peace vow"
    "cause thanksgiving = received \<and> cause vow = hoped"
    "prior received hoped"
    "\<forall> x. \<not> prior x x"
  shows "(peace thanksgiving \<and> peace vow \<and> prior (cause thanksgiving) (cause vow)) \<and> thanksgiving \<noteq> vow"
  using assms by metis

lemma a_shared_aversion_from_god_determines_one_kind_of_offering_only_if_the_common_character_sets_the_entire_rule_of_reconciliation:
  fixes faultOne faultTwo :: "'f"
    and turnsAway :: "'f \<Rightarrow> bool"
    and prescribed :: "'f \<Rightarrow> 'k"
  assumes "turnsAway faultOne \<and> turnsAway faultTwo"
    "\<forall> x y. turnsAway x \<longrightarrow> turnsAway y \<longrightarrow> prescribed x = prescribed y"
  shows "prescribed faultOne = prescribed faultTwo"
  using assms by blast

lemma mosess_comparison_of_the_sin_offerings_reverses_the_supposed_order_from_graver_fault_to_more_esteemed_victim:
  fixes idolatry ignorance :: "'f"
    and goat calf :: "'k"
    and assigned :: "'f \<Rightarrow> 'k"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and lessEsteemed :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "assigned idolatry = goat \<and> assigned ignorance = calf"
    "graver idolatry ignorance"
    "lessEsteemed goat calf"
    "\<forall> x y. lessEsteemed x y \<longrightarrow> \<not> lessEsteemed y x"
  shows "graver idolatry ignorance \<and> lessEsteemed (assigned idolatry) (assigned ignorance) \<and> \<not> (\<forall> x y. graver x y \<longrightarrow> lessEsteemed (assigned y) (assigned x))"
  using assms by metis

lemma a_common_form_for_animal_offerings_cannot_alone_supply_a_common_form_for_all_produce:
  fixes ears loaf :: "'f"
    and produce :: "'f \<Rightarrow> bool"
    and sameForm :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "produce ears \<and> produce loaf"
    "\<forall> x y. produce x \<longrightarrow> produce y \<longrightarrow> sameForm x y"
    "\<not> sameForm ears loaf"
  shows "False"
  using assms by blast

lemma the_availability_of_flour_to_a_giver_without_bread_or_a_bird_preserves_a_possible_offering_at_the_end_of_the_poverty_scale:
  fixes poor :: "'p"
    and beast bird bread flour :: "'g"
    and has :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and admitted :: "'g \<Rightarrow> bool"
  assumes "\<not> has poor beast \<and> \<not> has poor bird \<and> \<not> has poor bread \<and> has poor flour"
    "admitted flour"
  shows "(\<exists> g. has poor g \<and> admitted g) \<and> \<not> (\<forall> g. has poor g \<longrightarrow> g = beast \<or> g = bird \<or> g = bread)"
  using assms by metis

lemma acknowledging_every_gift_of_the_earth_requires_every_kind_to_be_presented_only_if_acknowledgment_demands_an_individual_offering:
  fixes other :: "'g"
    and received owesRecognition presented :: "'g \<Rightarrow> bool"
  assumes "received other"
    "\<forall> g. received g \<longrightarrow> owesRecognition g"
    "\<forall> g. owesRecognition g \<longrightarrow> presented g"
  shows "presented other"
  using assms by blast

lemma two_items_represent_the_same_ordinary_use_as_seasoning_and_different_spiritual_goods_in_the_typology:
  fixes oil salt :: "'g"
    and seasoning :: "'u"
    and grace knowledge :: "'t"
    and useOf :: "'g \<Rightarrow> 'u"
    and figure :: "'g \<Rightarrow> 't"
  assumes "useOf oil = seasoning \<and> useOf salt = seasoning"
    "figure oil = grace \<and> figure salt = knowledge"
    "grace \<noteq> knowledge"
  shows "(useOf oil = useOf salt \<and> figure oil \<noteq> figure salt) \<and> \<not> (\<forall> x y. useOf x = useOf y \<longrightarrow> figure x = figure y)"
  using assms by metis

lemma sweetness_as_a_figure_of_the_spirit_would_require_honey_in_the_offering_only_if_every_resemblance_were_prescribed:
  fixes honey :: "'g"
    and resemblesSweetness required :: "'g \<Rightarrow> bool"
  assumes "resemblesSweetness honey"
    "\<forall> g. resemblesSweetness g \<longrightarrow> required g"
  shows "required honey"
  using assms by blast

lemma the_ordinary_association_of_incense_with_devotion_leaves_a_reason_for_its_absence_from_an_offering_prompted_by_suspicion:
  fixes ordinary jealousy :: "'r"
    and proceedsFromDevotion employsIncense :: "'r \<Rightarrow> bool"
  assumes "proceedsFromDevotion ordinary \<and> employsIncense ordinary"
    "\<not> proceedsFromDevotion jealousy"
    "\<forall> r. employsIncense r \<longrightarrow> proceedsFromDevotion r"
  shows "(employsIncense ordinary \<and> \<not> employsIncense jealousy) \<and> ordinary \<noteq> jealousy"
  using assms by metis

lemma leviticuss_acceptable_offering_and_wisdoms_condition_on_divine_approval_supply_a_reason_for_the_rite:
  fixes oblation :: "'r"
    and accepted accordingToWisdom hasReason :: "'r \<Rightarrow> bool"
  assumes "accepted oblation"
    "\<forall> r. accepted r \<longrightarrow> accordingToWisdom r"
    "\<forall> r. accordingToWisdom r \<longrightarrow> hasReason r"
  shows "hasReason oblation"
  using assms by blast

lemma the_acknowledgment_of_the_creator_and_the_relation_to_christs_single_offering_supply_two_grounded_readings_of_the_same_sacrifice:
  fixes sacrifice :: "'r"
    and worship figures literal figural returnedGift prefiguresChrist :: "'r \<Rightarrow> bool"
  assumes "returnedGift sacrifice"
    "\<forall> r. returnedGift r \<longrightarrow> worship r"
    "prefiguresChrist sacrifice"
    "\<forall> r. prefiguresChrist r \<longrightarrow> figures r"
    "\<forall> r. worship r \<longrightarrow> literal r"
    "\<forall> r. figures r \<longrightarrow> figural r"
  shows "literal sacrifice \<and> figural sacrifice"
proof -
  have ends: "worship sacrifice \<and> figures sacrifice" using assms(1-4) by blast
  show ?thesis by (rule a_rite_can_admit_literal_and_figurative_reasons[where servesWorship=worship and signifiesChrist=figures and rite=sacrifice, OF ends assms(5,6)])
qed

end
