theory Sacred_Places_The_Suitability_Of_Materials_And_The_Form_Of_The_Rite
  imports The_Time_Of_The_Event_And_The_Time_Of_Its_Fruit
begin

lemma the_outside_location_in_hebrews_would_preclude_indoor_celebration_if_representation_required_identical_surroundings:
  fixes celebration passion :: "'e"
    and outside :: "'e \<Rightarrow> bool"
    and represents :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "outside passion"
    "represents celebration passion"
    "\<forall> a e. represents a e \<longrightarrow> outside e \<longrightarrow> outside a"
  shows "outside celebration"
  using assms by blast

lemma the_house_figure_and_the_open_setting_of_the_passion_can_both_express_the_geographical_scope_of_the_church:
  fixes house world church :: "'s"
    and signifies :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and outsideGate :: "'s \<Rightarrow> bool"
  assumes "signifies house church"
    "signifies world church"
    "outsideGate world \<and> \<not> outsideGate house"
  shows "(signifies house church \<and> signifies world church) \<and> \<not> (\<forall> x y. signifies x church \<longrightarrow> signifies y church \<longrightarrow> (outsideGate x \<longleftrightarrow> outsideGate y))"
  using assms by blast

lemma the_upper_room_and_the_apostolic_households_supply_a_counterexample_if_the_rule_about_dedicated_places_is_claimed_for_every_period:
  fixes upperRoom :: "'l"
    and used dedicated :: "'l \<Rightarrow> bool"
  assumes "used upperRoom"
    "\<not> dedicated upperRoom"
  shows "\<not> (\<forall> l. used l \<longrightarrow> dedicated l)"
  using assms by blast

lemma a_dedicated_altar_can_stand_without_a_dedicated_house_although_a_dedicated_house_presupposes_an_altar:
  fixes place :: "'l"
    and dedicatedBuilding hasAltar necessity episcopalLeave permitted :: "'l \<Rightarrow> bool"
  assumes "necessity place"
    "episcopalLeave place"
    "hasAltar place"
    "\<not> dedicatedBuilding place"
    "\<forall> p. dedicatedBuilding p \<longrightarrow> hasAltar p"
    "\<forall> p. necessity p \<longrightarrow> episcopalLeave p \<longrightarrow> hasAltar p \<longrightarrow> permitted p"
  shows "(permitted place \<and> \<not> dedicatedBuilding place) \<and> (\<forall> p. dedicatedBuilding p \<longrightarrow> hasAltar p) \<and> \<not> (\<forall> p. hasAltar p \<longrightarrow> dedicatedBuilding p)"
  using assms by blast

lemma the_futility_objection_assumes_that_the_only_purpose_of_consecrating_an_object_is_grace_in_the_object_itself:
  fixes altar :: "'o"
    and capable personallyReceivesGrace hasPurpose :: "'o \<Rightarrow> bool"
  assumes "\<not> capable altar"
    "\<forall> x. personallyReceivesGrace x \<longrightarrow> capable x"
    "\<forall> x. hasPurpose x \<longrightarrow> personallyReceivesGrace x"
  shows "\<not> hasPurpose altar"
  using assms by blast

lemma fitness_for_worship_in_a_dedicated_place_and_devotion_in_a_person_can_supply_an_end_without_grace_in_the_stone:
  fixes place :: "'l"
    and devout careless :: "'p"
    and dedicated fit receivesGrace :: "'l \<Rightarrow> bool"
    and reverent disposed :: "'p \<Rightarrow> bool"
  assumes "dedicated place"
    "\<forall> l. dedicated l \<longrightarrow> fit l"
    "\<not> receivesGrace place"
    "reverent devout"
    "\<forall> p. fit place \<longrightarrow> reverent p \<longrightarrow> disposed p"
    "\<not> disposed careless"
  shows "(fit place \<and> \<not> receivesGrace place) \<and> disposed devout \<and> \<not> (\<forall> p. fit place \<longrightarrow> disposed p)"
  using assms by blast

lemma a_commemoration_restricted_to_divine_works_would_exclude_dedication_if_human_and_divine_agency_were_mutually_exclusive:
  fixes dedication :: "'a"
    and byMinister divineWork anniversary :: "'a \<Rightarrow> bool"
  assumes "byMinister dedication"
    "\<forall> a. byMinister a \<longrightarrow> \<not> divineWork a"
    "\<forall> a. anniversary a \<longrightarrow> divineWork a"
  shows "\<not> anniversary dedication"
  using assms by blast

lemma the_altar_and_the_house_have_distinct_representative_grounds_for_an_anniversary_kept_by_the_same_church:
  fixes altar house :: "'a"
    and christHoliness churchHoliness solemn :: "'a \<Rightarrow> bool"
  assumes "christHoliness altar"
    "churchHoliness house"
    "\<forall> a. christHoliness a \<or> churchHoliness a \<longrightarrow> solemn a"
  shows "solemn altar \<and> solemn house"
  using assms by blast

lemma the_materials_of_old_altars_challenge_an_exclusive_stone_rule_only_if_the_new_rite_must_retain_every_material_allowed_by_the_type:
  fixes wood :: "'m"
    and permittedOld stone permittedNew :: "'m \<Rightarrow> bool"
  assumes "permittedOld wood"
    "\<not> stone wood"
    "\<forall> m. permittedOld m \<longrightarrow> permittedNew m"
  shows "\<not> (\<forall> m. permittedNew m \<longrightarrow> stone m)"
  using assms by blast

lemma stone_can_serve_both_the_rock_figure_and_the_widespread_use_of_new_altars_without_making_every_old_material_obligatory:
  fixes stone wood :: "'m"
    and figuresRock sound accessible oldAllowed suitable :: "'m \<Rightarrow> bool"
  assumes "figuresRock stone"
    "sound stone \<and> accessible stone"
    "\<forall> m. figuresRock m \<longrightarrow> sound m \<longrightarrow> accessible m \<longrightarrow> suitable m"
    "oldAllowed wood"
    "\<not> figuresRock wood"
  shows "suitable stone \<and> \<not> (\<forall> m. oldAllowed m \<longrightarrow> figuresRock m)"
  using assms by blast

lemma the_stone_tomb_would_determine_the_chalices_material_only_if_a_vessel_had_to_copy_the_material_of_what_it_represents:
  fixes tomb chalice :: "'o"
    and stone :: "'m"
    and material :: "'o \<Rightarrow> 'm"
    and represents :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "material tomb = stone"
    "represents chalice tomb"
    "\<forall> x y. represents x y \<longrightarrow> material x = material y"
  shows "material chalice = stone"
  using assms by metis

lemma a_symbolically_apt_material_can_lack_the_ordinary_fitness_required_of_a_cup_for_its_contents:
  fixes stone wood :: "'m"
    and resemblesTomb fragile porous admitted :: "'m \<Rightarrow> bool"
  assumes "resemblesTomb stone"
    "fragile stone"
    "porous wood"
    "\<forall> m. admitted m \<longrightarrow> \<not> fragile m \<and> \<not> porous m"
  shows "(\<not> admitted stone \<and> \<not> admitted wood) \<and> \<not> (\<forall> m. resemblesTomb m \<longrightarrow> admitted m)"
  using assms by blast

lemma the_argument_for_silk_requires_gold_and_silk_to_be_chosen_by_a_common_rule_of_maximal_price:
  fixes gold silk :: "'m"
    and precious prescribed :: "'m \<Rightarrow> bool"
  assumes "precious gold \<and> prescribed gold"
    "precious silk"
    "\<forall> m n. prescribed m \<longrightarrow> precious m \<longrightarrow> precious n \<longrightarrow> prescribed n"
  shows "prescribed silk"
  using assms by blast

lemma the_linen_burial_cloth_supplies_a_safe_resemblance_where_using_stone_for_the_chalice_would_not:
  fixes linen stone :: "'m"
    and resembles safe selectedForFigure :: "'m \<Rightarrow> bool"
  assumes "resembles linen \<and> resembles stone"
    "safe linen \<and> \<not> safe stone"
    "\<forall> m. selectedForFigure m \<longleftrightarrow> (resembles m \<and> safe m)"
  shows "(selectedForFigure linen \<and> \<not> selectedForFigure stone) \<and> \<not> (\<forall> m. resembles m \<longrightarrow> selectedForFigure m)"
  using assms by blast

lemma the_political_analogy_would_make_the_sacrament_void_if_every_violation_of_a_ministerial_statute_invalidated_the_act:
  fixes rite :: "'a"
    and omitsStatute adequate valid :: "'a \<Rightarrow> bool"
  assumes "omitsStatute rite"
    "adequate rite"
    "\<forall> a. omitsStatute a \<longrightarrow> \<not> valid a"
  shows "adequate rite \<and> \<not> valid rite"
  using assms by blast

lemma the_form_matter_and_intention_of_consecration_can_be_present_while_the_minister_breaks_a_rule_governing_its_use:
  fixes act :: "'a"
    and byPriest matter words intent observesAncillaries valid licit :: "'a \<Rightarrow> bool"
  assumes "byPriest act"
    "matter act"
    "words act"
    "intent act"
    "\<not> observesAncillaries act"
    "\<forall> a. byPriest a \<longrightarrow> matter a \<longrightarrow> words a \<longrightarrow> intent a \<longrightarrow> valid a"
    "\<forall> a. licit a \<longrightarrow> observesAncillaries a"
  shows "(valid act \<and> \<not> licit act) \<and> \<not> (\<forall> a. valid a \<longrightarrow> observesAncillaries a)"
  using assms by blast

lemma the_matthaean_promise_and_the_churchs_act_of_ordering_are_two_premises_in_the_appeal_to_christs_authority:
  fixes assembled :: "'a"
    and inName present orders warranted :: "'a \<Rightarrow> bool"
  assumes "inName assembled"
    "\<forall> a. inName a \<longrightarrow> present a"
    "orders assembled"
    "\<forall> a. present a \<longrightarrow> orders a \<longrightarrow> warranted a"
  shows "warranted assembled"
  using assms by blast

lemma the_reverence_due_to_the_one_contained_and_the_holiness_received_by_the_people_are_distinct_terms_of_dedication:
  fixes vessel :: "'o"
    and christ people :: "'p"
    and dedicated reverent figuresHoliness :: "'o \<Rightarrow> bool"
    and honors depicts :: "'o \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "dedicated vessel"
    "\<forall> x. dedicated x \<longrightarrow> reverent x"
    "\<forall> x. dedicated x \<longrightarrow> figuresHoliness x"
    "\<forall> x. reverent x \<longrightarrow> honors x christ"
    "\<forall> x. figuresHoliness x \<longrightarrow> depicts x people"
  shows "honors vessel christ \<and> depicts vessel people"
proof -
  have h: "reverent vessel \<and> figuresHoliness vessel" by (rule the_consecration_of_ritual_objects_can_signify_the_sanctification_of_the_faithful[where vessel=vessel and consecratedSetApart=dedicated and showsReverence=reverent and figuresSanctification=figuresHoliness, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

end
