theory Lombard_Firmament_And_Sabbath_Arguments
  imports Lombard_Matter_Light_And_Word_Arguments
begin

lemma affirming_upper_waters_leaves_their_mode_of_suspension_open:
  fixes bedan augustinian :: "'reading"
    and water solid drops :: "'reading \<Rightarrow> bool"
  assumes ice: "solid bedan"
    and vapor: "drops augustinian"
    and solidAccount: "\<forall>r. solid r \<longrightarrow> water r"
    and vaporAccount: "\<forall>r. drops r \<longrightarrow> water r"
    and alternatives: "\<not> solid augustinian \<and> \<not> drops bedan"
  shows "(water bedan \<and> water augustinian) \<and> (\<not> (\<forall>r. water r \<longrightarrow> solid r) \<and> \<not> (\<forall>r. water r \<longrightarrow> drops r))"
  using assms by metis

lemma a_firm_boundary_can_be_common_to_both_accounts_of_motion:
  fixes moving still :: "'reading"
    and limit turns :: "'reading \<Rightarrow> bool"
  assumes boundary: "limit moving \<and> limit still"
    and motion: "turns moving"
    and rest: "\<not> turns still"
  shows "\<not> (\<forall>r. limit r \<longrightarrow> turns r) \<and> \<not> (\<forall>r. limit r \<longrightarrow> \<not> turns r)"
  using assms by metis

lemma waters_joined_to_one_sea_form_one_connected_gathering:
  fixes ocean :: "'basin"
    and joins :: "'basin \<Rightarrow> 'basin \<Rightarrow> bool"
  assumes common: "\<forall>b. joins b ocean"
    and symmetric: "\<forall>x y. joins x y \<longrightarrow> joins y x"
    and transitive: "\<forall>x y z. joins x y \<longrightarrow> joins y z \<longrightarrow> joins x z"
  shows "\<forall>x y. joins x y"
  using assms by metis

lemma stellar_signs_dating_from_the_fourth_day_cannot_mark_the_earlier_first_light:
  fixes light sun :: "'luminary"
    and formed :: "'luminary \<Rightarrow> nat"
    and sunMark :: "nat \<Rightarrow> bool"
  assumes sequence: "formed light < formed sun"
    and requiresSun: "\<forall>t. sunMark t \<longrightarrow> formed sun \<le> t"
  shows "light \<noteq> sun \<and> \<not> sunMark (formed light)"
proof (rule conjI)
  show "light \<noteq> sun" by (rule a_light_made_before_the_sun_is_distinct_from_the_later_luminary[where light=light and sun=sun and formed=formed, OF sequence])
  show "\<not> sunMark (formed light)" using sequence requiresSun by (meson leD)
qed

lemma becoming_harmful_after_the_fall_does_not_date_the_creation_of_the_animal:
  fixes innocence fallen :: "'time"
    and existsAt harmful :: "'time \<Rightarrow> bool"
  assumes prior: "existsAt innocence"
    and safe: "\<not> harmful innocence"
    and later: "harmful fallen"
  shows "innocence \<noteq> fallen \<and> \<not> (\<forall>t. existsAt t \<longrightarrow> harmful t)"
  using assms by metis

lemma material_origin_and_actual_appearance_have_distinct_dates:
  fixes first later :: "'time"
    and potential actual :: "'time \<Rightarrow> bool"
  assumes seed: "potential first"
    and deferred: "\<not> actual first"
    and appearance: "actual later"
  shows "first \<noteq> later \<and> \<not> (\<forall>t. potential t \<longrightarrow> actual t)"
  using assms by metis

lemma successive_acts_of_narration_do_not_require_successive_acts_of_creation:
  fixes one two :: "'work"
    and told made :: "'work \<Rightarrow> 'time"
  assumes speech: "told one \<noteq> told two"
    and simultaneous: "made one = made two"
  shows "\<not> (\<forall>x y. told x \<noteq> told y \<longrightarrow> made x \<noteq> made y)"
  using assms by metis

lemma dedicating_an_existing_work_is_a_work_without_creating_a_new_kind:
  fixes blessing :: "'work"
    and dedicates onSeventh institutes :: "'work \<Rightarrow> bool"
  assumes sanctifying: "dedicates blessing"
    and dedication: "\<forall>w. dedicates w \<longrightarrow> onSeventh w"
    and rest: "\<forall>w. onSeventh w \<longrightarrow> \<not> institutes w"
  shows "\<exists>w. dedicates w \<and> onSeventh w \<and> \<not> institutes w"
  using assms by metis

lemma the_goodness_of_the_whole_can_include_an_order_that_no_member_has_in_isolation:
  fixes whole first second :: "'thing"
    and partOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and good :: "'thing \<Rightarrow> bool"
    and orderedTogether :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes memberOne: "partOf first whole"
    and memberTwo: "partOf second whole"
    and partsGood: "\<forall>x. partOf x whole \<longrightarrow> good x"
    and orderliness: "orderedTogether first second"
    and between: "\<forall>x. \<not> orderedTogether x x"
  shows "good first \<and> good second \<and> first \<noteq> second \<and> (\<exists>x y. partOf x whole \<and> partOf y whole \<and> orderedTogether x y)"
  using assms by metis

lemma continued_subsistence_of_any_created_kind_requires_continued_divine_sustaining_activity_on_the_stated_premise:
  fixes creatureKind :: "'kind"
    and sabbath :: "'stage"
    and subsists sustained established :: "'kind \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes existence: "subsists creatureKind sabbath"
    and dependence: "\<forall>k t. subsists k t \<longrightarrow> sustained k t"
    and rest: "\<forall>k. \<not> established k sabbath"
  shows "(sustained creatureKind sabbath \<and> \<not> established creatureKind sabbath) \<and> \<not> (\<forall>k. \<not> sustained k sabbath)"
  using assms by metis

lemma the_simultaneous_creation_reading_requires_both_initial_forms_and_later_formed_kinds:
  fixes heavens plants :: "'kind"
    and first later :: "'time"
    and material formed :: "'kind \<Rightarrow> 'time \<Rightarrow> bool"
  assumes stars: "formed heavens first"
    and seeds: "material plants first"
    and deferred: "\<not> formed plants first"
    and sprouting: "formed plants later"
  shows "first \<noteq> later \<and> heavens \<noteq> plants \<and> (\<exists>k. formed k first) \<and> (\<exists>k. material k first \<and> \<not> formed k first \<and> formed k later)"
proof -
  have stages: "first \<noteq> later \<and> \<not> (\<forall>t. material plants t \<longrightarrow> formed plants t)"
    by (rule material_origin_and_actual_appearance_have_distinct_dates[where first=first and later=later and potential="material plants" and actual="formed plants", OF seeds deferred sprouting])
  show ?thesis using stages stars seeds deferred sprouting by metis
qed

lemma the_crystal_analogy_tests_an_impossibility_claim_without_identifying_the_matter_of_the_firmament:
  fixes crystal firmament :: "'thing"
    and fromWater firm clear :: "'thing \<Rightarrow> bool"
  assumes exampleOrigin: "fromWater crystal"
    and exampleQuality: "firm crystal \<and> clear crystal"
    and targetQuality: "firm firmament \<and> clear firmament"
    and distinct: "firmament \<noteq> crystal"
  shows "\<not> (\<forall>x. fromWater x \<longrightarrow> \<not> (firm x \<and> clear x)) \<and> (\<exists>proposed::'thing \<Rightarrow> bool. proposed crystal \<and> \<not> proposed firmament \<and> firm firmament \<and> clear firmament)"
proof -
 have counter: "\<not> (\<forall>x. fromWater x \<longrightarrow> \<not> (firm x \<and> clear x))" using exampleOrigin exampleQuality by blast
 have openCase: "\<exists>proposed::'thing \<Rightarrow> bool. proposed crystal \<and> \<not> proposed firmament \<and> firm firmament \<and> clear firmament"
  by (rule exI[of _ "\<lambda>x. x = crystal"]; simp add: distinct targetQuality)
 show ?thesis using counter openCase by blast
qed

lemma knowledge_of_the_shape_of_heaven_does_not_require_scripture_to_teach_it_under_the_stated_saving_purpose:
  fixes shape :: "'question"
    and knownToAuthors taughtForSalvation servesSavingEnd :: "'question \<Rightarrow> bool"
  assumes knowledge: "knownToAuthors shape"
    and intention: "\<forall>x. taughtForSalvation x \<longrightarrow> servesSavingEnd x"
    and scope: "\<not> servesSavingEnd shape"
  shows "(knownToAuthors shape \<and> \<not> taughtForSalvation shape) \<and> \<not> (\<forall>x. knownToAuthors x \<longrightarrow> taughtForSalvation x) \<and> \<not> (\<forall>x. \<not> taughtForSalvation x \<longrightarrow> \<not> knownToAuthors x)"
  using assms by metis

lemma a_new_calendar_day_after_any_positive_number_of_weeks_has_the_same_position_in_the_seven_day_cycle:
  fixes day weeks :: "nat"
  assumes positive: "0 < weeks"
  shows "(day + 7 * weeks) mod 7 = day mod 7 \<and> day < day + 7 * weeks"
  using positive by simp

lemma reading_completion_as_recognition_of_an_already_finished_work_is_compatible_with_the_seventh_days_blessing:
  fixes blessing recognition :: "'work"
    and dedicates onSeventh institutes observesFinished :: "'work \<Rightarrow> bool"
  assumes sanctifying: "dedicates blessing"
    and dedication: "\<forall>w. dedicates w \<longrightarrow> onSeventh w"
    and rest: "\<forall>w. onSeventh w \<longrightarrow> \<not> institutes w"
    and observing: "observesFinished recognition"
    and seventh: "onSeventh recognition"
  shows "(\<exists>w. dedicates w \<and> onSeventh w \<and> \<not> institutes w) \<and> (observesFinished recognition \<and> \<not> institutes recognition) \<and> \<not> (\<forall>w. onSeventh w \<longrightarrow> institutes w)"
proof -
 have blessingCase: "\<exists>w. dedicates w \<and> onSeventh w \<and> \<not> institutes w"
 by (rule dedicating_an_existing_work_is_a_work_without_creating_a_new_kind[where blessing=blessing and dedicates=dedicates and onSeventh=onSeventh and institutes=institutes, OF sanctifying dedication rest])
 show ?thesis using blessingCase observing seventh rest by blast
qed

lemma an_account_of_where_upper_waters_came_from_does_not_choose_a_mechanism_for_their_suspension:
  fixes bedan augustinian :: "'reading"
    and fromRare water solid drops :: "'reading \<Rightarrow> bool"
  assumes both: "fromRare bedan \<and> fromRare augustinian"
    and ice: "solid bedan"
    and vapor: "drops augustinian"
    and solidAccount: "\<forall>r. solid r \<longrightarrow> water r"
    and vaporAccount: "\<forall>r. drops r \<longrightarrow> water r"
    and alternatives: "\<not> solid augustinian \<and> \<not> drops bedan"
  shows "(water bedan \<and> water augustinian) \<and> \<not> (\<forall>r. fromRare r \<longrightarrow> solid r) \<and> \<not> (\<forall>r. fromRare r \<longrightarrow> drops r)"
proof -
 have earlier: "(water bedan \<and> water augustinian) \<and> (\<not> (\<forall>r. water r \<longrightarrow> solid r) \<and> \<not> (\<forall>r. water r \<longrightarrow> drops r))"
   by (rule affirming_upper_waters_leaves_their_mode_of_suspension_open[where bedan=bedan and augustinian=augustinian and water=water and solid=solid and drops=drops, OF ice vapor solidAccount vaporAccount alternatives])
 show ?thesis using both alternatives earlier by blast
qed

lemma the_order_of_mosess_account_can_follow_material_origin_even_when_material_and_form_are_concreated:
  fixes material formed :: "'thing"
    and fromMaterial :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and made told :: "'thing \<Rightarrow> nat"
  assumes formation: "fromMaterial formed material"
    and asymmetry: "\<not> fromMaterial material formed"
    and concreation: "made material = made formed"
    and orderOfTelling: "told material < told formed"
  shows "(material \<noteq> formed \<and> made material = made formed) \<and> (told material < told formed \<and> \<not> (\<forall>x y. told x \<noteq> told y \<longrightarrow> made x \<noteq> made y)) \<and> \<not> (\<forall>x y. fromMaterial y x \<longrightarrow> made x < made y)"
proof -
 have origin: "(material \<noteq> formed \<and> made material = made formed) \<and> \<not> (\<forall>x y. fromMaterial y x \<longrightarrow> made x < made y)"
   by (rule origin_from_a_material_element_does_not_require_an_earlier_time_than_the_formed_thing[where material=material and formed=formed and fromMaterial=fromMaterial and made=made, OF formation asymmetry concreation])
 have early: "told material \<noteq> told formed" using orderOfTelling by auto
 have same: "made material = made formed" using origin by blast
 have wording: "\<not> (\<forall>x y. told x \<noteq> told y \<longrightarrow> made x \<noteq> made y)"
   by (rule successive_acts_of_narration_do_not_require_successive_acts_of_creation[where one=material and two=formed and told=told and made=made, OF early same])
 show ?thesis using origin orderOfTelling wording by blast
qed

lemma the_one_for_whom_the_world_is_prepared_can_be_described_last_while_holding_priority_in_dignity:
  fixes human world :: "'creature"
    and position :: "'creature \<Rightarrow> nat"
    and preparedFor governs preferred :: "'creature \<Rightarrow> 'creature \<Rightarrow> bool"
  assumes story: "position world < position human"
    and provision: "preparedFor world human"
    and office: "\<forall>x y. preparedFor y x \<longrightarrow> governs x y"
    and rank: "\<forall>x y. governs x y \<longrightarrow> preferred x y"
    and strict: "\<forall>x y. preferred x y \<longrightarrow> \<not> preferred y x"
  shows "governs human world \<and> preferred human world \<and> \<not> preferred world human \<and> \<not> (\<forall>x y. position x < position y \<longrightarrow> preferred x y)"
  using assms by metis

lemma preferring_the_six_day_reading_for_exposition_does_not_make_order_of_speech_decisive_for_time_of_creation:
  fixes one two :: "'work"
    and told made :: "'work \<Rightarrow> 'time"
    and successive simultaneous :: "'reading"
    and letterFavours widelyApproved taughtFirst compatible :: "'reading \<Rightarrow> bool"
  assumes ordered: "told one \<noteq> told two"
    and together: "made one = made two"
    and literal: "letterFavours successive"
    and received: "widelyApproved successive"
    and method: "\<forall>r. letterFavours r \<longrightarrow> widelyApproved r \<longrightarrow> taughtFirst r"
    and alternative: "compatible simultaneous"
    and distinct: "successive \<noteq> simultaneous"
  shows "taughtFirst successive \<and> (\<exists>r. compatible r \<and> r \<noteq> successive) \<and> \<not> (\<forall>x y. told x \<noteq> told y \<longrightarrow> made x \<noteq> made y)"
proof -
 note distinction = successive_acts_of_narration_do_not_require_successive_acts_of_creation[where one=one and two=two and told=told and made=made, OF ordered together]
 show ?thesis using distinction literal received method alternative distinct by blast
qed

lemma an_ordered_contrast_can_commend_a_good_without_making_the_evil_used_for_comparison_a_good_nature:
  fixes health wound :: "'object"
    and positiveCreatedGood goodInItself orderedWith morePraised privation :: "'object \<Rightarrow> bool"
  assumes created: "positiveCreatedGood health"
    and good: "\<forall>x. positiveCreatedGood x \<longrightarrow> goodInItself x"
    and defect: "privation wound"
    and noSubstance: "\<forall>x. privation x \<longrightarrow> \<not> goodInItself x"
    and place: "orderedWith wound"
    and comparison: "\<forall>x. orderedWith x \<longrightarrow> privation x \<longrightarrow> morePraised health"
  shows "(goodInItself health \<and> morePraised health) \<and> (orderedWith wound \<and> \<not> goodInItself wound) \<and> \<not> (\<forall>x. orderedWith x \<longrightarrow> goodInItself x)"
  using assms by metis

lemma the_division_of_the_waters_requires_a_middle_boundary_but_its_identification_with_the_starry_heaven_adds_a_premise:
  fixes low air stars upper :: "nat"
  assumes levels: "low < air \<and> air < stars \<and> stars < upper"
  shows "(low < air \<and> air < upper) \<and> (low < stars \<and> stars < upper) \<and> \<not> (\<forall>h. low < h \<longrightarrow> h < upper \<longrightarrow> h = stars)"
  using levels by auto

lemma either_added_capacity_or_a_smaller_occupied_volume_can_allow_the_gathered_waters_to_fit:
  fixes initialSpace originalVolume newSpace compactVolume :: "nat"
  assumes noRoom: "initialSpace < originalVolume"
    and basin: "originalVolume \<le> newSpace"
    and condensation: "compactVolume \<le> initialSpace"
  shows "(originalVolume \<le> newSpace \<and> initialSpace < newSpace) \<and> (compactVolume \<le> initialSpace \<and> compactVolume < originalVolume)"
  using assms by linarith

lemma the_exposure_of_the_earth_and_its_new_fitness_for_growth_are_distinct_effects_of_the_gathering:
  fixes sodden dry :: "'stage"
    and uncovered saturated visible suitable :: "'stage \<Rightarrow> bool"
  assumes beforeDrying: "uncovered sodden \<and> saturated sodden"
    and afterDrying: "uncovered dry \<and> \<not> saturated dry"
    and appearance: "\<forall>t. uncovered t \<longrightarrow> visible t"
    and unsuitable: "\<forall>t. saturated t \<longrightarrow> \<not> suitable t"
    and prepared: "\<forall>t. uncovered t \<longrightarrow> \<not> saturated t \<longrightarrow> suitable t"
  shows "(visible sodden \<and> \<not> suitable sodden) \<and> (visible dry \<and> suitable dry) \<and> \<not> (\<forall>t. visible t \<longrightarrow> suitable t)"
  using assms by metis

lemma connection_of_the_waters_into_one_gathering_does_not_decide_between_bedes_two_accounts_of_the_space_they_occupy:
  fixes ocean :: "'basin"
    and joins :: "'basin \<Rightarrow> 'basin \<Rightarrow> bool"
    and initialSpace originalVolume newSpace compactVolume :: "nat"
  assumes noRoom: "initialSpace < originalVolume"
    and basin: "originalVolume \<le> newSpace"
    and condensation: "compactVolume \<le> initialSpace"
    and common: "\<forall>x. joins x ocean"
    and symmetric: "\<forall>x y. joins x y \<longrightarrow> joins y x"
    and transitive: "\<forall>x y z. joins x y \<longrightarrow> joins y z \<longrightarrow> joins x z"
  shows "(\<forall>x y. joins x y) \<and> (originalVolume \<le> newSpace \<and> initialSpace < newSpace) \<and> (compactVolume \<le> initialSpace \<and> compactVolume < originalVolume)"
proof -
 note geometry = either_added_capacity_or_a_smaller_occupied_volume_can_allow_the_gathered_waters_to_fit[where initialSpace=initialSpace and originalVolume=originalVolume and newSpace=newSpace and compactVolume=compactVolume, OF noRoom basin condensation]
 note unity = waters_joined_to_one_sea_form_one_connected_gathering[where ocean=ocean and joins=joins, OF common symmetric transitive]
 show ?thesis using unity geometry by blast
qed

lemma the_three_days_of_adornment_can_furnish_four_distinct_regions_because_air_and_water_receive_their_ornaments_on_one_day:
  fixes heaven air water earth :: "'region"
    and adorned :: "'region \<Rightarrow> nat"
  assumes first: "adorned heaven = 4"
    and middle: "adorned air = 5 \<and> adorned water = 5"
    and last: "adorned earth = 6"
    and different: "air \<noteq> water"
  shows "(adorned heaven < adorned air \<and> adorned water < adorned earth) \<and> (air \<noteq> water \<and> adorned air = adorned water) \<and> \<not> (\<forall>x y. adorned x = adorned y \<longrightarrow> x = y)"
proof -
 have order: "adorned heaven < adorned air \<and> adorned water < adorned earth" using first middle last by simp
 have sameDay: "adorned air = adorned water" using middle by simp
 have collision: "\<not> (\<forall>x y. adorned x = adorned y \<longrightarrow> x = y)" using sameDay different by blast
 show ?thesis using order different sameDay collision by blast
qed

lemma birds_and_fish_share_an_origin_and_day_without_thereby_having_the_same_region_of_habitation:
  fixes heaven air water earth :: "'region"
    and adorned :: "'region \<Rightarrow> nat"
    and bird fish :: "'creature"
    and origin dwelling :: "'creature \<Rightarrow> 'region"
  assumes first: "adorned heaven = 4"
    and middle: "adorned air = 5 \<and> adorned water = 5"
    and last: "adorned earth = 6"
    and different: "air \<noteq> water"
    and commonSource: "origin bird = water \<and> origin fish = water"
    and habitats: "dwelling bird = air \<and> dwelling fish = water"
  shows "(origin bird = origin fish \<and> dwelling bird \<noteq> dwelling fish) \<and> (adorned (dwelling bird) = adorned (dwelling fish)) \<and> \<not> (\<forall>x. origin x = dwelling x)"
proof -
 note regions = the_three_days_of_adornment_can_furnish_four_distinct_regions_because_air_and_water_receive_their_ornaments_on_one_day[where heaven=heaven and air=air and water=water and earth=earth and adorned=adorned, OF first middle last different]
 have separate: "dwelling bird \<noteq> dwelling fish" using habitats different by simp
 have time: "adorned (dwelling bird) = adorned (dwelling fish)" using regions habitats by simp
 have birdCase: "origin bird \<noteq> dwelling bird" using commonSource habitats different by simp
 show ?thesis using commonSource separate time birdCase by metis
qed

lemma origin_from_earth_and_an_earthly_habitation_do_not_make_the_earth_the_end_of_human_creation:
  fixes human :: "'creature"
    and earth heaven :: "'place"
    and origin dwelling endOf :: "'creature \<Rightarrow> 'place"
  assumes madeFrom: "origin human = earth"
    and dwells: "dwelling human = earth"
    and endGiven: "endOf human = heaven"
    and different: "earth \<noteq> heaven"
  shows "(origin human = dwelling human \<and> endOf human \<noteq> dwelling human) \<and> \<not> (\<forall>x. origin x = dwelling x \<longrightarrow> endOf x = dwelling x)"
  using assms by metis

lemma augustines_milder_night_can_serve_the_night_worker_and_the_animal_that_cannot_tolerate_sunlight:
  fixes primitive sun :: "'luminary"
    and formed :: "'luminary \<Rightarrow> nat"
    and early later :: "'time"
    and night totalDarkness starlit :: "'time \<Rightarrow> bool"
    and worker animal :: "'creature"
    and canUseNightlight enduresSunlight needsNightWork :: "'creature \<Rightarrow> bool"
  assumes earlyLight: "formed primitive < formed sun"
    and both: "night early \<and> night later"
    and starless: "totalDarkness early"
    and laterStars: "starlit later"
    and illumination: "\<forall>t. starlit t \<longrightarrow> \<not> totalDarkness t"
    and labor: "needsNightWork worker"
    and benefit: "\<forall>c. needsNightWork c \<longrightarrow> canUseNightlight c"
    and temperate: "canUseNightlight animal"
    and sunHurts: "\<not> enduresSunlight animal"
  shows "(night later \<and> \<not> totalDarkness later) \<and> (canUseNightlight worker \<and> canUseNightlight animal \<and> \<not> enduresSunlight animal) \<and> \<not> (\<forall>c. canUseNightlight c \<longrightarrow> enduresSunlight c)"
proof -
 note darkness = the_early_night_without_stars_and_the_later_star_lit_night_block_an_identification_of_night_with_total_darkness[where firstLight=primitive and sun=sun and formed=formed and early=early and later=later and night=night and totalDarkness=totalDarkness and starlit=starlit, OF earlyLight both starless laterStars illumination]
 show ?thesis using darkness labor benefit temperate sunHurts by blast
qed

lemma the_precedence_of_heavens_adornment_uses_both_its_prior_formation_and_the_rank_assigned_to_it:
  fixes heaven other :: "'region"
    and formed furnished :: "'region \<Rightarrow> nat"
    and surpasses :: "'region \<Rightarrow> 'region \<Rightarrow> bool"
  assumes earlier: "formed heaven < formed other"
    and rank: "surpasses heaven other"
    and strict: "\<forall>x y. surpasses x y \<longrightarrow> \<not> surpasses y x"
    and sequence: "\<forall>x y. formed x < formed y \<longrightarrow> surpasses x y \<longrightarrow> furnished x < furnished y"
  shows "(furnished heaven < furnished other \<and> \<not> surpasses other heaven) \<and> \<not> (furnished other < furnished heaven) \<and> heaven \<noteq> other"
proof -
 have order: "furnished heaven < furnished other" using earlier rank sequence by blast
 have reverse: "\<not> furnished other < furnished heaven" using order by simp
 have different: "heaven \<noteq> other" using earlier by auto
 show ?thesis using order reverse different strict rank by blast
qed

lemma the_two_readings_of_genesis_change_the_day_named_for_completion_while_leaving_the_day_of_rest_fixed:
  fixes greek hebrew :: "'reading"
    and sixth seventh :: "'day"
    and completes rests :: "'reading \<Rightarrow> 'day"
  assumes different: "sixth \<noteq> seventh"
    and sixthText: "completes greek = sixth"
    and seventhText: "completes hebrew = seventh"
    and cessation: "rests greek = seventh \<and> rests hebrew = seventh"
  shows "(rests greek = rests hebrew \<and> completes greek \<noteq> completes hebrew) \<and> (completes hebrew = rests hebrew \<and> completes greek \<noteq> rests greek) \<and> greek \<noteq> hebrew"
  using assms by metis

lemma the_seventh_day_reading_can_include_a_blessing_of_what_was_already_complete_in_its_kinds_on_the_sixth:
  fixes blessing :: "'work"
    and dedicates onSeventh institutes :: "'work \<Rightarrow> bool"
    and belongToWhole completeBySixth :: "'kind \<Rightarrow> bool"
  assumes sanctifying: "dedicates blessing"
    and dedication: "\<forall>w. dedicates w \<longrightarrow> onSeventh w"
    and rest: "\<forall>w. onSeventh w \<longrightarrow> \<not> institutes w"
    and finished: "\<forall>k. belongToWhole k \<longrightarrow> completeBySixth k"
  shows "(\<forall>k. belongToWhole k \<longrightarrow> completeBySixth k) \<and> (\<exists>w. dedicates w \<and> onSeventh w \<and> \<not> institutes w) \<and> \<not> (\<forall>w. onSeventh w \<longrightarrow> institutes w)"
proof -
 note seventhWork = dedicating_an_existing_work_is_a_work_without_creating_a_new_kind[where blessing=blessing and dedicates=dedicates and onSeventh=onSeventh and institutes=institutes, OF sanctifying dedication rest]
 show ?thesis using seventhWork finished by blast
qed

lemma the_builders_departure_from_a_standing_house_does_not_model_the_creators_withdrawal_from_a_subsisting_creature:
  fixes creature house :: "'thing"
    and seventh :: "'stage"
    and subsists sustained established attendedByBuilder :: "'thing \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes existence: "subsists creature seventh"
    and dependence: "\<forall>k t. subsists k t \<longrightarrow> sustained k t"
    and cessation: "\<forall>k. \<not> established k seventh"
    and building: "subsists house seventh"
    and departs: "\<not> attendedByBuilder house seventh"
  shows "(sustained creature seventh \<and> \<not> established creature seventh) \<and> (subsists house seventh \<and> \<not> attendedByBuilder house seventh) \<and> \<not> (\<forall>k. subsists k seventh \<longrightarrow> attendedByBuilder k seventh) \<and> \<not> (\<forall>k. \<not> sustained k seventh)"
proof -
 note divine = continued_subsistence_of_any_created_kind_requires_continued_divine_sustaining_activity_on_the_stated_premise[where creatureKind=creature and sabbath=seventh and subsists=subsists and sustained=sustained and established=established, OF existence dependence cessation]
 show ?thesis using divine building departs by blast
qed

lemma the_unceasing_acclamation_in_revelation_illustrates_rest_with_respect_to_a_specified_work:
  fixes creatures creator :: "'agent"
    and praise institute govern :: "'work"
    and continues restsFrom :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
  assumes cry: "continues creatures praise"
    and lexical: "\<forall>a w. restsFrom a w \<longleftrightarrow> \<not> continues a w"
    and noNew: "\<not> continues creator institute"
    and gospel: "continues creator govern"
  shows "(\<not> restsFrom creatures praise \<and> restsFrom creator institute \<and> \<not> restsFrom creator govern) \<and> institute \<noteq> govern \<and> \<not> (\<forall>a w v. restsFrom a w \<longrightarrow> restsFrom a v)"
  using assms by metis

lemma hugh_derives_the_known_goodness_of_the_firmament_even_when_the_days_narrative_omits_the_verdict:
  fixes second :: "'day"
    and divineWork good knowsGood recorded :: "'day \<Rightarrow> bool"
  assumes creation: "divineWork second"
    and goodness: "\<forall>d. divineWork d \<longrightarrow> good d"
    and knowledge: "\<forall>d. good d \<longrightarrow> knowsGood d"
    and silent: "\<not> recorded second"
  shows "(good second \<and> knowsGood second \<and> \<not> recorded second) \<and> \<not> (\<forall>d. knowsGood d \<longrightarrow> recorded d) \<and> \<not> (\<forall>d. good d \<longrightarrow> recorded d)"
proof -
 note result = second_day_refutes_goodness_only_if_expressly_named[where second=second and divineWork=divineWork and good=good and explicitVerdict=recorded, OF creation goodness silent]
 have known: "knowsGood second" using result knowledge by blast
 show ?thesis using result known silent by blast
qed

lemma the_silence_to_which_the_numerical_reading_applies_is_present_in_the_hebrew_but_absent_from_the_greek_text_of_day_two:
  fixes hebrew greek :: "'witness"
    and second :: "'day"
    and divineWork good knowsGood symbolicDay :: "'day \<Rightarrow> bool"
    and records occasion :: "'witness \<Rightarrow> 'day \<Rightarrow> bool"
  assumes creation: "divineWork second"
    and goodness: "\<forall>d. divineWork d \<longrightarrow> good d"
    and knowledge: "\<forall>d. good d \<longrightarrow> knowsGood d"
    and hebrewText: "\<not> records hebrew second"
    and greekText: "records greek second"
    and two: "symbolicDay second"
    and reading: "\<forall>w d. occasion w d \<longleftrightarrow> symbolicDay d \<and> \<not> records w d"
  shows "(good second \<and> knowsGood second) \<and> (occasion hebrew second \<and> \<not> occasion greek second) \<and> hebrew \<noteq> greek \<and> \<not> (\<forall>w. symbolicDay second \<longrightarrow> occasion w second)"
proof -
 note known = hugh_derives_the_known_goodness_of_the_firmament_even_when_the_days_narrative_omits_the_verdict[where second=second and divineWork=divineWork and good=good and knowsGood=knowsGood and recorded="records hebrew", OF creation goodness knowledge hebrewText]
 have he: "occasion hebrew second" using reading two hebrewText by blast
 have gr: "\<not> occasion greek second" using reading greekText by blast
 have witnesses: "hebrew \<noteq> greek" using hebrewText greekText by blast
 show ?thesis using known he gr witnesses two by blast
qed

lemma in_hughs_figure_a_good_created_work_can_signify_later_evil_acts_known_to_god_and_rejected_in_judgment:
  fixes firmament laterDeed :: "'work"
    and good bad known approved :: "'work \<Rightarrow> bool"
    and signifies :: "'work \<Rightarrow> 'work \<Rightarrow> bool"
  assumes createdGood: "good firmament"
    and later: "bad laterDeed"
    and opposed: "\<forall>w. good w \<longrightarrow> \<not> bad w"
    and typology: "signifies firmament laterDeed"
    and wisdom: "\<forall>w. bad w \<longrightarrow> known w"
    and rejectsEvil: "\<forall>w. bad w \<longrightarrow> \<not> approved w"
  shows "(good firmament \<and> \<not> bad firmament \<and> signifies firmament laterDeed) \<and> (known laterDeed \<and> \<not> approved laterDeed) \<and> \<not> (\<forall>x y. signifies x y \<longrightarrow> bad y \<longrightarrow> bad x) \<and> \<not> (\<forall>w. known w \<longrightarrow> approved w)"
  using assms by metis

end
