theory Lombard_Matter_Light_And_Word_Arguments
  imports Lombard_Missions_And_Guardians_Arguments
begin

lemma lack_of_a_differentiated_form_need_not_leave_matter_without_any_form:
  fixes matter :: "'subject"
    and mixture arrangement :: "'form"
    and hasForm :: "'subject \<Rightarrow> 'form \<Rightarrow> bool"
  assumes initial: "hasForm matter mixture"
    and undifferentiated: "\<not> hasForm matter arrangement"
  shows "(\<exists>f. hasForm matter f) \<and> mixture \<noteq> arrangement"
proof (rule conjI)
  show "\<exists>f. hasForm matter f" using initial by blast
  show "mixture \<noteq> arrangement"
    by (rule form_in_one_respect_coexists_with_an_absence_of_form_in_another[where angel=matter and nature=mixture and confirmation=arrangement and hasForm=hasForm, OF initial undifferentiated])
qed

lemma one_material_origin_is_compatible_with_successive_differentiation:
  fixes first second :: "'work"
    and materialAt distinctAt :: "'work \<Rightarrow> 'time"
  assumes together: "materialAt first = materialAt second"
    and successive: "distinctAt first \<noteq> distinctAt second"
  shows "\<not> (\<forall>x y. materialAt x = materialAt y \<longrightarrow> distinctAt x = distinctAt y)"
  using assms by metis

lemma the_first_day_can_begin_without_a_dawn_ending_a_previous_day:
  fixes first :: "'day"
    and earlier :: "'day \<Rightarrow> 'day \<Rightarrow> bool"
    and opensWithDawn :: "'day \<Rightarrow> bool"
  assumes firstDay: "\<forall>d. \<not> earlier d first"
    and boundary: "\<forall>d. opensWithDawn d \<longrightarrow> (\<exists>previous. earlier previous d)"
  shows "\<not> opensWithDawn first"
  using assms by metis

lemma a_light_made_before_the_sun_is_distinct_from_the_later_luminary:
  fixes light sun :: "'luminary"
    and formed :: "'luminary \<Rightarrow> nat"
  assumes sequence: "formed light < formed sun"
  shows "light \<noteq> sun"
using sequence by auto

lemma a_shared_creative_work_does_not_reverse_the_sons_personal_origin:
  fixes father son :: "'person"
    and creation :: "'work"
    and acts :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes paternal: "acts father creation"
    and filial: "acts son creation"
    and origin: "fromPerson son father"
    and underived: "\<not> fromPerson father son"
  shows "(acts father creation \<and> acts son creation) \<and> \<not> (\<forall>a b. fromPerson a b \<longrightarrow> fromPerson b a)"
  using assms by metis

lemma one_material_origin_can_be_named_by_distinct_future_products:
  fixes earth water :: "'word"
    and matter :: "'thing"
    and customary genesis :: "'word \<Rightarrow> 'thing"
  assumes distinct: "customary earth \<noteq> customary water"
    and first: "genesis earth = matter"
    and second: "genesis water = matter"
  shows "earth \<noteq> water \<and> genesis earth = genesis water"
  using assms by metis

lemma the_spiritual_reading_identifies_one_angelic_nature_under_the_contrasting_descriptions_of_darkness_and_light:
  fixes before after :: "'stage"
    and subject :: "'stage \<Rightarrow> 'creature"
    and unformed formed calledDark calledLight :: "'stage \<Rightarrow> bool"
  assumes identity: "subject before = subject after"
    and initial: "unformed before"
    and turning: "formed after"
    and darkness: "\<forall>t. unformed t \<longrightarrow> calledDark t"
    and illumination: "\<forall>t. formed t \<longrightarrow> calledLight t"
  shows "calledDark before \<and> calledLight after \<and> subject before = subject after"
  using assms by metis

lemma three_names_for_confused_matter_do_not_make_the_reasons_for_naming_it_interchangeable:
  fixes earth abyss water :: "'word"
    and matter :: "'thing"
    and plainName inGenesis :: "'word \<Rightarrow> 'thing"
    and analogy :: "'word \<Rightarrow> 'reason"
    and leastBeautiful confused growthFromMoisture :: "'reason"
  assumes familiar: "plainName earth \<noteq> plainName water"
    and names: "inGenesis earth = matter \<and> inGenesis abyss = matter \<and> inGenesis water = matter"
    and accounts: "analogy earth = leastBeautiful \<and> analogy abyss = confused \<and> analogy water = growthFromMoisture"
    and reasons: "leastBeautiful \<noteq> growthFromMoisture"
  shows "(earth \<noteq> water \<and> inGenesis earth = inGenesis abyss \<and> inGenesis abyss = inGenesis water) \<and> analogy abyss = confused \<and> \<not> (\<exists>determine::'thing \<Rightarrow> 'reason. \<forall>w. determine (inGenesis w) = analogy w)"
proof -
 have two: "earth \<noteq> water \<and> inGenesis earth = inGenesis water"
   by (rule one_material_origin_can_be_named_by_distinct_future_products[where earth=earth and water=water and matter=matter and customary=plainName and genesis=inGenesis]; use familiar names in blast)
 have apart: "analogy earth \<noteq> analogy water" using accounts reasons by auto
 have no_determiner: "\<not> (\<exists>determine. \<forall>w. determine (inGenesis w) = analogy w)" using two apart by metis
 show ?thesis using two names accounts no_determiner by auto
qed

lemma the_natural_and_mystical_reckonings_group_the_same_daylight_with_different_nights:
  fixes beforeNight daylight afterNight :: "'portion"
    and naturalDay sacredDay :: "'portion \<Rightarrow> 'day"
  assumes natural: "naturalDay daylight = naturalDay afterNight"
    and previous: "naturalDay beforeNight \<noteq> naturalDay daylight"
    and ritual: "sacredDay beforeNight = sacredDay daylight"
    and nextNight: "sacredDay daylight \<noteq> sacredDay afterNight"
  shows "(naturalDay daylight = naturalDay afterNight \<and> sacredDay beforeNight = sacredDay daylight) \<and> \<not> (\<exists>convert::'day \<Rightarrow> 'day. \<forall>p. convert (naturalDay p) = sacredDay p) \<and> \<not> (\<exists>convert::'day \<Rightarrow> 'day. \<forall>p. convert (sacredDay p) = naturalDay p)"
  using assms by metis

lemma the_present_invisibility_of_the_first_light_does_not_choose_between_the_two_accounts_of_its_fate:
  fixes light sun :: "'luminary"
    and formed :: "'luminary \<Rightarrow> nat"
    and fromLight accompanies sunReworked separateAppearance :: "'history \<Rightarrow> bool"
    and remade conjoined :: "'history"
  assumes sequence: "formed light < formed sun"
    and first: "fromLight remade \<and> sunReworked remade"
    and second: "accompanies conjoined \<and> \<not> sunReworked conjoined"
    and hidden: "\<not> separateAppearance remade \<and> \<not> separateAppearance conjoined"
  shows "light \<noteq> sun \<and> (\<exists>h. fromLight h \<and> sunReworked h \<and> \<not> separateAppearance h) \<and> (\<exists>h. accompanies h \<and> \<not> sunReworked h \<and> \<not> separateAppearance h) \<and> \<not> (\<forall>h. \<not> separateAppearance h \<longrightarrow> sunReworked h)"
proof -
 have distinction: "light \<noteq> sun" by (rule a_light_made_before_the_sun_is_distinct_from_the_later_luminary[where light=light and sun=sun and formed=formed, OF sequence])
 show ?thesis using distinction first second hidden by blast
qed

lemma creation_through_the_son_and_spirit_does_not_make_either_a_mere_implement:
  fixes father son spirit :: "'person"
    and creation :: "'work"
    and creates onlyImplement :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes agency: "creates father creation \<and> creates son creation \<and> creates spirit creation"
    and origin: "fromPerson son father"
    and underived: "\<not> fromPerson father son"
    and implement: "\<forall>p w. onlyImplement p w \<longrightarrow> \<not> creates p w"
  shows "(creates father creation \<and> creates son creation \<and> creates spirit creation) \<and> (\<not> onlyImplement son creation \<and> \<not> onlyImplement spirit creation) \<and> \<not> (\<forall>x y. fromPerson x y \<longrightarrow> fromPerson y x)"
proof -
 have common: "(creates father creation \<and> creates son creation) \<and> \<not> (\<forall>a b. fromPerson a b \<longrightarrow> fromPerson b a)"
    by (rule a_shared_creative_work_does_not_reverse_the_sons_personal_origin[where father=father and son=son and creation=creation and acts=creates and fromPerson=fromPerson]; use agency origin underived in blast)
 show ?thesis using common agency implement by blast
qed

lemma the_father_can_be_named_as_working_through_the_son_because_he_begets_the_worker:
  fixes father son spirit :: "'person"
    and creation sentence :: "'work"
    and originates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and does :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and through :: "'person \<Rightarrow> 'person \<Rightarrow> 'work \<Rightarrow> bool"
  assumes birth: "originates father son"
    and procession: "originates father spirit \<and> originates son spirit"
    and makerJudge: "does son creation \<and> does son sentence"
    and spiritWorks: "does spirit creation"
    and reading: "\<forall>x y w. originates x y \<longrightarrow> does y w \<longrightarrow> through x y w"
    and underived: "\<not> originates son father"
  shows "(through father son creation \<and> through father son sentence) \<and> (through father spirit creation \<and> through son spirit creation) \<and> \<not> (\<forall>x y w. through x y w \<longrightarrow> originates y x)"
  using assms by metis

lemma the_creature_formed_as_light_is_distinct_from_the_unchangeable_light_to_which_it_turns:
  fixes before after :: "'phase"
    and word :: "'being"
    and subject :: "'phase \<Rightarrow> 'being"
    and unformed formed calledDark calledLight :: "'phase \<Rightarrow> bool"
    and turnsTo :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and canBeUnformed :: "'being \<Rightarrow> bool"
  assumes identity: "subject before = subject after"
    and initial: "unformed before"
    and conversion: "turnsTo (subject after) word"
    and adherence: "turnsTo (subject after) word \<longrightarrow> formed after"
    and darkness: "\<forall>t. unformed t \<longrightarrow> calledDark t"
    and illumination: "\<forall>t. formed t \<longrightarrow> calledLight t"
    and creaturely: "\<forall>t. unformed t \<longrightarrow> canBeUnformed (subject t)"
    and unchanging: "\<not> canBeUnformed word"
  shows "(calledDark before \<and> calledLight after \<and> subject before = subject after) \<and> turnsTo (subject after) word \<and> subject after \<noteq> word"
proof -
 have reading: "calledDark before \<and> calledLight after \<and> subject before = subject after"
  by (rule the_spiritual_reading_identifies_one_angelic_nature_under_the_contrasting_descriptions_of_darkness_and_light[where before=before and after=after and subject=subject and unformed=unformed and formed=formed and calledDark=calledDark and calledLight=calledLight]; use assms in blast)
 show ?thesis using reading conversion identity initial creaturely unchanging by metis
qed

lemma the_sun_can_add_range_or_brightness_after_the_first_light_already_suffices_for_day:
  fixes firstLight sun :: "'luminary"
    and lower :: "'region"
    and formed intensity :: "'luminary \<Rightarrow> nat"
    and reaches :: "'luminary \<Rightarrow> 'region \<Rightarrow> bool"
    and sufficesForDay :: "'luminary \<Rightarrow> bool"
  assumes sequence: "formed firstLight < formed sun"
    and enough: "sufficesForDay firstLight"
    and alternatives: "(\<not> reaches firstLight lower \<and> reaches sun lower) \<or> intensity firstLight < intensity sun"
  shows "firstLight \<noteq> sun \<and> sufficesForDay firstLight \<and> \<not> ((\<forall>r. reaches firstLight r \<longleftrightarrow> reaches sun r) \<and> intensity firstLight = intensity sun)"
proof -
 have objects: "firstLight \<noteq> sun" by (rule a_light_made_before_the_sun_is_distinct_from_the_later_luminary[where light=firstLight and sun=sun and formed=formed, OF sequence])
 show ?thesis using objects enough alternatives by auto
qed

lemma origin_from_a_material_element_does_not_require_an_earlier_time_than_the_formed_thing:
  fixes material formed :: "'thing"
    and fromMaterial :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and made :: "'thing \<Rightarrow> nat"
  assumes formation: "fromMaterial formed material"
    and asymmetry: "\<not> fromMaterial material formed"
    and concreation: "made material = made formed"
  shows "(material \<noteq> formed \<and> made material = made formed) \<and> \<not> (\<forall>x y. fromMaterial y x \<longrightarrow> made x < made y)"
proof -
 have roles: "material \<noteq> formed" using formation asymmetry by auto
 have order: "\<not> made material < made formed" using concreation by simp
 show ?thesis using roles concreation order formation by blast
qed

lemma the_two_patristic_readings_can_share_an_original_material_beginning_while_disagreeing_on_formal_succession:
  fixes first second :: "'work"
    and materialAt gregorianForm augustinianForm :: "'work \<Rightarrow> 'time"
  assumes beginning: "materialAt first = materialAt second"
    and successive: "gregorianForm first \<noteq> gregorianForm second"
    and simultaneous: "augustinianForm first = augustinianForm second"
  shows "(materialAt first = materialAt second \<and> augustinianForm first = augustinianForm second) \<and> \<not> (\<forall>x y. materialAt x = materialAt y \<longrightarrow> gregorianForm x = gregorianForm y) \<and> \<not> (\<forall>x. gregorianForm x = augustinianForm x)"
proof -
 have limit: "\<not> (\<forall>x y. materialAt x = materialAt y \<longrightarrow> gregorianForm x = gregorianForm y)"
   by (rule one_material_origin_is_compatible_with_successive_differentiation[where first=first and second=second and materialAt=materialAt and distinctAt=gregorianForm, OF beginning successive])
 show ?thesis using beginning simultaneous successive limit by metis
qed

lemma the_enveloping_mixture_can_hide_the_earth_without_moving_it_from_its_place:
  fixes thenTime nowTime :: "'stage"
    and center :: "'place"
    and position :: "'stage \<Rightarrow> 'place"
    and enveloped discernible :: "'stage \<Rightarrow> bool"
  assumes early: "position thenTime = center"
    and late: "position nowTime = center"
    and enclosure: "enveloped thenTime"
    and hidden: "\<forall>t. enveloped t \<longrightarrow> \<not> discernible t"
    and ordered: "discernible nowTime"
  shows "position thenTime = position nowTime \<and> (\<not> discernible thenTime \<and> discernible nowTime) \<and> \<not> (\<forall>x y. position x = position y \<longrightarrow> (discernible x \<longleftrightarrow> discernible y))"
  using assms by metis

lemma an_original_mass_reaching_the_present_outer_limit_can_include_waters_above_the_firmament:
  fixes firmamentHeight upperHeight firstLimit presentLimit :: "nat"
  assumes above: "firmamentHeight < upperHeight"
    and within: "upperHeight \<le> firstLimit"
    and commonBound: "firstLimit = presentLimit"
  shows "firmamentHeight < firstLimit \<and> firmamentHeight < presentLimit \<and> firstLimit \<noteq> firmamentHeight"
  using assms by linarith

lemma the_example_of_visibility_under_water_defeats_a_blanket_objection_to_first_light_in_the_abyss:
  fixes diversRegion primordialRegion :: "'region"
    and underWater lit :: "'region \<Rightarrow> bool"
    and canBeLit :: "'region \<Rightarrow> bool"
  assumes submerged: "underWater diversRegion"
    and observation: "lit diversRegion"
    and possibility: "\<forall>r. lit r \<longrightarrow> canBeLit r"
    and abyss: "underWater primordialRegion"
  shows "(\<exists>r. underWater r \<and> canBeLit r) \<and> \<not> (\<forall>r. underWater r \<longrightarrow> \<not> canBeLit r) \<and> underWater primordialRegion"
  using assms by metis

lemma the_common_beginning_of_angels_and_material_elements_does_not_decide_when_their_distinct_forms_appear:
  fixes first second :: "'work"
    and beginning angelBeginning materialBeginning :: "'time"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and materialAt successiveForm simultaneousForm :: "'work \<Rightarrow> 'time"
  assumes initial: "\<forall>t. \<not> earlier t beginning"
    and spiritual: "angelBeginning = beginning"
    and corporeal: "materialBeginning = beginning"
    and one: "materialAt first = materialBeginning"
    and two: "materialAt second = materialBeginning"
    and ordered: "successiveForm first \<noteq> successiveForm second"
    and simultaneous: "simultaneousForm first = simultaneousForm second"
  shows "(angelBeginning = materialBeginning \<and> (\<forall>t. \<not> earlier t angelBeginning \<and> \<not> earlier t materialBeginning)) \<and> (materialAt first = materialAt second \<and> simultaneousForm first = simultaneousForm second) \<and> \<not> (\<forall>x. successiveForm x = simultaneousForm x)"
proof -
 note original = angel_and_matter_have_no_precreation_interval[where first=beginning and angelBeginning=angelBeginning and materialBeginning=materialBeginning and earlier=earlier, OF initial spiritual corporeal]
 have together: "materialAt first = materialAt second" using one two by simp
 note disputed = the_two_patristic_readings_can_share_an_original_material_beginning_while_disagreeing_on_formal_succession[where first=first and second=second and materialAt=materialAt and gregorianForm=successiveForm and augustinianForm=simultaneousForm, OF together ordered simultaneous]
 show ?thesis using original disputed by blast
qed

lemma priority_of_light_for_seeing_later_works_does_not_require_an_observer_at_the_first_moment:
  fixes firstMoment :: "nat"
    and adornedAt :: "'work \<Rightarrow> nat"
    and lightAvailable observerPresent :: "nat \<Rightarrow> bool"
    and canBeSeen seen :: "'work \<Rightarrow> nat \<Rightarrow> bool"
  assumes order: "\<forall>w. firstMoment \<le> adornedAt w"
    and persists: "\<forall>t. firstMoment \<le> t \<longrightarrow> lightAvailable t"
    and fitness: "\<forall>w. lightAvailable (adornedAt w) \<longrightarrow> canBeSeen w (adornedAt w)"
    and noObserver: "\<not> observerPresent firstMoment"
    and actOfSight: "\<forall>w t. seen w t \<longrightarrow> observerPresent t"
  shows "(\<forall>w. lightAvailable (adornedAt w) \<and> canBeSeen w (adornedAt w)) \<and> lightAvailable firstMoment \<and> \<not> (\<exists>w. seen w firstMoment)"
  using assms by auto

lemma the_first_light_the_air_it_illuminates_and_the_interval_called_one_day_have_different_extensions:
  fixes start night endOfDay :: "nat"
    and sourceExists litHere :: "nat \<Rightarrow> bool"
  assumes whole: "endOfDay = start + 24"
    and withinNight: "start \<le> night \<and> night < endOfDay"
    and endurance: "\<forall>t. start \<le> t \<longrightarrow> t < endOfDay \<longrightarrow> sourceExists t"
    and beginning: "litHere start"
    and darkAtNight: "\<not> litHere night"
  shows "(endOfDay = start + 24 \<and> sourceExists start \<and> litHere start) \<and> (\<exists>t. start \<le> t \<and> t < endOfDay \<and> sourceExists t \<and> \<not> litHere t) \<and> \<not> (\<forall>t. sourceExists t \<longrightarrow> litHere t)"
proof -
 have opens: "start < endOfDay" using whole by arith
 have atStart: "sourceExists start" using endurance opens by auto
 have atNight: "sourceExists night" using endurance withinNight by blast
 show ?thesis using whole atStart atNight withinNight beginning darkAtNight by blast
qed

lemma bedes_argument_from_the_morning_boundary_excludes_extinction_at_the_first_evening_on_his_reading:
  fixes evening dawn completion :: "'time"
    and continuesBelow extinguishedAndRemade :: "bool"
  assumes boundary: "completion = dawn"
    and distinct: "evening \<noteq> dawn"
    and extinctionTest: "extinguishedAndRemade \<longrightarrow> completion = evening"
    and alternatives: "continuesBelow \<or> extinguishedAndRemade"
  shows "continuesBelow \<and> \<not> extinguishedAndRemade \<and> completion \<noteq> evening"
  using assms by blast

lemma the_early_night_without_stars_and_the_later_star_lit_night_block_an_identification_of_night_with_total_darkness:
  fixes firstLight sun :: "'luminary"
    and formed :: "'luminary \<Rightarrow> nat"
    and early later :: "'time"
    and night totalDarkness starlit :: "'time \<Rightarrow> bool"
  assumes earlyLight: "formed firstLight < formed sun"
    and both: "night early \<and> night later"
    and starless: "totalDarkness early"
    and laterStars: "starlit later"
    and light: "\<forall>t. starlit t \<longrightarrow> \<not> totalDarkness t"
  shows "(firstLight \<noteq> sun \<and> night early \<and> totalDarkness early) \<and> (night later \<and> \<not> totalDarkness later) \<and> \<not> (\<forall>t. night t \<longrightarrow> totalDarkness t)"
proof -
 note distinct = a_light_made_before_the_sun_is_distinct_from_the_later_luminary[where light=firstLight and sun=sun and formed=formed, OF earlyLight]
 show ?thesis using distinct both starless laterStars light by blast
qed

end
