theory Aquinas_TheFirmamentAndTheEvidenceForChoosingAReadingOfGenesis
  imports Aquinas_TheFirstDayTheAngelicReadingAndThePowersOfTheSun
begin

lemma calling_the_firmament_heaven_conflicts_with_the_second_day_only_if_both_occurrences_date_one_substantial_production:
  fixes firstHeaven firmament :: "'kind"
    and date :: "'kind \<Rightarrow> nat"
  assumes "date firstHeaven < 2"
    "firstHeaven = firmament"
  shows "date firmament \<noteq> 2 \<and> (date firmament = 2 \<longrightarrow> firstHeaven \<noteq> firmament)"
  using assms by auto

lemma giving_every_natural_priority_a_temporal_counterpart_would_place_the_firmament_before_the_previously_mentioned_elements:
  fixes sky waters :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and date :: "'kind \<Rightarrow> nat"
  assumes "prior sky waters"
    "\<forall> x y. prior x y \<longrightarrow> date x < date y"
    "date waters < 2"
  shows "date sky < 2 \<and> date sky \<noteq> 2"
  proof -
  have h: "date sky < 2" using assms by (meson less_trans)
  show ?thesis using h by auto
qed

lemma substantial_formation_from_preexisting_matter_would_make_the_firmament_generable_under_the_objections_physical_premise:
  fixes firmament :: "'kind"
    and dayTwoProduct fromEarlierMatter corruptible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. dayTwoProduct x \<longrightarrow> fromEarlierMatter x"
    "\<forall> x. fromEarlierMatter x \<longrightarrow> corruptible x"
    "\<not> corruptible firmament"
  shows "\<not> fromEarlierMatter firmament \<and> \<not> dayTwoProduct firmament"
  using assms by blast

lemma the_command_to_make_a_firmament_and_the_closing_formula_assign_its_work_to_the_second_narrated_day:
  fixes command close :: "'kind"
    and belongsTo :: "'kind \<Rightarrow> nat"
    and sameNarratedUnit :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sameNarratedUnit command close"
    "belongsTo close = 2"
    "\<forall> x y. sameNarratedUnit x y \<longrightarrow> belongsTo x = belongsTo y"
  shows "belongsTo command = 2 \<and> belongsTo command = belongsTo close"
  using assms by simp

lemma holding_the_scriptural_witness_true_excludes_pinning_its_meaning_to_a_physical_exposition_refuted_by_certain_evidence:
  fixes scripture proposal :: "'kind"
    and proposed secured refuted admissible assigned :: "'kind \<Rightarrow> bool"
  assumes "secured scripture"
    "\<forall> x. proposed x \<longrightarrow> admissible x \<longrightarrow> \<not> refuted x"
    "proposed proposal \<and> refuted proposal"
    "\<forall> x. assigned x \<longrightarrow> admissible x"
  shows "(secured scripture \<and> \<not> admissible proposal) \<and> \<not> assigned proposal"
  proof -
  note h = discarding_a_reading_contradicted_by_evidence[where scriptural=scripture and proposes=proposed and secured=secured and refuted=refuted and admissible=admissible, OF assms(1,2)]
  show ?thesis using h assms(3,4) by blast
qed

lemma proving_a_physical_proposition_true_does_not_choose_its_intended_scriptural_meaning_while_another_true_reading_fits_the_context:
  fixes physical other :: "'kind"
    and trueAccount fits uniquelyPicked :: "'kind \<Rightarrow> bool"
  assumes "(trueAccount physical \<and> fits physical) \<and> (trueAccount other \<and> fits other)"
    "physical \<noteq> other"
    "\<forall> x. uniquelyPicked x \<longrightarrow> (\<forall> y. trueAccount y \<longrightarrow> fits y \<longrightarrow> y = x)"
  shows "(trueAccount physical \<and> fits physical) \<and> \<not> uniquelyPicked physical \<and> \<not> uniquelyPicked other"
  using assms by blast

lemma a_compound_firmament_can_be_formed_after_its_elements_without_another_first_creation_of_those_elements:
  fixes element whole :: "'kind"
    and origin :: "'kind \<Rightarrow> nat"
    and isPart :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "origin element < 2"
    "origin whole = 2"
    "isPart element whole"
  shows "(isPart element whole \<and> origin element < origin whole) \<and> element \<noteq> whole"
  using assms by auto

lemma on_the_simple_fire_reading_a_second_day_formation_can_be_later_than_the_production_of_the_element:
  fixes fire sky :: "'kind"
    and substance formedCondition :: "'kind \<Rightarrow> nat"
  assumes "sky = fire"
    "substance fire < 2"
    "formedCondition sky = 2"
  shows "(substance sky < formedCondition sky \<and> formedCondition sky = 2) \<and> substance sky \<noteq> 2"
  using assms by auto

lemma the_incorruptible_fifth_body_rules_out_earlier_matter_under_an_alien_form_while_leaving_room_for_a_later_condition:
  fixes heaven :: "'kind"
    and earlierAlienForm laterSubstantial laterCondition :: "'kind \<Rightarrow> bool"
  assumes "\<not> earlierAlienForm heaven"
    "\<forall> x. laterSubstantial x \<longrightarrow> earlierAlienForm x"
    "laterSubstantial heaven \<or> laterCondition heaven"
  shows "(\<not> laterSubstantial heaven \<and> laterCondition heaven) \<and> \<not> earlierAlienForm heaven"
  using assms by blast

lemma reading_the_days_as_a_natural_order_allows_substantial_formation_to_be_second_even_with_one_temporal_origin:
  fixes source matter substance formation :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and date :: "'kind \<Rightarrow> nat"
  assumes "prior source substance \<and> prior matter formation"
    "date source = date substance \<and> date matter = date formation"
  shows "(prior matter formation \<and> \<not> (date matter < date formation)) \<and> \<not> (\<forall> x y. prior x y \<longrightarrow> date x < date y)"
  proof -
  note h = priority_in_origin_allows_two_first_principles_to_precede_their_formation_and_time_without_an_earlier_duration[where angel=source and time=substance and matter=matter and formation=formation and naturalPriority=prior and begins=date, OF assms]
  show ?thesis using h by blast
qed

lemma an_atmospheric_division_between_cloud_moisture_and_the_sea_can_be_described_without_deciding_the_substance_of_the_starry_heaven:
  fixes sky cloud sea :: "'kind"
    and height :: "'kind \<Rightarrow> nat"
    and calledHeaven :: "'kind \<Rightarrow> bool"
  assumes "height sky < height cloud"
    "height sea < height sky"
    "calledHeaven sky"
  shows "(calledHeaven sky \<and> height sea < height cloud) \<and> (sea \<noteq> sky \<and> sky \<noteq> cloud)"
  using assms by (metis less_not_refl2 less_trans)

lemma the_solidity_of_a_physical_medium_requires_more_than_the_three_dimensions_of_a_mathematical_body:
  fixes air mathematicalBody :: "'kind"
    and threeDimensions compact saidFirm :: "'kind \<Rightarrow> bool"
  assumes "threeDimensions air \<and> compact air"
    "threeDimensions mathematicalBody \<and> \<not> compact mathematicalBody"
    "\<forall> x. saidFirm x \<longleftrightarrow> compact x"
  shows "(saidFirm air \<and> \<not> saidFirm mathematicalBody) \<and> \<not> (\<forall> x. threeDimensions x \<longrightarrow> saidFirm x)"
  using assms by blast

lemma a_general_report_of_a_house_and_a_later_mention_of_its_roof_do_not_require_two_houses_or_two_roofs:
  fixes summary detail :: "'kind"
    and refersTo :: "'kind \<Rightarrow> 'person"
    and narratesAt :: "'kind \<Rightarrow> nat"
  assumes "narratesAt summary < narratesAt detail"
    "refersTo summary = refersTo detail"
  shows "(summary \<noteq> detail \<and> refersTo summary = refersTo detail) \<and> \<not> (\<forall> x y. narratesAt x < narratesAt y \<longrightarrow> refersTo x \<noteq> refersTo y)"
  using assms by (metis less_irrefl)

lemma calling_two_realities_heaven_permits_different_identifications_of_the_first_and_second_day_referents:
  fixes readings :: "'kind \<Rightarrow> bool"
    and first second :: "'kind \<Rightarrow> 'person"
    and calledHeaven :: "'person \<Rightarrow> bool"
    and selected :: "'kind"
  assumes "readings selected"
    "\<forall> r. readings r \<longrightarrow> calledHeaven (first r) \<and> calledHeaven (second r)"
    "\<forall> r. readings r \<longrightarrow> first r \<noteq> second r"
  shows "(\<forall> r. readings r \<longrightarrow> calledHeaven (first r) \<and> calledHeaven (second r) \<and> first r \<noteq> second r) \<and> \<not> (\<forall> x y. calledHeaven x \<longrightarrow> calledHeaven y \<longrightarrow> x = y)"
  using assms by blast

lemma the_dark_interval_within_a_day_illustrates_why_a_divine_naming_formula_can_mark_a_difference_in_the_scope_of_a_name:
  fixes start night finish :: "nat"
    and source lit :: "nat \<Rightarrow> bool"
  assumes "finish = start + 24"
    "start \<le> night \<and> night < finish"
    "\<forall> t. start \<le> t \<longrightarrow> t < finish \<longrightarrow> source t"
    "lit start"
    "\<not> lit night"
  shows "(\<exists> t. start \<le> t \<and> t < finish \<and> source t \<and> \<not> lit t) \<and> \<not> (\<forall> t. start \<le> t \<longrightarrow> t < finish \<longrightarrow> lit t)"
  proof -
  note h = the_first_light_the_air_it_illuminates_and_the_interval_called_one_day_have_different_extensions[where start=start and night=night and endOfDay=finish and sourceExists=source and litHere=lit, OF assms]
  show ?thesis using h assms(2,5) by blast
qed

end
