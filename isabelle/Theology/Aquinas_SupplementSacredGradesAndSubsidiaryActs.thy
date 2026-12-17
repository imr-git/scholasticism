theory Aquinas_SupplementSacredGradesAndSubsidiaryActs
  imports Aquinas_SupplementUnityAndDivisionOfOrders
begin

lemma all_grades_are_sacred_when_sacred_is_predicated_of_a_sacrament_as_such:
  fixes isGrade sacramental sacredAsSuch :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. isGrade x \<longrightarrow> sacramental x)"
      "(\<forall> x. sacramental x \<longrightarrow> sacredAsSuch x)"
  shows "(\<forall> x. isGrade x \<longrightarrow> sacredAsSuch x)"
  using assms by blast

lemma every_grade_serves_sacred_functions_without_thereby_having_the_same_object_of_ministry:
  fixes isGrade servesDivineFunction broadlySacred :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. isGrade x \<longrightarrow> servesDivineFunction x)"
      "(\<forall> x. servesDivineFunction x \<longrightarrow> broadlySacred x)"
  shows "(\<forall> x. isGrade x \<longrightarrow> broadlySacred x)"
  using assms by blast

lemma a_minor_grade_without_the_historical_marriage_impediment_fails_the_narrow_juridical_test_for_sacred_orders:
  fixes grade :: "'e"
    and preventsMarriage sacredStrictly :: "'e \<Rightarrow> bool"
  assumes "\<not> preventsMarriage grade"
      "(\<forall> g. sacredStrictly g \<longrightarrow> preventsMarriage g)"
  shows "\<not> sacredStrictly grade"
  using assms by blast

fun handles_consecrated_object where
  "handles_consecrated_object PriestGrade = True" |
  "handles_consecrated_object DeaconGrade = True" |
  "handles_consecrated_object SubdeaconGrade = True" |
  "handles_consecrated_object _ = False"

lemma exactly_three_of_the_seven_grades_handle_a_consecrated_object_in_the_stated_division:
  "(handles_consecrated_object g \<longleftrightarrow> g = PriestGrade \<or> g = DeaconGrade \<or> g = SubdeaconGrade) \<and>
   (handles_consecrated_object g \<longleftrightarrow> principal_task_of_grade g = Consecrate \<or>
     principal_task_of_grade g = AssistDistribution \<or> principal_task_of_grade g = PrepareVessels)"
  by (cases g) simp_all

lemma the_inclusion_of_absolution_in_preparation_excludes_priesthood_only_if_all_preparation_is_assigned_to_lower_ministers:
  fixes absolution :: "'e"
    and prepares lowerOnly :: "'e \<Rightarrow> bool"
  assumes "prepares absolution"
      "(\<forall> x. prepares x \<longrightarrow> lowerOnly x)"
  shows "lowerOnly absolution"
  using assms by blast

lemma the_right_of_baptized_people_to_pray_entails_public_prayer_for_the_church_only_if_the_two_capacities_coincide:
  fixes person :: "'e"
    and baptized canPrayPrivately speaksForWholeChurch :: "'e \<Rightarrow> bool"
  assumes "baptized person"
      "(\<forall> x. baptized x \<longrightarrow> canPrayPrivately x)"
      "(\<forall> x. canPrayPrivately x \<longrightarrow> speaksForWholeChurch x)"
  shows "speaksForWholeChurch person"
  using assms by blast

lemma an_act_assigned_to_a_subdeacon_excludes_the_deacon_only_if_all_such_assignments_are_exclusive:
  fixes subdeacon deacon :: "'e"
    and reading :: "'f"
    and assigned :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "subdeacon \<noteq> deacon"
      "assigned subdeacon reading"
      "(\<forall> x y act. assigned x act \<longrightarrow> assigned y act \<longrightarrow> x = y)"
  shows "\<not> assigned deacon reading"
  using assms by blast

lemma the_same_truth_in_both_testaments_implies_the_same_public_reader_only_if_offices_track_truth_content_alone:
  fixes oldText newText :: "'e"
    and truthOf :: "'e \<Rightarrow> 'f"
    and lectorReads :: "'e \<Rightarrow> bool"
  assumes "truthOf oldText = truthOf newText"
      "lectorReads oldText"
      "(\<forall> x y. truthOf x = truthOf y \<longrightarrow> lectorReads x \<longrightarrow> lectorReads y)"
  shows "lectorReads newText"
  using assms by blast

lemma apostolic_proclamation_of_christs_gospel_transfers_a_liturgical_assignment_only_if_witness_and_gospel_are_interchangeable:
  fixes epistle gospel :: "'e"
    and conveysGospel readBySubdeacon :: "'e \<Rightarrow> bool"
  assumes "conveysGospel epistle \<and> conveysGospel gospel"
      "readBySubdeacon epistle"
      "(\<forall> x y. conveysGospel x \<longrightarrow> conveysGospel y \<longrightarrow> readBySubdeacon x \<longrightarrow> readBySubdeacon y)"
  shows "readBySubdeacon gospel"
  using assms by blast

lemma a_higher_ministers_relation_to_the_cruet_excludes_the_acolyte_only_if_it_is_the_same_formal_action:
  fixes subdeacon acolyte :: "'e"
    and cruet :: "'f"
    and servesWith :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "servesWith subdeacon cruet"
      "subdeacon \<noteq> acolyte"
      "(\<forall> x y o1. servesWith x o1 \<longrightarrow> servesWith y o1 \<longrightarrow> x = y)"
  shows "\<not> servesWith acolyte cruet"
  using assms by blast

lemma a_higher_grade_with_a_bodily_act_excludes_a_lower_spiritual_act_only_under_an_unqualified_ranking_of_act_kinds:
  fixes acolyte exorcist :: "'e"
    and above :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and bodilyAct spiritualAct :: "'e \<Rightarrow> bool"
  assumes "above acolyte exorcist"
      "bodilyAct acolyte"
      "(\<forall> x y. above x y \<longrightarrow> bodilyAct x \<longrightarrow> \<not> spiritualAct y)"
  shows "\<not> spiritualAct exorcist"
  using assms by blast

lemma an_office_closer_to_upper_readers_acquires_the_older_reading_only_if_proximity_of_acts_exhausts_the_assignment_rule:
  fixes acolyte :: "'e"
    and closeToHigherReaders shouldReadOld :: "'e \<Rightarrow> bool"
  assumes "closeToHigherReaders acolyte"
      "(\<forall> x. closeToHigherReaders x \<longrightarrow> shouldReadOld x)"
  shows "shouldReadOld acolyte"
  using assms by blast

lemma the_porters_action_fails_to_be_official_only_if_ordinary_physical_capacity_is_conclusive:
  fixes act :: "'e"
    and physicallyPossibleForOthers reservedAsPhysicalCapacity officialAction :: "'e \<Rightarrow> bool"
  assumes "physicallyPossibleForOthers act"
      "(\<forall> x. physicallyPossibleForOthers x \<longrightarrow> \<not> reservedAsPhysicalCapacity x)"
      "(\<forall> x. officialAction x \<longrightarrow> reservedAsPhysicalCapacity x)"
  shows "\<not> officialAction act"
  using assms by blast

lemma the_role_of_the_priest_in_immediate_preparation_is_compatible_with_lower_ministers_remote_preparation:
  fixes absolution catechesis :: "'e"
    and immediate remote priestly lowerService :: "'e \<Rightarrow> bool"
  assumes "immediate absolution \<and> remote catechesis"
      "(\<forall> x. immediate x \<longrightarrow> priestly x)"
      "(\<forall> x. remote x \<longrightarrow> lowerService x)"
  shows "priestly absolution \<and> lowerService catechesis"
  using assms by blast

lemma private_petition_and_official_prayer_for_the_whole_church_have_distinct_requirements:
  fixes layperson :: "'e"
    and baptized priest privatePrayer publicRepresentation :: "'e \<Rightarrow> bool"
  assumes "baptized layperson \<and> \<not> priest layperson"
      "(\<forall> x. baptized x \<longrightarrow> privatePrayer x)"
      "(\<forall> x. publicRepresentation x \<longrightarrow> priest x)"
  shows "privatePrayer layperson \<and> \<not> publicRepresentation layperson"
  using assms by blast

lemma the_same_offering_can_be_received_from_the_people_and_presented_to_the_priest_by_distinct_ministers:
  fixes deacon subdeacon :: "'e"
    and offering :: "'f"
    and takesFromPeople presentsToPriest :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "subdeacon \<noteq> deacon"
      "takesFromPeople subdeacon offering"
      "presentsToPriest deacon offering"
  shows "(\<exists> x y item. x \<noteq> y \<and> takesFromPeople x item \<and> presentsToPriest y item)"
  using assms by blast

lemma three_levels_of_liturgical_proclamation_can_follow_proximity_to_the_sacrament_while_preserving_one_truth:
  fixes distanceOld distanceEpistle distanceGospel :: "nat"
  assumes "distanceEpistle < distanceOld"
      "distanceGospel < distanceEpistle"
  shows "distanceGospel < distanceOld"
  using assms by auto

lemma acting_on_a_vessel_and_acting_on_its_contents_can_distinguish_two_offices_using_one_cruet:
  fixes acolyte subdeacon :: "'e"
    and cruet :: "'f"
    and presentsVessel handlesContents :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "presentsVessel acolyte cruet \<and> \<not> handlesContents acolyte cruet"
      "handlesContents subdeacon cruet"
  shows "acolyte \<noteq> subdeacon \<and> presentsVessel acolyte cruet \<and> handlesContents subdeacon cruet"
  using assms by metis

lemma physicality_of_the_acolytes_act_is_compatible_with_its_greater_proximity_to_the_sacred_ministry:
  fixes acolyte exorcist :: "'e"
    and physical spiritual :: "'e \<Rightarrow> bool"
    and distance :: "'e \<Rightarrow> nat"
  assumes "physical acolyte \<and> spiritual exorcist"
      "distance acolyte < distance exorcist"
  shows "\<not> ((\<forall> x y. physical x \<longrightarrow> spiritual y \<longrightarrow> distance y \<le> distance x))"
  using assms by (metis not_le)

lemma cooperation_with_a_secondary_act_can_extend_to_ministers_outside_the_class_assisting_the_principal_act:
  fixes lower :: "'e"
    and assistsConsecration assistsBindingAndLoosing :: "'e \<Rightarrow> bool"
  assumes "assistsBindingAndLoosing lower"
      "\<not> assistsConsecration lower"
  shows "\<not> ((\<forall> x. assistsBindingAndLoosing x \<longrightarrow> assistsConsecration x))"
  using assms by blast

lemma a_physical_act_permitted_to_others_can_remain_an_act_of_office_for_the_ordained_person:
  fixes porter other :: "'e"
    and mayOpenDoor holdsPortersOffice :: "'e \<Rightarrow> bool"
  assumes "mayOpenDoor porter \<and> mayOpenDoor other"
      "holdsPortersOffice porter \<and> \<not> holdsPortersOffice other"
  shows "\<not> ((\<forall> x. mayOpenDoor x \<longrightarrow> holdsPortersOffice x)) \<and> holdsPortersOffice porter"
  using assms by blast

end
