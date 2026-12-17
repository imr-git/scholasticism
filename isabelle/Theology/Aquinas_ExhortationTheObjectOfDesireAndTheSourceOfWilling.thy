theory Aquinas_ExhortationTheObjectOfDesireAndTheSourceOfWilling
  imports Aquinas_ACommonVisionAndTheTeachingOfParticularTruths
begin

lemma purification_and_perfection_imply_a_change_in_will_only_if_the_defect_and_end_in_question_belong_to_will:
  fixes teaching :: "'act"
    and removesIgnorance removesFault purifies :: "'act \<Rightarrow> bool"
  assumes "removesIgnorance teaching"
    "\<not> removesFault teaching"
    "\<forall> x. removesIgnorance x \<longrightarrow> purifies x"
  shows "(purifies teaching \<and> \<not> removesFault teaching) \<and> \<not> (\<forall> x. purifies x \<longrightarrow> removesFault x)"
  using assms by blast

lemma the_name_kindler_of_love_does_not_determine_whether_the_kindler_persuades_or_produces_the_power_to_love:
  fixes seraph :: "'agent"
    and persuades kindles givesLovePower :: "'agent \<Rightarrow> bool"
  assumes "persuades seraph"
    "\<forall> a. persuades a \<longrightarrow> kindles a"
    "\<not> givesLovePower seraph"
  shows "kindles seraph \<and> \<not> (\<forall> a. kindles a \<longrightarrow> givesLovePower a)"
  using assms by blast

lemma the_subordination_of_two_appetites_in_one_soul_does_not_automatically_extend_to_the_wills_of_different_persons:
  fixes high low :: "'faculty"
    and owner :: "'faculty \<Rightarrow> 'subject"
    and outranks movesWithin :: "'faculty \<Rightarrow> 'faculty \<Rightarrow> bool"
  assumes "outranks high low"
    "owner high \<noteq> owner low"
    "\<forall> a b. movesWithin a b \<longrightarrow> owner a = owner b"
  shows "(outranks high low \<and> \<not> movesWithin high low) \<and> \<not> (\<forall> a b. outranks a b \<longrightarrow> movesWithin a b)"
  using assms by blast

lemma reserving_justification_to_god_excludes_angelic_interior_motion_given_the_stated_connection_with_rectitude_of_will:
  fixes god angel :: "'agent"
    and movesWithin canJustify :: "'agent \<Rightarrow> bool"
  assumes "\<forall> a. movesWithin a \<longrightarrow> canJustify a"
    "\<forall> a. canJustify a \<longrightarrow> a = god"
    "angel \<noteq> god"
  shows "\<not> canJustify angel \<and> \<not> movesWithin angel"
  using assms by blast

lemma a_created_good_that_an_angel_can_present_may_attract_the_will_without_settling_every_desire_of_its_recipient:
  fixes offered supreme :: "'object"
    and unmet :: "'need"
    and attracts presented :: "'object \<Rightarrow> bool"
    and meets :: "'object \<Rightarrow> 'need \<Rightarrow> bool"
  assumes "attracts offered"
    "\<not> meets offered unmet"
    "\<forall> n. meets supreme n"
    "presented offered"
  shows "(attracts offered \<and> \<not> (\<forall> n. meets offered n)) \<and> offered \<noteq> supreme \<and> presented offered"
  using a_particular_good_can_attract_the_will_without_filling_the_whole_range_of_its_appetite[where created=offered and divine=supreme and unmet=unmet and attractive=attracts and fills=meets, OF assms(1,2,3)] assms(4) by blast

lemma the_angel_who_proposes_a_created_good_does_not_thereby_confer_the_rational_appetite_or_change_its_intrinsic_inclination:
  fixes angel god :: "'being"
    and presents inward givesWill :: "'being \<Rightarrow> bool"
  assumes "presents angel"
    "\<forall> a. inward a \<longrightarrow> givesWill a"
    "\<forall> a. givesWill a \<longrightarrow> a = god"
    "angel \<noteq> god"
  shows "(presents angel \<and> \<not> inward angel) \<and> \<not> (\<forall> a. presents a \<longrightarrow> inward a)"
  using presenting_a_good_does_not_give_an_angel_interior_mastery_of_will[where angel=angel and god=god and presentsGood=presents and movesWithin=inward and givesWill=givesWill, OF assms] by blast

lemma the_removal_of_darkness_the_presence_of_light_and_seeing_a_colour_distinguish_three_roles_in_one_intellectual_illumination:
  fixes lesson :: "'episode"
    and cleared lit visibleColour perceived :: "'episode \<Rightarrow> bool"
  assumes "cleared lesson"
    "lit lesson"
    "visibleColour lesson"
    "\<forall> e. cleared e \<longrightarrow> lit e \<longrightarrow> visibleColour e \<longrightarrow> perceived e"
  shows "(cleared lesson \<and> lit lesson \<and> perceived lesson) \<and> (\<exists> e. visibleColour e \<and> perceived e)"
  using assms by blast

lemma persuading_a_hearer_to_love_god_is_compatible_with_the_hearers_own_contribution_to_the_act:
  fixes accepted pending :: "'case"
    and presented assents loves :: "'case \<Rightarrow> bool"
  assumes "presented accepted \<and> presented pending"
    "assents accepted \<and> \<not> assents pending"
    "\<forall> c. presented c \<longrightarrow> assents c \<longrightarrow> loves c"
    "\<forall> c. loves c \<longrightarrow> assents c"
  shows "(loves accepted \<and> \<not> loves pending) \<and> \<not> (\<forall> c. presented c \<longrightarrow> loves c)"
  using assms by blast

lemma a_sensory_appetite_operating_in_an_organ_and_two_angelic_wills_do_not_satisfy_the_same_conditions_of_subordination:
  fixes reason sense first second :: "'power"
    and owner :: "'power \<Rightarrow> 'being"
    and organic :: "'power \<Rightarrow> bool"
  assumes "owner reason = owner sense"
    "organic sense"
    "owner first \<noteq> owner second"
    "\<not> organic second"
  shows "(owner reason = owner sense \<and> organic sense) \<and> \<not> (owner first = owner second \<and> organic second) \<and> \<not> organic second"
  using assms by blast

end
