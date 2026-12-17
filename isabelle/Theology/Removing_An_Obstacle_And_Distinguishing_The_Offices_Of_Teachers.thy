theory Removing_An_Obstacle_And_Distinguishing_The_Offices_Of_Teachers
  imports Teaching_Before_Profession_And_The_Meaning_Of_Preparation
begin

lemma the_absence_of_full_regeneration_after_preparation_does_not_exclude_a_lesser_effect_without_a_further_premise:
  fixes child :: "'p"
    and prepared benefited fullyRegenerated :: "'p \<Rightarrow> bool"
  assumes "prepared child \<and> \<not> fullyRegenerated child"
    "\<forall> p. benefited p \<longrightarrow> fullyRegenerated p"
  shows "prepared child \<and> \<not> benefited child"
  using assms by blast

lemma removing_an_obstacle_to_forgiveness_does_not_itself_remit_guilt_or_yield_a_lesser_degree_of_the_same_total_privation:
  fixes prepared other :: "'p"
    and clearsObstacle pardoned :: "'p \<Rightarrow> bool"
    and deprivation :: "'p \<Rightarrow> 'd"
  assumes "clearsObstacle prepared \<and> \<not> pardoned prepared"
    "deprivation prepared = deprivation other"
  shows "\<not> (\<forall> p. clearsObstacle p \<longrightarrow> pardoned p) \<and> deprivation prepared = deprivation other"
  using assms by blast

lemma calling_every_efficacious_sign_a_sacrament_would_include_every_preparatory_rite_that_achieves_anything:
  fixes prep :: "'r"
    and sign hasEffect sacrament :: "'r \<Rightarrow> bool"
  assumes "sign prep \<and> hasEffect prep"
    "\<forall> r. sign r \<longrightarrow> hasEffect r \<longrightarrow> sacrament r"
  shows "sacrament prep"
  using assms by blast

lemma sacramentals_can_effect_a_preparation_without_achieving_the_principal_effect_which_defines_the_sacrament:
  fixes prep :: "'r"
    and removesObstacle providesPrincipal isSacrament :: "'r \<Rightarrow> bool"
  assumes "removesObstacle prep"
    "\<not> providesPrincipal prep"
    "\<forall> r. isSacrament r \<longrightarrow> providesPrincipal r"
  shows "\<not> isSacrament prep \<and> \<not> (\<forall> r. removesObstacle r \<longrightarrow> providesPrincipal r)"
proof
  show "\<not> isSacrament prep" using assms(2,3) by blast
  show "\<not> (\<forall>r. removesObstacle r \<longrightarrow> providesPrincipal r)" by (rule removal_of_an_impediment_can_be_an_effect_distinct_from_regeneration[where rite=prep and removesObstacle=removesObstacle and directlyRegenerates=providesPrincipal, OF assms(1,2)])
qed

lemma a_preparation_needed_like_an_indispensable_material_disposition_would_be_present_in_every_fruitful_reception:
  fixes exceptionGiven :: "'p"
    and receives prepared :: "'p \<Rightarrow> bool"
  assumes "receives exceptionGiven \<and> \<not> prepared exceptionGiven"
  shows "\<not> (\<forall> p. receives p \<longrightarrow> prepared p)"
  using assms by blast

lemma the_validity_of_a_baptism_in_necessity_does_not_remove_the_ordinary_reason_for_the_preparations:
  fixes urgent :: "'c"
    and valid preliminaries :: "'c \<Rightarrow> bool"
  assumes "valid urgent"
    "\<not> preliminaries urgent"
  shows "\<not> (\<forall> c. valid c \<longrightarrow> preliminaries c)"
  by (rule a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism[where exception=urgent and baptismValid=valid and prepared=preliminaries, OF assms(1,2)])

lemma the_completeness_of_a_prior_gift_would_exclude_a_later_effect_if_every_later_effect_were_completion_of_the_gift:
  fixes grace :: "'g"
    and complete supplemented laterEffect :: "'g \<Rightarrow> bool"
  assumes "complete grace"
    "\<forall> g. supplemented g \<longrightarrow> \<not> complete g"
    "\<forall> g. laterEffect g \<longrightarrow> supplemented g"
  shows "\<not> laterEffect grace"
  using assms by blast

lemma preserving_an_already_possessed_gift_and_signifying_it_are_distinct_post_baptismal_offices:
  fixes anointing clothing :: "'r"
    and preserves signifies :: "'r \<Rightarrow> bool"
  assumes "preserves anointing \<and> signifies clothing"
    "\<not> preserves clothing"
  shows "(preserves anointing \<and> signifies clothing) \<and> anointing \<noteq> clothing \<and> \<not> (\<forall> r. signifies r \<longrightarrow> preserves r)"
  using assms by metis

lemma the_child_can_benefit_from_the_liturgical_petition_without_being_its_adversarial_object:
  fixes child adversary :: "'p"
    and rite :: "'r"
    and helps addresses :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
    and createdGood :: "'p \<Rightarrow> bool"
  assumes "createdGood child"
    "helps rite child"
    "addresses rite adversary"
    "\<not> addresses rite child"
  shows "(createdGood child \<and> helps rite child \<and> \<not> addresses rite child) \<and> (addresses rite adversary \<and> child \<noteq> adversary) \<and> \<not> (\<forall> p. helps rite p \<longrightarrow> addresses rite p)"
  by (rule the_child_benefiting_from_exorcism_is_distinct_from_the_adversarial_power_against_which_it_is_directed[where child=child and adversary=adversary and rite=rite and benefits=helps and targets=addresses and createdGood=createdGood, OF assms(1-4)])

lemma cyprians_image_of_pharaoh_at_the_water_allows_preparatory_help_with_the_continuing_need_for_baptismal_remission:
  fixes preparation baptism :: "'t"
    and ready atFault :: "'t \<Rightarrow> bool"
  assumes "ready preparation \<and> atFault preparation"
    "\<not> atFault baptism"
  shows "(ready preparation \<and> atFault preparation) \<and> preparation \<noteq> baptism \<and> \<not> (\<forall> t. ready t \<longrightarrow> \<not> atFault t)"
  by (rule removing_an_obstacle_to_receiving_the_rite_and_removing_a_bar_to_glory_have_distinct_objects[where before=preparation and after=baptism and ready=ready and debt=atFault, OF assms(1,2)])

lemma the_ministers_office_concerning_candidates_excludes_the_priests_office_only_if_the_two_forms_of_agency_are_exclusive:
  fixes act :: "'a"
    and entrustedToMinister entrustedToPriest :: "'a \<Rightarrow> bool"
  assumes "entrustedToMinister act"
    "\<forall> a. entrustedToMinister a \<longrightarrow> \<not> entrustedToPriest a"
  shows "\<not> entrustedToPriest act"
  using assms by blast

lemma instrumental_ministry_is_compatible_with_a_principal_charge_over_the_same_action:
  fixes act :: "'a"
    and subordinate principal :: "'a \<Rightarrow> bool"
  assumes "subordinate act \<and> principal act"
  shows "\<not> (\<forall> a. subordinate a \<longrightarrow> \<not> principal a)"
  using assms by blast

lemma recitation_of_scripture_and_the_assigned_work_of_an_exorcist_establish_participation_but_exclude_the_priest_only_under_an_exclusive_rule:
  fixes teaching preparation :: "'a"
    and assigned priestly :: "'a \<Rightarrow> bool"
  assumes "assigned teaching \<and> assigned preparation"
    "\<forall> a. assigned a \<longrightarrow> \<not> priestly a"
  shows "\<not> priestly teaching \<and> \<not> priestly preparation"
  using assms by blast

lemma the_distinct_work_of_reader_and_exorcist_can_converge_in_the_same_principal_ministry:
  fixes reader exorcist priest :: "'p"
    and serves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "serves reader priest"
    "serves exorcist priest"
  shows "\<exists> p. serves reader p \<and> serves exorcist p"
  by (rule different_preparatory_offices_can_contribute_to_one_principal_ministry[where reader=reader and exorcist=exorcist and priest=priest and preparesFor=serves, OF assms(1,2)])

lemma equating_every_instruction_with_the_perfecting_teaching_attributed_to_bishops_would_reserve_even_the_rudiments_to_bishops:
  fixes initial :: "'a"
    and teaches perfects episcopal :: "'a \<Rightarrow> bool"
  assumes "teaches initial"
    "\<forall> a. teaches a \<longrightarrow> perfects a"
    "\<forall> a. perfects a \<longrightarrow> episcopal a"
  shows "episcopal initial"
  using assms by blast

lemma the_distinction_of_four_kinds_of_teaching_prevents_the_reservation_of_every_instruction_to_a_bishop:
  fixes invitation rudiments conduct mysteries :: "'a"
    and canBeTaughtByAnyFaithful priestly sponsorial episcopalByOffice taught :: "'a \<Rightarrow> bool"
  assumes "canBeTaughtByAnyFaithful invitation \<and> priestly rudiments \<and> sponsorial conduct \<and> episcopalByOffice mysteries"
    "taught conduct"
    "\<not> episcopalByOffice conduct"
  shows "(canBeTaughtByAnyFaithful invitation \<and> priestly rudiments \<and> sponsorial conduct \<and> episcopalByOffice mysteries) \<and> \<not> (\<forall> a. taught a \<longrightarrow> episcopalByOffice a)"
  using assms by blast

lemma the_two_authorities_assign_priests_a_role_in_teaching_and_preparation_without_excluding_subordinate_assistance:
  fixes instruction preparation :: "'a"
    and priestMay assist :: "'a \<Rightarrow> bool"
  assumes "priestMay instruction"
    "priestMay preparation"
    "assist preparation"
  shows "(priestMay instruction \<and> priestMay preparation) \<and> \<not> (\<forall> a. assist a \<longrightarrow> \<not> priestMay a)"
  using assms by blast

end
