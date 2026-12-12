theory Words_Conferred_Office_And_The_Instant_Of_Concelebration
  imports Lombard_Grades_Of_Ministry_And_Simony_Arguments Aquinas_TertiaEucharisticCelebration Passibility_The_Mode_Of_Presence_And_The_Triduum
begin

lemma equal_wording_in_the_mouths_of_two_speakers_entails_equal_efficacy_only_if_the_wording_exhausts_the_conditions:
  fixes priest other :: "'p"
    and words :: "'p \<Rightarrow> 'w"
    and consecrates :: "'p \<Rightarrow> bool"
  assumes "words priest = words other"
    "consecrates priest"
    "\<forall> p q. words p = words q \<longrightarrow> consecrates p \<longrightarrow> consecrates q"
  shows "consecrates other"
  using assms by blast

lemma the_ordinal_signs_of_power_to_consecrate_add_a_condition_distinct_from_merely_uttering_the_words:
  fixes priest other :: "'p"
    and anointed givenChalice empowered mayOffer owesCharity saysWords :: "'p \<Rightarrow> bool"
  assumes "anointed priest"
    "givenChalice priest"
    "\<forall> p. anointed p \<longrightarrow> empowered p \<and> owesCharity p"
    "\<forall> p. givenChalice p \<longrightarrow> mayOffer p"
    "saysWords other"
    "\<not> empowered other"
  shows "(empowered priest \<and> mayOffer priest) \<and> \<not> (\<forall> p. saysWords p \<longrightarrow> empowered p)"
proof -
  have office: "(empowered priest \<and> mayOffer priest) \<and> owesCharity priest"
    by (rule the_priestly_instruments_indicate_a_consecrating_power_and_a_distinct_obligation_of_charity[where presbyter=priest and handsAnointed=anointed and receivesChalice=givenChalice and powerToConsecrate=empowered and mayOffer=mayOffer and owesCharity=owesCharity, OF assms(1-4)])
  from office assms(5,6) show ?thesis by blast
qed

lemma holiness_would_entail_the_office_of_a_consecrator_if_union_with_christ_by_charity_constituted_power_to_speak_in_his_person:
  fixes lay :: "'p"
    and saint joined canConsecrate :: "'p \<Rightarrow> bool"
  assumes "saint lay"
    "\<forall> p. saint p \<longrightarrow> joined p"
    "\<forall> p. joined p \<longrightarrow> canConsecrate p"
  shows "canConsecrate lay"
  using assms by blast

lemma a_spiritual_sacrifice_offered_in_charity_is_compatible_with_absence_of_the_ordained_power_to_consecrate:
  fixes lay :: "'p"
    and charity canOfferSpiritual ordained canConsecrate :: "'p \<Rightarrow> bool"
  assumes "charity lay"
    "\<forall> p. charity p \<longrightarrow> canOfferSpiritual p"
    "\<not> ordained lay"
    "\<forall> p. canConsecrate p \<longrightarrow> ordained p"
  shows "(canOfferSpiritual lay \<and> \<not> canConsecrate lay) \<and> \<not> (\<forall> p. canOfferSpiritual p \<longrightarrow> canConsecrate p)"
  using assms by blast

lemma the_permission_for_emergency_baptism_would_transfer_if_a_shared_salvific_end_determined_the_same_authorized_ministers:
  fixes baptism eucharist :: "'r"
    and forSalvation layCanAdminister :: "'r \<Rightarrow> bool"
  assumes "forSalvation baptism \<and> forSalvation eucharist"
    "layCanAdminister baptism"
    "\<forall> r s. forSalvation r \<longrightarrow> forSalvation s \<longrightarrow> layCanAdminister r \<longrightarrow> layCanAdminister s"
  shows "layCanAdminister eucharist"
  using assms by blast

lemma different_ministerial_permissions_can_follow_from_different_kinds_of_necessity_despite_a_common_end:
  fixes baptism eucharist :: "'r"
    and strictlyNecessary layPower :: "'r \<Rightarrow> bool"
  assumes "strictlyNecessary baptism \<and> \<not> strictlyNecessary eucharist"
    "\<forall> r. layPower r \<longleftrightarrow> strictlyNecessary r"
  shows "layPower baptism \<and> \<not> layPower eucharist"
  using assms by blast

lemma an_episcopal_reservation_for_lesser_consecrated_materials_would_transfer_to_the_eucharist_only_under_a_rule_ordering_reservations_by_dignity:
  fixes chrism eucharist :: "'r"
    and superior :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and reserved :: "'r \<Rightarrow> bool"
  assumes "superior eucharist chrism"
    "reserved chrism"
    "\<forall> a b. superior a b \<longrightarrow> reserved b \<longrightarrow> reserved a"
  shows "reserved eucharist"
  using assms by blast

lemma power_to_supply_ministers_with_consecrated_materials_and_power_to_use_the_material_in_a_priestly_rite_need_not_have_the_same_extension:
  fixes priest :: "'p"
    and mayUse preparesForOthers governs :: "'p \<Rightarrow> bool"
  assumes "mayUse priest"
    "\<not> governs priest"
    "\<forall> p. preparesForOthers p \<longrightarrow> governs p"
  shows "mayUse priest \<and> \<not> (\<forall> p. mayUse p \<longrightarrow> preparesForOthers p)"
  using assms by blast

lemma the_letter_on_ecclesiastical_offices_assigns_work_at_the_altar_to_a_presbyter_without_requiring_the_full_episcopal_office:
  fixes presbyter :: "'p"
    and isPresbyter bishop canConsecrate :: "'p \<Rightarrow> bool"
  assumes "isPresbyter presbyter"
    "\<not> bishop presbyter"
    "\<forall> p. isPresbyter p \<longrightarrow> canConsecrate p"
  shows "(canConsecrate presbyter \<and> \<not> bishop presbyter) \<and> \<not> (\<forall> p. canConsecrate p \<longrightarrow> bishop p)"
  using assms by blast

lemma baptismal_admission_can_ground_reception_without_granting_the_power_to_consecrate_in_christs_person:
  fixes priest lay :: "'p"
    and consecrates speaksFor ordained baptized mayReceive :: "'p \<Rightarrow> bool"
  assumes "consecrates priest"
    "\<forall> p. consecrates p \<longrightarrow> speaksFor p"
    "\<forall> p. speaksFor p \<longrightarrow> ordained p"
    "baptized lay"
    "\<forall> p. baptized p \<longrightarrow> mayReceive p"
    "\<not> ordained lay"
  shows "ordained priest \<and> mayReceive lay \<and> \<not> consecrates lay"
proof -
  have ord: "ordained priest" by (rule speaking_in_christs_person_presupposes_the_power_conferred_in_priestly_ordination[where minister=priest and consecrates=consecrates and speaksForChrist=speaksFor and ordainedPriest=ordained, OF assms(1-3)])
  from ord assms(2-6) show ?thesis by blast
qed

lemma the_exclusion_of_several_baptizers_transfers_to_the_eucharist_only_if_equal_ministerial_power_fixes_the_same_mode_of_collaboration:
  fixes baptism eucharist :: "'r"
    and equalPower :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and sharedAction :: "'r \<Rightarrow> bool"
  assumes "equalPower eucharist baptism"
    "\<not> sharedAction baptism"
    "\<forall> r s. equalPower r s \<longrightarrow> sharedAction r \<longrightarrow> sharedAction s"
  shows "\<not> sharedAction eucharist"
  using assms by blast

lemma the_apostles_association_at_the_supper_supplies_a_reported_example_different_from_the_commission_to_baptize:
  fixes baptism supper :: "'r"
    and jointlyExemplified :: "'r \<Rightarrow> bool"
  assumes "\<not> jointlyExemplified baptism \<and> jointlyExemplified supper"
  shows "baptism \<noteq> supper \<and> \<not> (\<forall> r. \<not> jointlyExemplified r)"
  using assms by metis

lemma one_sufficient_minister_excludes_concelebration_only_if_every_additional_minister_would_be_superfluous_in_the_rite:
  fixes rite :: "'e"
    and oneSuffices redundant allowed :: "'e \<Rightarrow> bool"
  assumes "oneSuffices rite"
    "\<forall> e. oneSuffices e \<longrightarrow> redundant e"
    "\<forall> e. redundant e \<longrightarrow> \<not> allowed e"
  shows "\<not> allowed rite"
  using assms by blast

lemma distinct_ministers_can_act_in_one_principals_person_without_multiplying_principal_agents:
  fixes first second christ :: "'p"
    and principal :: "'p \<Rightarrow> 'p"
  assumes "first \<noteq> second"
    "principal first = christ"
    "principal second = christ"
  shows "(first \<noteq> second \<and> principal first = principal second) \<and> \<not> (\<forall> p q. principal p = principal q \<longrightarrow> p = q)"
  using assms by metis

lemma the_objection_from_unity_identifies_unity_of_the_church_with_numerical_singleness_of_all_the_ministers:
  fixes first second :: "'p"
    and inOneBody :: "'p \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "\<forall> p q. inOneBody p \<longrightarrow> inOneBody q \<longrightarrow> p = q"
  shows "\<not> (inOneBody first \<and> inOneBody second)"
  using assms by blast

lemma ecclesial_unity_can_be_instantiated_by_distinct_members_belonging_to_the_same_body:
  fixes first second :: "'p"
    and church :: "'c"
    and member :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "member first church \<and> member second church"
  shows "\<exists> c. member first c \<and> member second c \<and> first \<noteq> second"
  using assms by blast

lemma the_custom_of_newly_ordained_priests_celebrating_with_their_bishop_supplies_a_counterinstance_to_an_absolute_denial_of_joint_celebration:
  fixes church :: "'c"
    and practiced possible :: "'c \<Rightarrow> bool"
  assumes "practiced church"
    "\<forall> c. practiced c \<longrightarrow> possible c"
  shows "\<not> (\<forall> c. \<not> possible c)"
  using assms by blast

lemma concelebrants_can_perform_distinct_acts_of_utterance_and_direct_them_to_the_same_instant_of_consecration:
  fixes first second :: "'p"
    and instant :: "'t"
    and intends pronounces :: "'p \<Rightarrow> 't"
  assumes "first \<noteq> second"
    "intends first = instant"
    "intends second = instant"
    "pronounces first \<noteq> pronounces second"
  shows "(first \<noteq> second \<and> intends first = intends second) \<and> \<not> (\<forall> p q. intends p = intends q \<longrightarrow> pronounces p = pronounces q)"
proof -
  have joint: "first \<noteq> second \<and> intends first = intends second"
    by (rule many_concelebrants_can_direct_their_acts_to_one_instant[where first=first and second=second and instant=instant and intendedInstant=intends, OF assms(1-3)])
  from joint assms(4) show ?thesis by blast
qed

end
