theory The_Promised_Spirit_And_The_Consecration_Of_Chrism
  imports The_Orders_Of_Reception_Perfection_And_Necessity Lombard_Baptismal_Ministry_And_Confirmation_Arguments Removing_An_Obstacle_And_Distinguishing_The_Offices_Of_Teachers
begin

lemma requiring_explicit_scriptural_institution_for_an_efficacious_sacrament_excludes_confirmation_on_the_objections_reading:
  fixes rite :: "'r"
    and explicitText instituted efficacious :: "'r \<Rightarrow> bool"
  assumes "\<not> explicitText rite"
    "\<forall> r. instituted r \<longrightarrow> explicitText r"
    "\<forall> r. efficacious r \<longrightarrow> instituted r"
  shows "\<not> efficacious rite"
proof
  assume "efficacious rite"
  hence "instituted rite" using assms(3) by blast
  thus False using identifying_divine_institution_with_explicit_scriptural_mention_would_exclude_an_unrecorded_practice[where practice=rite and explicitInScripture=explicitText and instituted=instituted, OF assms(1-2)] by contradiction
qed

lemma a_later_council_and_the_apostles_are_excluded_as_principal_institutors_on_the_criterion_of_excellence:
  fixes christ council apostles :: "'p"
    and institutes givesPower :: "'p \<Rightarrow> bool"
  assumes "council \<noteq> christ"
    "apostles \<noteq> christ"
    "\<forall> x. institutes x \<longrightarrow> givesPower x"
    "\<forall> x. givesPower x \<longrightarrow> x = christ"
  shows "\<not> institutes council \<and> \<not> institutes apostles"
proof (intro conjI)
  show "\<not> institutes council" by (rule the_author_of_the_power_provides_the_criterion_for_institution_of_an_efficacious_sign[where god=christ and alleged=council and givesPower=givesPower, OF assms(1,3,4)])
  show "\<not> institutes apostles" by (rule the_author_of_the_power_provides_the_criterion_for_institution_of_an_efficacious_sign[where god=christ and alleged=apostles and givesPower=givesPower, OF assms(2,3,4)])
qed

lemma pauls_examples_of_prefiguration_support_the_exclusion_only_with_a_universal_requirement:
  fixes confirmation washing food :: "'r"
    and figure sacrament :: "'r \<Rightarrow> bool"
  assumes "figure washing \<and> figure food"
    "\<not> figure confirmation"
    "\<forall> x. sacrament x \<longrightarrow> figure x"
  shows "(figure washing \<and> figure food) \<and> \<not> sacrament confirmation"
  using assms by blast

lemma a_rite_of_fullness_lacks_an_old_law_counterpart_on_the_premise_that_the_earlier_law_brought_nothing_to_perfection:
  fixes old counterpart perfects :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. old r \<longrightarrow> \<not> perfects r"
    "\<forall> r. counterpart r \<longrightarrow> perfects r"
  shows "\<not> (\<exists> r. old r \<and> counterpart r)"
  using assms by blast

lemma the_saved_baptized_child_without_confirmation_refutes_the_indispensability_assumed_by_the_objection:
  fixes child :: "'p"
    and saved baptized confirmed :: "'p \<Rightarrow> bool"
  assumes "saved child \<and> baptized child \<and> \<not> confirmed child"
  shows "(saved child \<and> baptized child) \<and> \<not> (\<forall> p. saved p \<longrightarrow> confirmed p)"
  by (rule a_baptized_child_who_attains_salvation_without_the_other_rites_refutes_their_universal_individual_necessity[where child=child and saved=saved and baptized=baptized and ordained=confirmed, OF assms(1)])

lemma a_help_toward_spiritual_perfection_can_be_necessary_in_one_respect_although_an_infant_can_attain_the_end_without_it:
  fixes confirmation :: "'m"
    and improves indispensable superfluous :: "'m \<Rightarrow> bool"
  assumes "improves confirmation \<and> \<not> indispensable confirmation"
    "\<forall> m. improves m \<longrightarrow> \<not> superfluous m"
  shows "(\<not> indispensable confirmation \<and> \<not> superfluous confirmation) \<and> \<not> (\<forall> m. indispensable m \<or> superfluous m)"
  by (rule a_means_that_improves_the_journey_can_have_a_purpose_although_the_destination_is_attainable_without_it[where aid=confirmation and improves=improves and indispensable=indispensable and superfluous=superfluous, OF assms(1-2)])

lemma conformity_would_require_a_record_of_christs_reception_only_if_every_conformity_imitated_his_reception_of_the_same_rite:
  fixes confirmation :: "'r"
    and conformity imitation recorded :: "'r \<Rightarrow> bool"
  assumes "\<not> recorded confirmation"
    "\<forall> r. conformity r \<longrightarrow> imitation r"
    "\<forall> r. imitation r \<longrightarrow> recorded r"
  shows "\<not> conformity confirmation"
  using assms by blast

lemma fullness_from_personal_union_precedes_its_manifestation_at_the_jordan:
  fixes conception jordan :: "'t"
    and united full :: "'t \<Rightarrow> bool"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "united conception"
    "\<forall> t. united t \<longrightarrow> full t"
    "before conception jordan"
  shows "full conception \<and> \<not> (\<forall> t. before t jordan \<longrightarrow> \<not> full t)"
proof -
  have early: "full conception" by (rule personal_union_at_conception_places_the_fullness_of_grace_there[where firstInstant=conception and graceFromUnion=full and unitedToWord=united, OF assms(1-2)])
  show ?thesis using early assms(3) by blast
qed

lemma the_two_great_sacraments_in_the_letter_cannot_be_ranked_by_a_single_order_of_strength_and_remission:
  fixes baptism confirmation :: "'r"
    and strength remission :: "'r \<Rightarrow> nat"
  assumes "strength baptism < strength confirmation"
    "remission confirmation < remission baptism"
  shows "\<not> (\<forall> x y. strength x < strength y \<longrightarrow> remission x < remission y)"
  by (rule superiority_for_strengthening_is_compatible_with_baptisms_priority_for_remission[where baptism=baptism and confirmation=confirmation and strength=strength and remission=remission, OF assms(1-2)])

lemma the_pentecost_instance_defeats_a_requirement_of_chrism_for_every_gift_of_the_spirit:
  fixes pentecost :: "'e"
    and receives chrism :: "'e \<Rightarrow> bool"
  assumes "receives pentecost"
    "\<not> chrism pentecost"
  shows "\<not> (\<forall> e. receives e \<longrightarrow> chrism e)"
  using assms by blast

lemma peter_speaking_before_the_spirit_fell_supplies_an_extraordinary_case_outside_the_ordinary_material_rule:
  fixes speech ordinary :: "'e"
    and receives chrism sign :: "'e \<Rightarrow> bool"
  assumes "receives speech \<and> sign speech \<and> \<not> chrism speech"
    "receives ordinary \<and> \<not> sign ordinary"
    "\<forall> e. receives e \<longrightarrow> \<not> sign e \<longrightarrow> chrism e"
  shows "(sign speech \<and> \<not> chrism speech) \<and> chrism ordinary \<and> \<not> (\<forall> e. receives e \<longrightarrow> chrism e)"
  using assms by blast

lemma the_inference_from_water_to_a_simple_confirmatory_matter_requires_preservation_of_material_simplicity_under_perfection:
  fixes baptism confirmation :: "'r"
    and simple composite :: "'r \<Rightarrow> bool"
  assumes "simple baptism"
    "simple baptism \<longrightarrow> simple confirmation"
    "\<forall> r. simple r \<longrightarrow> \<not> composite r"
  shows "\<not> composite confirmation"
  using assms by blast

lemma one_spirit_can_be_the_source_of_distinct_gifts_and_so_supply_a_rationale_for_composite_signification:
  fixes first second :: "'g"
    and spirit :: "'s"
    and source :: "'g \<Rightarrow> 's"
  assumes "first \<noteq> second"
    "source first = spirit"
    "source second = spirit"
  shows "source first = source second \<and> \<not> (\<forall> x y. source x = source y \<longrightarrow> x = y)"
  using assms by metis

lemma several_substances_capable_of_anointing_exclude_uniqueness_if_anointing_ability_alone_determines_admissibility:
  fixes olive nut :: "'o"
    and anoints apt :: "'o \<Rightarrow> bool"
  assumes "nut \<noteq> olive"
    "anoints nut"
    "\<forall> x. anoints x \<longrightarrow> apt x"
  shows "apt nut \<and> \<not> (\<forall> x. apt x \<longrightarrow> x = olive)"
  using assms by blast

lemma a_liquid_can_share_anointing_capacity_without_sharing_the_further_symbolic_properties_assigned_to_olive_oil:
  fixes olive nut :: "'o"
    and anoints associated :: "'o \<Rightarrow> bool"
  assumes "anoints olive \<and> associated olive"
    "anoints nut \<and> \<not> associated nut"
  shows "(anoints olive \<and> anoints nut) \<and> \<not> (\<forall> x. anoints x \<longrightarrow> associated x)"
  using assms by blast

lemma the_objection_from_scarcity_transfers_baptisms_universal_local_availability_condition_to_confirmation:
  fixes place :: "'l"
    and localSupply :: "'l \<Rightarrow> bool"
    and suitable :: "bool"
  assumes "\<not> localSupply place"
    "suitable \<longrightarrow> (\<forall> l. localSupply l)"
  shows "\<not> suitable"
  using assms by blast

lemma transportability_can_satisfy_a_distribution_requirement_in_a_place_without_local_production:
  fixes remote :: "'l"
    and found deliverable :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. deliverable l"
    "\<not> found remote"
  shows "(\<forall> l. deliverable l) \<and> \<not> (\<forall> l. deliverable l \<longrightarrow> found l)"
  using assms by blast

lemma the_gregorian_canon_identifies_chrism_in_a_reservation_of_ministry_without_prohibiting_its_use_by_the_bishop:
  fixes bishop presbyter :: "'m"
    and maySign usesChrism :: "'m \<Rightarrow> bool"
  assumes "maySign bishop"
    "\<not> maySign presbyter"
    "\<forall> m. maySign m \<longrightarrow> usesChrism m"
  shows "(maySign bishop \<and> usesChrism bishop) \<and> bishop \<noteq> presbyter"
  using assms by metis

lemma transferring_baptisms_emergency_exception_to_chrism_requires_a_common_preparation_condition:
  fixes baptism confirmation :: "'r"
    and priorRequired :: "'r \<Rightarrow> bool"
  assumes "\<not> priorRequired baptism"
    "priorRequired confirmation \<longrightarrow> priorRequired baptism"
  shows "\<not> priorRequired confirmation"
  using assms by blast

lemma the_objection_from_augustines_word_and_element_repeats_a_consecration_only_on_the_assumption_of_one_identical_function:
  fixes previous spoken :: "'a"
    and office :: "'a \<Rightarrow> 'f"
    and duplicates :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "office previous = office spoken"
    "\<forall> a b. office a = office b \<longrightarrow> duplicates a b"
  shows "duplicates previous spoken"
  using assms by blast

lemma the_formation_of_an_instrument_can_precede_its_exercise_through_the_principal_agent:
  fixes use reserve :: "'t"
    and blessed applied acting :: "'t \<Rightarrow> bool"
  assumes "blessed use \<and> applied use"
    "\<forall> t. blessed t \<longrightarrow> applied t \<longrightarrow> acting t"
    "blessed reserve \<and> \<not> applied reserve"
    "\<forall> t. acting t \<longrightarrow> applied t"
  shows "(blessed reserve \<and> \<not> acting reserve) \<and> acting use"
proof -
  have unused: "\<not> applied reserve" using assms(3) by blast
  have stages: "acting use \<and> \<not> acting reserve" by (rule the_ministers_use_under_christs_blessing_supplies_the_occasion_of_an_instruments_power[where use=use and finished=reserve and acting=acting and blessing=blessed and applied=applied, OF assms(1,2) unused assms(4)])
  show ?thesis using stages assms(3) by blast
qed

lemma requiring_every_consecrated_thing_to_receive_grace_as_its_subject_would_exclude_chrism:
  fixes chrism :: "'e"
    and receives consecrated :: "'e \<Rightarrow> bool"
  assumes "\<not> receives chrism"
    "\<forall> e. consecrated e \<longrightarrow> receives e"
  shows "\<not> consecrated chrism"
  using assms by blast

lemma the_matter_transmits_the_gift_to_a_recipient_and_can_therefore_be_consecrated_in_its_instrumental_capacity:
  fixes chrism person :: "'e"
    and instrument receives :: "'e \<Rightarrow> bool"
    and serves :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "serves chrism person"
    "\<forall> m p. serves m p \<longrightarrow> instrument m \<and> receives p"
    "\<not> receives chrism"
  shows "(instrument chrism \<and> receives person) \<and> chrism \<noteq> person \<and> \<not> (\<forall> x. instrument x \<longrightarrow> receives x)"
  using assms by metis

lemma the_letter_to_decentius_distinguishes_permission_to_anoint_with_consecrated_chrism_from_permission_to_seal_the_forehead:
  fixes presbyter :: "'m"
    and mayAnoint consecratedMaterial maySeal :: "'m \<Rightarrow> bool"
  assumes "mayAnoint presbyter"
    "\<forall> m. mayAnoint m \<longrightarrow> consecratedMaterial m"
    "\<not> maySeal presbyter"
  shows "(mayAnoint presbyter \<and> consecratedMaterial presbyter) \<and> \<not> (\<forall> m. consecratedMaterial m \<longrightarrow> maySeal m)"
  using assms by blast

end
