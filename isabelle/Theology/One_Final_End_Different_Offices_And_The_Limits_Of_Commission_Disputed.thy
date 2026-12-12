theory One_Final_End_Different_Offices_And_The_Limits_Of_Commission_Disputed
  imports Religious_Communities_And_Ends Alms_Requests_And_The_Interpretation_Of_An_Outward_Sign_Disputed
begin

lemma gregorys_total_gift_can_be_common_to_two_institutions_with_different_works:
  fixes work :: "'c \<Rightarrow> 'a"
    and endOf :: "'c \<Rightarrow> 'e"
    and first second :: "'c"
  assumes "work first \<noteq> work second"
    "endOf first = endOf second"
  shows "\<not> (\<forall> x y. endOf x = endOf y \<longrightarrow> work x = work y)"
  by (rule one_common_end_of_charity_can_be_pursued_through_distinct_works[where work=work and ultimateEnd=endOf and first=first and second=second, OF assms])

lemma a_wholehearted_gift_of_service_can_receive_different_specifications_from_the_work_and_its_preparation:
  fixes work :: "'c \<Rightarrow> 'a"
    and endOf :: "'c \<Rightarrow> 'e"
    and first second :: "'c"
  assumes "work first \<noteq> work second"
    "endOf first = endOf second"
  shows "\<not> (\<forall> x y. endOf x = endOf y \<longrightarrow> work x = work y)"
  by (rule gregorys_total_gift_can_be_common_to_two_institutions_with_different_works[where work=work and endOf=endOf and first=first and second=second, OF assms])

lemma solitude_and_mutual_society_can_be_different_preparations_for_a_shared_commitment:
  fixes aids :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and solitude company :: "'a"
    and commitment :: "'v"
  assumes "aids solitude commitment"
    "aids company commitment"
    "solitude \<noteq> company"
  shows "\<not> (\<forall> a b. aids a commitment \<longrightarrow> aids b commitment \<longrightarrow> a = b)"
  using assms by blast

lemma the_common_vow_of_continence_can_be_observed_with_the_help_of_more_than_one_form_of_life:
  fixes aids :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and solitude company :: "'a"
    and commitment :: "'v"
  assumes "aids solitude commitment"
    "aids company commitment"
    "solitude \<noteq> company"
  shows "\<not> (\<forall> a b. aids a commitment \<longrightarrow> aids b commitment \<longrightarrow> a = b)"
  by (rule solitude_and_mutual_society_can_be_different_preparations_for_a_shared_commitment[where aids=aids and solitude=solitude and company=company and commitment=commitment, OF assms])

lemma the_same_episcopal_office_across_cities_can_be_exercised_toward_different_forms_of_religious_training:
  fixes director :: "'c \<Rightarrow> 'b"
    and discipline :: "'c \<Rightarrow> 'd"
    and first second :: "'c"
  assumes "director first = director second"
    "discipline first \<noteq> discipline second"
  shows "\<not> (\<forall> x y. director x = director y \<longrightarrow> discipline x = discipline y)"
  using assms by blast

lemma unity_on_the_side_of_the_forming_office_does_not_entail_uniformity_of_all_the_recipients:
  fixes director :: "'c \<Rightarrow> 'b"
    and discipline :: "'c \<Rightarrow> 'd"
    and first second :: "'c"
  assumes "director first = director second"
    "discipline first \<noteq> discipline second"
  shows "\<not> (\<forall> x y. director x = director y \<longrightarrow> discipline x = discipline y)"
  by (rule the_same_episcopal_office_across_cities_can_be_exercised_toward_different_forms_of_religious_training[where director=director and discipline=discipline and first=first and second=second, OF assms])

lemma ordered_differences_in_end_or_method_can_avoid_the_pointless_duplication_addressed_by_the_decretal:
  fixes work :: "'c \<Rightarrow> 'w"
    and redundant :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and first second :: "'c"
  assumes "work first \<noteq> work second"
    "\<forall> x y. redundant x y \<longrightarrow> work x = work y"
  shows "\<not> redundant first second"
  using assms by blast

lemma a_distinction_of_actual_work_excludes_the_specified_form_of_redundant_foundation:
  fixes work :: "'c \<Rightarrow> 'w"
    and redundant :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and first second :: "'c"
  assumes "work first \<noteq> work second"
    "\<forall> x y. redundant x y \<longrightarrow> work x = work y"
  shows "\<not> redundant first second"
  by (rule ordered_differences_in_end_or_method_can_avoid_the_pointless_duplication_addressed_by_the_decretal[where work=work and redundant=redundant and first=first and second=second, OF assms])

lemma the_variety_of_the_queens_adornment_supplies_the_earlier_psalm_example_of_distinct_gifts_in_one_subject:
  fixes adorns :: "'g \<Rightarrow> 'c \<Rightarrow> bool"
    and teaching confession :: "'g"
    and queen :: "'c"
  assumes "adorns teaching queen"
    "adorns confession queen"
    "teaching \<noteq> confession"
  shows "\<not> (\<forall> a d. adorns a queen \<longrightarrow> adorns d queen \<longrightarrow> a = d)"
  by (rule the_queens_varied_adornment_in_the_psalm_gloss_can_refer_to_distinct_forms_of_goodness_in_one_church[where adorns=adorns and teaching=teaching and confession=confession and queen=queen, OF assms])

lemma an_undivided_end_of_divine_service_can_be_preserved_in_a_work_done_for_a_neighbor:
  fixes servesNeighbor forGod derivesFromContemplation :: "'a \<Rightarrow> bool"
    and visit :: "'a"
  assumes "servesNeighbor visit"
    "forGod visit"
    "\<forall> a. servesNeighbor a \<longrightarrow> forGod a \<longrightarrow> derivesFromContemplation a"
  shows "servesNeighbor visit \<and> derivesFromContemplation visit"
  using assms by blast

lemma a_neighbors_good_sought_for_gods_sake_can_be_the_outward_work_of_an_intention_formed_by_contemplation:
  fixes servesNeighbor forGod derivesFromContemplation :: "'a \<Rightarrow> bool"
    and visit :: "'a"
  assumes "servesNeighbor visit"
    "forGod visit"
    "\<forall> a. servesNeighbor a \<longrightarrow> forGod a \<longrightarrow> derivesFromContemplation a"
  shows "servesNeighbor visit \<and> derivesFromContemplation visit"
  by (rule an_undivided_end_of_divine_service_can_be_preserved_in_a_work_done_for_a_neighbor[where servesNeighbor=servesNeighbor and forGod=forGod and derivesFromContemplation=derivesFromContemplation and visit=visit, OF assms])

lemma a_common_prohibition_on_forensic_advocacy_does_not_transfer_every_monastic_observance_to_canons_regular:
  fixes monks canons :: "'a \<Rightarrow> bool"
    and advocacy peculiar :: "'a"
  assumes "monks advocacy \<and> canons advocacy"
    "monks peculiar \<and> \<not> canons peculiar"
  shows "(\<exists> a. monks a \<and> canons a) \<and> \<not> (\<forall> a. monks a \<longleftrightarrow> canons a)"
  using assms by blast

lemma the_decretals_limited_comparison_can_hold_even_where_another_observance_binds_only_one_of_the_two_groups:
  fixes monks canons :: "'a \<Rightarrow> bool"
    and advocacy peculiar :: "'a"
  assumes "monks advocacy \<and> canons advocacy"
    "monks peculiar \<and> \<not> canons peculiar"
  shows "(\<exists> a. monks a \<and> canons a) \<and> \<not> (\<forall> a. monks a \<longleftrightarrow> canons a)"
  by (rule a_common_prohibition_on_forensic_advocacy_does_not_transfer_every_monastic_observance_to_canons_regular[where monks=monks and canons=canons and advocacy=advocacy and peculiar=peculiar, OF assms])

lemma johns_account_of_disciples_chosen_out_of_the_world_and_present_in_it_distinguishes_presence_from_attachment:
  fixes present attached serves :: "'p \<Rightarrow> bool"
    and disciple :: "'p"
  assumes "present disciple \<and> \<not> attached disciple"
    "serves disciple"
  shows "serves disciple \<and> \<not> (\<forall> p. present p \<longrightarrow> attached p)"
  using assms by blast

lemma the_two_sayings_in_john_and_the_two_parts_of_jamess_precept_are_compatible_on_the_distinction_of_presence_and_affection:
  fixes present attached serves :: "'p \<Rightarrow> bool"
    and disciple :: "'p"
  assumes "present disciple \<and> \<not> attached disciple"
    "serves disciple"
  shows "serves disciple \<and> \<not> (\<forall> p. present p \<longrightarrow> attached p)"
  by (rule johns_account_of_disciples_chosen_out_of_the_world_and_present_in_it_distinguishes_presence_from_attachment[where present=present and attached=attached and serves=serves and disciple=disciple, OF assms])

lemma the_visit_to_a_widow_in_james_can_supply_a_charitable_end_for_a_community:
  fixes aids charitable fitting :: "'a \<Rightarrow> bool"
    and visit :: "'a"
  assumes "aids visit"
    "\<forall> a. aids a \<longrightarrow> charitable a"
    "\<forall> a. charitable a \<longrightarrow> fitting a"
  shows "fitting visit"
  by (rule the_love_of_neighbor_can_supply_an_end_for_an_active_religious_community[where helpsNeighbor=aids and workOfCharity=charitable and admissibleAim=fitting and hospitality=visit, OF assms])

lemma the_universal_reading_of_the_sermon_on_the_mount_repeats_the_earlier_objections_assumption:
  fixes resists violates wrong :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. resists a \<longrightarrow> violates a"
    "\<forall> a. violates a \<longrightarrow> wrong a"
  shows "\<forall> a. resists a \<longrightarrow> wrong a"
  by (rule the_objection_joins_the_sermon_on_the_mount_and_romans_under_a_universal_reading_of_nonresistance[where outwardResistance=resists and contradictsPrecept=violates and wrongful=wrong, OF assms])

lemma forgiving_an_injury_to_oneself_does_not_dispose_of_an_entitlement_held_for_someone_else:
  fixes own entrusted mayWaive :: "'c \<Rightarrow> bool"
    and mine neighbors :: "'c"
  assumes "own mine"
    "entrusted neighbors"
    "\<forall> c. own c \<longrightarrow> mayWaive c"
    "\<forall> c. entrusted c \<longrightarrow> \<not> mayWaive c"
  shows "mayWaive mine \<and> \<not> mayWaive neighbors"
  using assms by blast

lemma the_canonical_restriction_on_secular_advocacy_admits_a_case_of_authorized_assistance_to_the_poor:
  fixes forGain charitable authorized moderate permitted :: "'a \<Rightarrow> bool"
    and gain service :: "'a"
  assumes "forGain gain"
    "charitable service \<and> authorized service \<and> moderate service"
    "\<forall> a. forGain a \<longrightarrow> \<not> permitted a"
    "\<forall> a. charitable a \<longrightarrow> authorized a \<longrightarrow> moderate a \<longrightarrow> permitted a"
  shows "\<not> permitted gain \<and> permitted service"
  by (rule pauls_prohibition_of_entanglement_for_gain_does_not_exclude_an_action_for_a_neighbors_need[where forGain=forGain and charitable=charitable and authorized=authorized and moderate=moderate and permitted=permitted and investment=gain and service=service, OF assms])

lemma distinguishing_advocacy_for_gain_from_entrusted_charitable_service_limits_the_objectors_comparison:
  fixes forGain charitable authorized moderate permitted :: "'a \<Rightarrow> bool"
    and gain service :: "'a"
  assumes "forGain gain"
    "charitable service \<and> authorized service \<and> moderate service"
    "\<forall> a. forGain a \<longrightarrow> \<not> permitted a"
    "\<forall> a. charitable a \<longrightarrow> authorized a \<longrightarrow> moderate a \<longrightarrow> permitted a"
  shows "\<not> permitted gain \<and> permitted service"
  by (rule the_canonical_restriction_on_secular_advocacy_admits_a_case_of_authorized_assistance_to_the_poor[where forGain=forGain and charitable=charitable and authorized=authorized and moderate=moderate and permitted=permitted and gain=gain and service=service, OF assms])

lemma a_medieval_penitential_prohibition_and_a_prescribed_service_can_have_different_objects:
  fixes secular excluded assigned :: "'a \<Rightarrow> bool"
    and returnToOffice penance :: "'a"
  assumes "secular returnToOffice"
    "\<forall> a. secular a \<longrightarrow> excluded a"
    "assigned penance"
    "\<forall> a. assigned a \<longrightarrow> \<not> excluded a"
  shows "excluded returnToOffice \<and> \<not> (\<forall> a. excluded a)"
  using assms by blast

lemma the_reported_penitential_assignment_limits_the_scope_of_the_prohibition_on_return_to_secular_office:
  fixes secular excluded assigned :: "'a \<Rightarrow> bool"
    and returnToOffice penance :: "'a"
  assumes "secular returnToOffice"
    "\<forall> a. secular a \<longrightarrow> excluded a"
    "assigned penance"
    "\<forall> a. assigned a \<longrightarrow> \<not> excluded a"
  shows "excluded returnToOffice \<and> \<not> (\<forall> a. excluded a)"
  by (rule a_medieval_penitential_prohibition_and_a_prescribed_service_can_have_different_objects[where secular=secular and excluded=excluded and assigned=assigned and returnToOffice=returnToOffice and penance=penance, OF assms])

lemma a_private_profession_is_no_source_of_the_public_authority_required_in_isidores_description:
  fixes ownAuthority commissioned authorized :: "'p \<Rightarrow> bool"
    and member :: "'p"
  assumes "\<not> ownAuthority member"
    "commissioned member"
    "\<forall> p. commissioned p \<longrightarrow> authorized p"
  shows "authorized member \<and> \<not> ownAuthority member"
  using assms by blast

lemma a_public_commission_can_supply_authority_which_a_private_person_does_not_possess_by_profession:
  fixes ownAuthority commissioned authorized :: "'p \<Rightarrow> bool"
    and member :: "'p"
  assumes "\<not> ownAuthority member"
    "commissioned member"
    "\<forall> p. commissioned p \<longrightarrow> authorized p"
  shows "authorized member \<and> \<not> ownAuthority member"
  by (rule a_private_profession_is_no_source_of_the_public_authority_required_in_isidores_description[where ownAuthority=ownAuthority and commissioned=commissioned and authorized=authorized and member=member, OF assms])

lemma augustines_citation_of_david_to_boniface_qualifies_the_proposed_universal_moral_exclusion:
  fixes heldOffice commended :: "'p \<Rightarrow> bool"
    and david :: "'p"
  assumes "heldOffice david"
    "commended david"
  shows "\<not> (\<forall> p. heldOffice p \<longrightarrow> \<not> commended p)"
  using assms by blast

lemma the_disciplinary_relation_of_a_pupil_can_coexist_with_teaching_delegated_by_the_superior:
  fixes underDirection teaches :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and minister superior pupil :: "'p"
  assumes "underDirection minister superior"
    "teaches minister pupil"
  shows "(\<exists> p. underDirection minister p) \<and> (\<exists> p. teaches minister p)"
  using assms by blast

lemma a_minister_can_receive_direction_from_a_prelate_and_give_instruction_to_a_different_person:
  fixes underDirection teaches :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and minister superior pupil :: "'p"
  assumes "underDirection minister superior"
    "teaches minister pupil"
  shows "(\<exists> p. underDirection minister p) \<and> (\<exists> p. teaches minister p)"
  by (rule the_disciplinary_relation_of_a_pupil_can_coexist_with_teaching_delegated_by_the_superior[where underDirection=underDirection and teaches=teaches and minister=minister and superior=superior and pupil=pupil, OF assms])

lemma service_under_a_prelates_authority_can_be_a_communitys_ordinary_work_without_the_community_holding_the_prelates_office:
  fixes ordinary assists authorized :: "'p \<Rightarrow> bool"
    and prelate minister :: "'p"
  assumes "ordinary prelate"
    "assists minister \<and> \<not> ordinary minister"
    "\<forall> p. assists p \<longrightarrow> authorized p"
  shows "ordinary prelate \<and> authorized minister \<and> \<not> ordinary minister"
  using assms by blast

lemma the_institutional_end_of_assisting_the_prelate_preserves_the_distinction_between_commission_and_ordinary_office:
  fixes ordinary assists authorized :: "'p \<Rightarrow> bool"
    and prelate minister :: "'p"
  assumes "ordinary prelate"
    "assists minister \<and> \<not> ordinary minister"
    "\<forall> p. assists p \<longrightarrow> authorized p"
  shows "ordinary prelate \<and> authorized minister \<and> \<not> ordinary minister"
  by (rule service_under_a_prelates_authority_can_be_a_communitys_ordinary_work_without_the_community_holding_the_prelates_office[where ordinary=ordinary and assists=assists and authorized=authorized and prelate=prelate and minister=minister, OF assms])

lemma an_unbounded_candidate_pool_does_not_make_a_selection_of_commissioned_ministers_unbounded:
  "(\<forall>n::nat. \<exists>m. n < m) \<and> \<not> (\<forall>n::nat. n < 2)"
  by (auto intro: lessI)

lemma a_limit_set_by_those_entrusted_with_selection_can_exclude_a_candidate_despite_membership:
  fixes member selected authorized :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "member candidate"
    "\<not> selected candidate"
    "\<forall> p. authorized p \<longrightarrow> selected p"
  shows "member candidate \<and> \<not> authorized candidate"
  using assms by blast

lemma a_freely_offered_service_does_not_of_itself_add_an_enforceable_claim_against_each_hearer:
  fixes publicCharge owedByLaw owedInCharity :: "'p \<Rightarrow> bool"
    and ordinary helper :: "'p"
  assumes "publicCharge ordinary"
    "\<forall> p. publicCharge p \<longrightarrow> owedByLaw p"
    "owedInCharity helper \<and> \<not> owedByLaw helper"
  shows "owedByLaw ordinary \<and> owedInCharity helper \<and> \<not> (\<forall> p. owedInCharity p \<longrightarrow> owedByLaw p)"
  using assms by blast

lemma the_duty_of_charity_to_a_volunteer_differs_from_a_legal_due_to_the_ordinary_minister:
  fixes publicCharge owedByLaw owedInCharity :: "'p \<Rightarrow> bool"
    and ordinary helper :: "'p"
  assumes "publicCharge ordinary"
    "\<forall> p. publicCharge p \<longrightarrow> owedByLaw p"
    "owedInCharity helper \<and> \<not> owedByLaw helper"
  shows "owedByLaw ordinary \<and> owedInCharity helper \<and> \<not> (\<forall> p. owedInCharity p \<longrightarrow> owedByLaw p)"
  by (rule a_freely_offered_service_does_not_of_itself_add_an_enforceable_claim_against_each_hearer[where publicCharge=publicCharge and owedByLaw=owedByLaw and owedInCharity=owedInCharity and ordinary=ordinary and helper=helper, OF assms])

lemma lukes_mission_of_the_seventy_two_does_not_assign_each_helper_a_determinate_parish:
  fixes assists fixedParish resemblesDisciples :: "'p \<Rightarrow> bool"
    and itinerant :: "'p"
  assumes "assists itinerant"
    "\<not> fixedParish itinerant"
    "\<forall> p. assists p \<longrightarrow> resemblesDisciples p"
  shows "resemblesDisciples itinerant \<and> \<not> (\<forall> p. resemblesDisciples p \<longrightarrow> fixedParish p)"
  using assms by blast

lemma assisting_a_bishop_can_resemble_the_mission_in_luke_without_a_permanent_parish_assignment:
  fixes assists fixedParish resemblesDisciples :: "'p \<Rightarrow> bool"
    and itinerant :: "'p"
  assumes "assists itinerant"
    "\<not> fixedParish itinerant"
    "\<forall> p. assists p \<longrightarrow> resemblesDisciples p"
  shows "resemblesDisciples itinerant \<and> \<not> (\<forall> p. resemblesDisciples p \<longrightarrow> fixedParish p)"
  by (rule lukes_mission_of_the_seventy_two_does_not_assign_each_helper_a_determinate_parish[where assists=assists and fixedParish=fixedParish and resemblesDisciples=resemblesDisciples and itinerant=itinerant, OF assms])

lemma cassians_nesteros_counts_teaching_and_care_of_the_sick_among_works_that_can_express_piety:
  fixes servesNeighbor suited :: "'a \<Rightarrow> bool"
    and teaching nursing :: "'a"
  assumes "servesNeighbor teaching \<and> servesNeighbor nursing"
    "\<forall> a. servesNeighbor a \<longrightarrow> suited a"
  shows "suited nursing \<and> suited teaching"
  using assms by blast

end
