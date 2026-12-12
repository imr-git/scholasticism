theory The_Pastoral_Promise_The_Parish_And_The_Comparison_Of_Offices_Disputed
  imports The_Perfection_Of_Charity_The_Counsels_And_The_Two_Sons_Disputed
begin

datatype minister_case = EpiscopalCase | ParochialCase | ProfessedCase
fun has_particular_care :: "minister_case \<Rightarrow> bool" where
 "has_particular_care ProfessedCase = False" | "has_particular_care _ = True"
fun has_enduring_bond :: "minister_case \<Rightarrow> bool" where
 "has_enduring_bond ParochialCase = False" | "has_enduring_bond _ = True"
lemma a_threefold_division_of_growth_implies_three_classes_of_profession_only_if_each_stage_is_professed_as_an_end:
  fixes stage professedEnd :: "'s \<Rightarrow> bool"
    and beginning completion :: "'s"
  assumes "stage beginning \<and> \<not> professedEnd beginning"
    "stage completion \<and> professedEnd completion"
  shows "(\<exists> s. stage s \<and> professedEnd s) \<and> \<not> (\<forall> s. stage s \<longrightarrow> professedEnd s)"
  using assms by blast

lemma being_committed_to_the_goal_does_not_make_each_intermediate_stage_the_object_of_a_separate_profession:
  fixes professed :: "'s \<Rightarrow> bool"
    and start goal :: "'s"
  assumes "professed goal"
    "\<forall> s. professed s \<longrightarrow> s = goal"
    "start \<noteq> goal"
  shows "professed goal \<and> \<not> professed start"
  using assms by blast

lemma the_accusation_of_pretense_depends_on_what_the_profession_asserts_about_the_present:
  fixes claimsAttainment attained falseClaim :: "'p \<Rightarrow> bool"
    and novice :: "'p"
  assumes "claimsAttainment novice"
    "\<not> attained novice"
    "\<forall> p. claimsAttainment p \<longrightarrow> \<not> attained p \<longrightarrow> falseClaim p"
  shows "falseClaim novice"
  using assms by blast

lemma pauls_pursuit_in_philippians_can_make_a_profession_truthful_before_the_promised_end_is_attained:
  fixes professesPursuit intends attained sincere :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "professesPursuit pilgrim \<and> intends pilgrim"
    "\<not> attained pilgrim"
    "\<forall> p. professesPursuit p \<longrightarrow> intends p \<longrightarrow> sincere p"
  shows "sincere pilgrim \<and> \<not> (\<forall> p. sincere p \<longrightarrow> attained p)"
  using assms by blast

lemma the_excellence_of_the_love_shown_in_martyrdom_is_a_claim_about_an_act:
  fixes supremeAct professed :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "supremeAct witness"
    "\<not> professed witness"
  shows "\<not> (\<forall> p. supremeAct p \<longrightarrow> professed p)"
  using assms by blast

lemma an_act_expressing_perfect_charity_can_occur_outside_a_solemn_perpetual_obligation:
  fixes actOfLove permanentlyBound inState :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "actOfLove witness"
    "\<not> permanentlyBound witness"
    "\<forall> p. inState p \<longrightarrow> permanentlyBound p"
  shows "actOfLove witness \<and> \<not> inState witness"
  using assms by blast

lemma dionysiuss_two_ranks_can_share_a_solemn_enduring_undertaking_while_having_different_relations_to_perfecting:
  fixes solemn enduring stateOfLife :: "'p \<Rightarrow> bool"
    and monk bishop :: "'p"
  assumes "solemn monk \<and> enduring monk"
    "solemn bishop \<and> enduring bishop"
    "\<forall> p. solemn p \<longrightarrow> enduring p \<longrightarrow> stateOfLife p"
  shows "stateOfLife monk \<and> stateOfLife bishop"
  by (rule religious_profession_and_episcopal_consecration_can_share_a_formal_condition[where solemn=solemn and perpetual=enduring and recognizedState=stateOfLife and religious=monk and bishop=bishop, OF assms])

lemma the_identity_of_two_earlier_titles_would_establish_identity_of_offices_only_under_an_additional_rule_about_naming:
  fixes namedElder :: "'p \<Rightarrow> bool"
    and office :: "'p \<Rightarrow> 'o"
    and first second :: "'p"
  assumes "namedElder first \<and> namedElder second"
    "office first \<noteq> office second"
  shows "\<not> (\<forall> p q. namedElder p \<longrightarrow> namedElder q \<longrightarrow> office p = office q)"
  using assms by blast

lemma the_elders_addressed_as_overseers_in_acts_can_bear_two_designations_without_the_word_alone_determining_rank:
  fixes elder overseer :: "'p \<Rightarrow> bool"
    and ephesian :: "'p"
  assumes "elder ephesian"
    "overseer ephesian"
  shows "(\<exists> p. elder p \<and> overseer p) \<and> \<not> (\<forall> p. elder p \<longrightarrow> \<not> overseer p)"
  using assms by blast

lemma ordination_and_the_assignment_of_a_pastoral_care_can_coincide_without_imposing_a_perpetual_charge:
  fixes ordered commissioned bound :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "ordered minister"
    "commissioned minister"
    "\<not> bound minister"
  shows "\<not> (\<forall> p. ordered p \<longrightarrow> commissioned p \<longrightarrow> bound p)"
  by (rule sacred_order_and_a_revocable_charge_do_not_entail_a_perpetual_office[where sacredOrder=ordered and holdsCharge=commissioned and permanentlyBound=bound and cleric=minister, OF assms])

lemma a_consecrated_minister_can_already_hold_an_order_before_a_particular_pastoral_office_is_committed:
  fixes ordained charge :: "'t \<Rightarrow> bool"
    and first later :: "'t"
  assumes "ordained first \<and> \<not> charge first"
    "ordained later \<and> charge later"
  shows "first \<noteq> later \<and> \<not> (\<forall> t. ordained t \<longrightarrow> charge t)"
  using assms by metis

lemma sharing_a_pastoral_duty_does_not_of_itself_make_two_persons_the_principal_holder_of_the_same_care:
  fixes pastoral principal :: "'p \<Rightarrow> bool"
    and bishop delegate :: "'p"
  assumes "pastoral bishop \<and> principal bishop"
    "pastoral delegate \<and> \<not> principal delegate"
  shows "pastoral bishop \<and> \<not> (\<forall> p. pastoral p \<longrightarrow> principal p)"
  using assms by blast

lemma a_delegated_duty_can_bind_a_pastor_in_the_matters_committed_without_extending_to_every_matter_in_the_diocese:
  fixes committed obliged :: "'a \<Rightarrow> bool"
    and parish beyond :: "'a"
  assumes "committed parish"
    "\<forall> a. committed a \<longleftrightarrow> obliged a"
    "\<not> committed beyond"
  shows "obliged parish \<and> \<not> obliged beyond"
  using assms by blast

lemma the_three_functions_named_in_the_ecclesiastical_hierarchy_can_differ_even_where_each_is_a_sacred_ministry:
  fixes ministry enlightens consummates :: "'p \<Rightarrow> bool"
    and bishop priest :: "'p"
  assumes "ministry bishop \<and> consummates bishop"
    "ministry priest \<and> enlightens priest \<and> \<not> consummates priest"
  shows "(\<exists> p. ministry p \<and> consummates p) \<and> (\<exists> p. ministry p \<and> enlightens p \<and> \<not> consummates p)"
  using assms by blast

lemma the_actual_sale_of_possessions_and_the_readiness_to_part_with_them_are_different_grounds_of_comparison:
  fixes ready hasSold :: "'p \<Rightarrow> bool"
    and bishop monk :: "'p"
  assumes "ready bishop \<and> \<not> hasSold bishop"
    "ready monk \<and> hasSold monk"
  shows "(\<exists> p. ready p \<and> hasSold p) \<and> \<not> (\<forall> p. ready p \<longrightarrow> hasSold p)"
  using assms by blast

lemma equanimity_under_the_loss_of_goods_can_be_required_of_a_bishop_who_currently_retains_them:
  fixes ready hasSold :: "'p \<Rightarrow> bool"
    and bishop monk :: "'p"
  assumes "ready bishop \<and> \<not> hasSold bishop"
    "ready monk \<and> hasSold monk"
  shows "(\<exists> p. ready p \<and> hasSold p) \<and> \<not> (\<forall> p. ready p \<longrightarrow> hasSold p)"
  by (rule the_actual_sale_of_possessions_and_the_readiness_to_part_with_them_are_different_grounds_of_comparison[where ready=ready and hasSold=hasSold and bishop=bishop and monk=monk, OF assms])

lemma identifying_the_immediate_recipient_of_pastoral_work_does_not_settle_why_the_pastor_serves:
  fixes assistsNeighbor forGod :: "'a \<Rightarrow> bool"
    and pastoralAct :: "'a"
  assumes "assistsNeighbor pastoralAct \<and> forGod pastoralAct"
  shows "\<not> (\<forall> a. assistsNeighbor a \<longrightarrow> \<not> forGod a)"
  using assms by blast

lemma the_service_of_another_requested_by_a_friend_can_itself_express_love_for_the_friend:
  fixes asked :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and doesFor :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and expresses :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and christ :: "'p"
    and ministry :: "'a"
  assumes "asked christ ministry"
    "doesFor ministry christ"
    "\<forall> a p. asked p a \<longrightarrow> doesFor a p \<longrightarrow> expresses a p"
  shows "expresses ministry christ"
  using assms by blast

lemma gregorys_images_of_isaiah_and_jeremiah_do_not_assign_the_entire_pastoral_office_exclusively_to_active_life:
  fixes attends :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
    and ruler :: "'p"
    and work contemplation :: "'l"
  assumes "attends ruler work \<and> attends ruler contemplation"
    "work \<noteq> contemplation"
  shows "\<not> (\<forall> l. attends ruler l \<longrightarrow> l = work)"
  by (rule gregorys_requirement_that_a_ruler_contemplate_blocks_the_identification_of_office_with_action_alone[where attends=attends and prelate=ruler and action=work and contemplation=contemplation, OF assms])

lemma the_pastors_consideration_can_be_for_the_instruction_of_a_hearer_as_well_as_for_the_pastor:
  fixes considers learns :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and teaches :: "'p \<Rightarrow> 'p \<Rightarrow> 'a \<Rightarrow> bool"
    and pastor hearer :: "'p"
    and truthSeen :: "'a"
  assumes "considers pastor truthSeen"
    "teaches pastor hearer truthSeen"
    "\<forall> p q a. considers p a \<longrightarrow> teaches p q a \<longrightarrow> learns q a"
  shows "considers pastor truthSeen \<and> learns hearer truthSeen"
  using assms by blast

lemma permission_for_a_monks_episcopal_consecration_excludes_a_lower_rank_given_the_rule_against_a_downward_transfer:
  fixes mayMove lower :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and monk bishop :: "'s"
  assumes "mayMove monk bishop"
    "\<forall> a d. lower d a \<longrightarrow> \<not> mayMove a d"
  shows "\<not> lower bishop monk"
  using assms by blast

lemma chrysostoms_pilot_at_sea_compares_the_evidence_of_excellence_under_distinct_difficulties:
  fixes difficult perseveres tested :: "'p \<Rightarrow> bool"
    and pastor :: "'p"
  assumes "difficult pastor \<and> perseveres pastor"
    "\<forall> p. difficult p \<longrightarrow> perseveres p \<longrightarrow> tested p"
  shows "tested pastor"
  using assms by blast

lemma the_pilots_safe_passage_in_chrysostom_is_evidence_of_skill_in_the_one_who_persevered:
  fixes difficult perseveres tested :: "'p \<Rightarrow> bool"
    and pastor :: "'p"
  assumes "difficult pastor \<and> perseveres pastor"
    "\<forall> p. difficult p \<longrightarrow> perseveres p \<longrightarrow> tested p"
  shows "tested pastor"
  by (rule chrysostoms_pilot_at_sea_compares_the_evidence_of_excellence_under_distinct_difficulties[where difficult=difficult and perseveres=perseveres and tested=tested and pastor=pastor, OF assms])

lemma augustines_praise_of_public_ministry_in_his_letter_to_valerius_depends_on_how_the_office_is_performed:
  fixes inOffice faithful blessed :: "'p \<Rightarrow> bool"
    and good poor :: "'p"
  assumes "inOffice good \<and> faithful good"
    "inOffice poor \<and> \<not> blessed poor"
    "\<forall> p. inOffice p \<longrightarrow> faithful p \<longrightarrow> blessed p"
  shows "blessed good \<and> \<not> (\<forall> p. inOffice p \<longrightarrow> blessed p)"
  using assms by blast

lemma the_blessedness_mentioned_by_augustine_is_qualified_by_faithful_exercise_of_the_office:
  fixes inOffice faithful blessed :: "'p \<Rightarrow> bool"
    and good poor :: "'p"
  assumes "inOffice good \<and> faithful good"
    "inOffice poor \<and> \<not> blessed poor"
    "\<forall> p. inOffice p \<longrightarrow> faithful p \<longrightarrow> blessed p"
  shows "blessed good \<and> \<not> (\<forall> p. inOffice p \<longrightarrow> blessed p)"
  by (rule augustines_praise_of_public_ministry_in_his_letter_to_valerius_depends_on_how_the_office_is_performed[where inOffice=inOffice and faithful=faithful and blessed=blessed and good=good and poor=poor, OF assms])

lemma augustines_warning_to_aurelius_about_ordaining_a_bad_monk_does_not_identify_order_office_and_state:
  fixes orderOf :: "'p \<Rightarrow> 'o"
    and office :: "'p \<Rightarrow> 'j"
    and stateOf :: "'p \<Rightarrow> 's"
    and religious secular :: "'p"
  assumes "orderOf religious = orderOf secular"
    "office religious = office secular"
    "stateOf religious \<noteq> stateOf secular"
  shows "\<not> (\<forall> p q. orderOf p = orderOf q \<longrightarrow> office p = office q \<longrightarrow> stateOf p = stateOf q)"
  by (rule shared_order_and_office_leave_state_as_a_separate_dimension_of_comparison[where orderOf=orderOf and office=office and stateOf=stateOf and religious=religious and secular=secular, OF assms])

lemma being_well_suited_for_a_monastery_does_not_by_itself_establish_fitness_for_sacred_order:
  fixes goodMonk fitCleric :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "goodMonk candidate"
    "\<not> fitCleric candidate"
  shows "\<not> (\<forall> p. goodMonk p \<longrightarrow> fitCleric p)"
  using assms by blast

lemma a_monks_promotion_to_an_office_can_add_a_duty_and_need_not_exchange_one_state_for_another:
  fixes vowed hasCure :: "'t \<Rightarrow> bool"
    and before after :: "'t"
  assumes "vowed before \<and> \<not> hasCure before"
    "vowed after \<and> hasCure after"
  shows "(vowed before \<and> vowed after) \<and> \<not> (\<forall> t. hasCure t \<longrightarrow> \<not> vowed t)"
  using assms by blast

lemma the_direction_of_change_depends_on_whether_a_new_ministry_is_added_or_an_existing_cure_is_relinquished:
  fixes professed holdsCure :: "'p \<Rightarrow> bool"
    and newPastor entrant :: "'p"
  assumes "professed newPastor \<and> holdsCure newPastor"
    "professed entrant \<and> \<not> holdsCure entrant"
  shows "(\<exists> p. professed p \<and> holdsCure p) \<and> (\<exists> p. professed p \<and> \<not> holdsCure p)"
  using assms by blast

lemma the_parish_priest_and_the_religious_resemble_the_bishop_on_different_coordinates:
  "has_particular_care EpiscopalCase = has_particular_care ParochialCase \<and>
    has_enduring_bond EpiscopalCase \<noteq> has_enduring_bond ParochialCase \<and>
    has_particular_care EpiscopalCase \<noteq> has_particular_care ProfessedCase \<and>
    has_enduring_bond EpiscopalCase = has_enduring_bond ProfessedCase" by simp

lemma similarity_in_care_does_not_entail_similarity_in_the_enduring_obligation_required_for_a_state:
  "\<not>(\<forall>p. has_particular_care p = has_particular_care EpiscopalCase \<longrightarrow>
     has_enduring_bond p = has_enduring_bond EpiscopalCase) \<and>
    \<not>(\<forall>p. has_enduring_bond p = has_enduring_bond EpiscopalCase \<longrightarrow>
     has_particular_care p = has_particular_care EpiscopalCase)"
  using the_parish_priest_and_the_religious_resemble_the_bishop_on_different_coordinates by metis

lemma the_claim_that_harder_work_always_implies_greater_virtue_requires_a_single_relevant_kind_of_difficulty:
  fixes difficult greaterVirtue :: "'a \<Rightarrow> bool"
    and heedlessCare :: "'a"
  assumes "difficult heedlessCare"
    "\<not> greaterVirtue heedlessCare"
  shows "\<not> (\<forall> a. difficult a \<longrightarrow> greaterVirtue a)"
  using assms by blast

lemma fidelity_amid_an_unavoidable_obstacle_and_voluntarily_leaving_an_avoidable_hindrance_in_place_have_different_evidential_force:
  fixes burden unavoidable perseveres signOfVirtue :: "'a \<Rightarrow> bool"
    and unforeseen avoidable :: "'a"
  assumes "burden unforeseen \<and> unavoidable unforeseen \<and> perseveres unforeseen"
    "burden avoidable \<and> \<not> signOfVirtue avoidable"
    "\<forall> a. unavoidable a \<longrightarrow> perseveres a \<longrightarrow> signOfVirtue a"
  shows "signOfVirtue unforeseen \<and> \<not> (\<forall> a. burden a \<longrightarrow> signOfVirtue a)"
  using assms by blast

lemma the_spirits_private_law_in_the_cited_canon_ranks_a_particular_move_under_the_interpretation_given_to_its_motive:
  fixes guided preferable :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and present profession :: "'s"
  assumes "guided present profession"
    "\<forall> a d. guided a d \<longrightarrow> preferable d a"
  shows "preferable profession present"
  using assms by blast

end
