theory Instrumental_Operation_And_The_Presence_Of_Grace
  imports The_Need_For_Sacramental_Signs_In_Different_Human_States
begin

lemma the_exclusion_of_causality_from_signs_requires_an_exclusive_division_of_effect_and_cause:
  fixes rite :: "'r"
    and sign dependent causes :: "'r \<Rightarrow> bool"
  assumes "sign rite"
    "\<forall> x. sign x \<longrightarrow> dependent x"
    "\<forall> x. dependent x \<longrightarrow> \<not> causes x"
  shows "\<not> causes rite"
  using assms by blast

lemma a_visible_instrument_moved_by_its_principal_can_be_both_an_effect_and_a_sign_of_the_further_hidden_effect:
  fixes rite :: "'r"
    and moved visible operates dependent signifies :: "'r \<Rightarrow> bool"
  assumes "moved rite"
    "visible rite"
    "\<forall> r. moved r \<longrightarrow> operates r"
    "\<forall> r. moved r \<longrightarrow> dependent r"
    "\<forall> r. visible r \<longrightarrow> dependent r \<longrightarrow> signifies r"
  shows "(operates rite \<and> dependent rite \<and> signifies rite) \<and> \<not> (\<forall> r. signifies r \<longrightarrow> \<not> operates r)"
  using assms by blast

lemma the_objection_excludes_a_bodily_instrument_if_the_rank_of_every_instrument_must_exceed_that_of_the_recipient:
  fixes rite soul :: "'e"
    and ranksAbove operatesOn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> ranksAbove rite soul"
    "\<forall> x y. operatesOn x y \<longrightarrow> ranksAbove x y"
  shows "\<not> operatesOn rite soul"
  using assms by blast

lemma the_proper_operation_of_an_instrument_is_required_for_the_further_operation_under_the_principal:
  fixes sacramental ordinary :: "'u"
    and washesBody underDivineMotion cleansesSoul :: "'u \<Rightarrow> bool"
  assumes "washesBody sacramental \<and> underDivineMotion sacramental"
    "\<forall> u. washesBody u \<longrightarrow> underDivineMotion u \<longrightarrow> cleansesSoul u"
    "washesBody ordinary \<and> \<not> cleansesSoul ordinary"
  shows "cleansesSoul sacramental \<and> \<not> (\<forall> u. washesBody u \<longrightarrow> cleansesSoul u)"
  using assms by blast

lemma the_psalms_reservation_of_grace_to_god_excludes_creatures_as_principal_agents:
  fixes god washing :: "'e"
    and principal :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. principal x \<longrightarrow> x = god"
    "washing \<noteq> god"
  shows "\<not> principal washing"
  using assms by blast

lemma augustines_inward_washing_places_grace_in_the_effect_of_baptism_in_his_reading_of_john:
  fixes recipient :: "'p"
    and washedInBaptism heartCleansed receivesGrace :: "'p \<Rightarrow> bool"
  assumes "washedInBaptism recipient"
    "\<forall> p. washedInBaptism p \<longrightarrow> heartCleansed p"
    "\<forall> p. heartCleansed p \<longrightarrow> receivesGrace p"
  shows "heartCleansed recipient \<and> receivesGrace recipient"
  using assms by blast

lemma perfection_of_every_power_would_exhaust_the_work_of_grace_only_if_every_special_end_were_an_act_of_a_power:
  fixes powerAct sacramentalEnd provided :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. powerAct e \<longrightarrow> provided e"
    "\<forall> e. sacramentalEnd e \<longrightarrow> powerAct e"
  shows "\<forall> e. sacramentalEnd e \<longrightarrow> provided e"
  using assms by blast

lemma incorporation_as_a_member_distinguishes_a_sacramental_end_from_the_general_ordering_of_acts:
  fixes incorporation :: "'e"
    and specialEnd powerAct ordered :: "'e \<Rightarrow> bool"
  assumes "specialEnd incorporation"
    "\<not> powerAct incorporation"
    "\<forall> e. powerAct e \<longrightarrow> ordered e"
  shows "(\<forall> e. powerAct e \<longrightarrow> ordered e) \<and> \<not> (\<forall> e. specialEnd e \<longrightarrow> powerAct e)"
  using assms by blast

lemma opposition_to_every_sin_gives_a_corresponding_preventive_disposition_for_each_present_temptation:
  fixes opposes prevents :: "'v \<Rightarrow> 's \<Rightarrow> bool"
  assumes "\<forall> s. \<exists> v. opposes v s"
    "\<forall> v s. opposes v s \<longrightarrow> prevents v s"
  shows "\<forall> s. \<exists> v. prevents v s"
  using assms by blast

lemma the_cessation_of_an_earlier_act_and_prevention_of_a_new_act_leave_a_distinct_question_of_liability:
  fixes recipient :: "'p"
    and futureSinPrevented pastActContinues pastLiability :: "'p \<Rightarrow> bool"
  assumes "futureSinPrevented recipient"
    "\<not> pastActContinues recipient"
    "pastLiability recipient"
  shows "(\<not> pastActContinues recipient \<and> pastLiability recipient) \<and> \<not> (\<forall> p. futureSinPrevented p \<longrightarrow> \<not> pastLiability p)"
  using assms by blast

lemma an_equivocal_use_of_grace_would_block_an_inference_from_one_meaning_to_the_other:
  fixes exampleGift :: "'e"
    and sacramental commonGrace :: "'e \<Rightarrow> bool"
  assumes "sacramental exampleGift"
    "\<not> commonGrace exampleGift"
  shows "\<not> (\<forall> e. sacramental e \<longrightarrow> commonGrace e)"
  using assms by blast

lemma specification_by_a_sacramental_end_preserves_predication_of_grace_in_the_common_sense:
  fixes other :: "'e"
    and sacramental commonGrace hasEnd :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. sacramental e \<longleftrightarrow> commonGrace e \<and> hasEnd e"
    "commonGrace other \<and> \<not> hasEnd other"
  shows "(\<forall> e. sacramental e \<longrightarrow> commonGrace e) \<and> \<not> (\<forall> e. commonGrace e \<longrightarrow> sacramental e)"
  using assms by blast

lemma the_nonredundancy_of_an_instituted_rite_for_those_already_graced_requires_a_distinct_contribution:
  fixes recipient :: "'p"
    and endowed receivesRite fruitless addsHelp :: "'p \<Rightarrow> bool"
  assumes "endowed recipient \<and> receivesRite recipient"
    "\<forall> p. endowed p \<longrightarrow> receivesRite p \<longrightarrow> \<not> addsHelp p \<longrightarrow> fruitless p"
    "\<not> fruitless recipient"
  shows "addsHelp recipient"
  using assms by blast

lemma the_elimination_of_subject_and_spatial_vessel_excludes_containment_only_under_a_twofold_exhaustive_division:
  fixes rite :: "'r"
    and contains inheres encloses :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. contains r \<longrightarrow> inheres r \<or> encloses r"
    "\<not> inheres rite"
    "\<not> encloses rite"
  shows "\<not> contains rite"
  using assms by blast

lemma the_instrumental_sense_of_vessel_survives_the_exclusion_of_spatial_enclosure:
  fixes rite :: "'r"
    and grace :: "'e"
    and signifies instrumental encloses :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "signifies rite grace"
    "instrumental rite grace"
    "\<not> encloses rite grace"
  shows "(\<exists> x. signifies x grace \<and> instrumental x grace) \<and> \<not> encloses rite grace"
proof -
  have senses: "\<exists> x. signifies x grace \<and> instrumental x grace" by (rule the_same_rite_can_contain_grace_as_sign_and_as_instrument[where rite=rite and grace=grace and signifies=signifies and instrumentallyCauses=instrumental, OF assms(1,2)])
  from senses assms(3) show ?thesis by blast
qed

lemma an_inherent_accident_keeps_its_subject_if_transfer_is_understood_as_the_migration_of_the_same_accident:
  fixes gift :: "'a"
    and element recipient :: "'s"
    and inheres :: "'a \<Rightarrow> 's \<Rightarrow> bool"
  assumes "inheres gift element"
    "element \<noteq> recipient"
    "\<forall> a x y. inheres a x \<longrightarrow> inheres a y \<longrightarrow> x = y"
  shows "\<not> inheres gift recipient"
  using assms by blast

lemma production_of_a_form_in_a_subject_does_not_require_prior_inherence_of_the_numerically_same_form_in_the_instrument:
  fixes grace :: "'a"
    and instrument recipient :: "'s"
    and mediates inheres :: "'a \<Rightarrow> 's \<Rightarrow> bool"
  assumes "mediates grace instrument"
    "inheres grace recipient"
    "instrument \<noteq> recipient"
    "\<forall> a x y. inheres a x \<longrightarrow> inheres a y \<longrightarrow> x = y"
  shows "mediates grace instrument \<and> \<not> inheres grace instrument"
  using assms by blast

lemma the_souls_containment_of_the_body_does_not_at_once_license_the_converse_relation:
  fixes soul body :: "'e"
    and sustains :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sustains soul body"
    "\<forall> x y. sustains x y \<longrightarrow> \<not> sustains y x"
  shows "\<not> sustains body soul"
  using assms by blast

lemma a_complete_spiritual_form_and_a_transient_instrumental_power_do_not_satisfy_the_same_condition_for_containment:
  fixes soul instrument :: "'e"
    and perfectSpirit transientPower :: "'e \<Rightarrow> bool"
  assumes "perfectSpirit soul"
    "transientPower instrument"
    "\<forall> e. transientPower e \<longrightarrow> \<not> perfectSpirit e"
  shows "\<not> perfectSpirit instrument \<and> soul \<noteq> instrument"
  using assms by metis

lemma hughs_definition_distinguishes_signification_by_institution_and_containment_through_sanctification:
  fixes rite conventional :: "'r"
    and instituted sanctified signifies containsGrace :: "'r \<Rightarrow> bool"
  assumes "instituted rite \<and> sanctified rite"
    "\<forall> r. instituted r \<longrightarrow> signifies r"
    "\<forall> r. sanctified r \<longrightarrow> containsGrace r"
    "signifies conventional \<and> \<not> containsGrace conventional"
  shows "(signifies rite \<and> containsGrace rite) \<and> \<not> (\<forall> r. signifies r \<longrightarrow> containsGrace r)"
  using assms by blast

end
