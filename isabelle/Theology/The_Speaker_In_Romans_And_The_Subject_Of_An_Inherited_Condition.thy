theory The_Speaker_In_Romans_And_The_Subject_Of_An_Inherited_Condition
  imports Aquinas_AdamsSoulTheSixDaysAndAugustinesConditionalProposal The_Stain_Of_An_Act_And_The_Object_Of_Love The_Powers_Of_Transmission_And_The_Sense_Of_Touch
begin

lemma the_good_absent_from_the_flesh_under_pauls_qualification_need_not_be_the_good_of_its_created_nature:
  fixes flesh mind :: "'b"
    and created naturallyGood graceInThisRespect :: "'b \<Rightarrow> bool"
  assumes "created flesh"
    "\<forall> b. created b \<longrightarrow> naturallyGood b"
    "\<not> graceInThisRespect flesh"
    "graceInThisRespect mind"
  shows "(naturallyGood flesh \<and> \<not> graceInThisRespect flesh) \<and> flesh \<noteq> mind \<and> \<not> (\<forall> b. \<not> graceInThisRespect b \<longrightarrow> \<not> naturallyGood b)"
  using assms by metis

lemma captivity_through_consent_and_captivity_as_an_unbidden_movement_can_be_attributed_to_two_speakers_without_the_same_personal_liability:
  fixes underSin underGrace :: "'p"
    and experiences consents carriesOut captiveWithConsent captiveThroughMovement :: "'p \<Rightarrow> bool"
  assumes "experiences underSin \<and> consents underSin \<and> carriesOut underSin"
    "experiences underGrace \<and> \<not> consents underGrace"
    "\<forall> p. consents p \<longrightarrow> carriesOut p \<longrightarrow> captiveWithConsent p"
    "\<forall> p. experiences p \<longrightarrow> captiveThroughMovement p"
    "\<forall> p. captiveWithConsent p \<longrightarrow> consents p"
  shows "(captiveWithConsent underSin \<and> captiveThroughMovement underSin) \<and> (captiveThroughMovement underGrace \<and> \<not> captiveWithConsent underGrace) \<and> \<not> (\<forall> p. captiveThroughMovement p \<longrightarrow> captiveWithConsent p)"
  using assms by blast

lemma two_antecedents_for_the_latin_in_quo_connect_the_descendant_to_an_origin_without_making_the_descendant_the_author_of_adams_act:
  fixes child :: "'p"
    and personReading sinReading :: "'r"
    and bornWith personallyWilled personallyBlamed :: "'p \<Rightarrow> bool"
    and refersToPerson refersToOffense explainsByOrigin :: "'r \<Rightarrow> bool"
  assumes "bornWith child"
    "\<not> personallyWilled child"
    "\<forall> p. personallyBlamed p \<longrightarrow> personallyWilled p"
    "refersToPerson personReading \<and> refersToOffense sinReading"
    "\<forall> r. refersToPerson r \<longrightarrow> explainsByOrigin r"
    "\<forall> r. refersToOffense r \<longrightarrow> explainsByOrigin r"
  shows "(explainsByOrigin personReading \<and> explainsByOrigin sinReading) \<and> (bornWith child \<and> \<not> personallyBlamed child) \<and> \<not> (\<forall> p. bornWith p \<longrightarrow> personallyBlamed p)"
proof -
  note h = being_born_with_a_condition_supplies_no_personal_volition_of_that_condition[where child=child and bornWith=bornWith and personallyWilled=personallyWilled and personallyBlamed=personallyBlamed, OF assms(1-3)]
  from h assms(4-6) show ?thesis by blast
qed

lemma the_untarnished_ray_of_the_incarnation_argument_and_the_clouded_light_of_the_embodied_soul_use_different_relations_to_matter:
  fixes ray word soul :: "'n"
    and reaches cleans affected informs :: "'n \<Rightarrow> bool"
  assumes "reaches ray \<and> cleans ray \<and> \<not> affected ray"
    "\<not> affected ray \<longrightarrow> \<not> affected word"
    "\<not> informs word \<and> informs soul"
    "informs soul \<longrightarrow> affected soul"
  shows "(cleans ray \<and> \<not> affected word \<and> \<not> informs word) \<and> (informs soul \<and> affected soul) \<and> \<not> (\<forall> x. reaches x \<longrightarrow> affected x)"
proof -
  note h = the_sunbeam_that_dries_the_filth_without_contracting_it_is_a_counterexample_to_defilement_by_contact_alone[where ray=ray and radiance=word and reaches=reaches and cleans=cleans and affected=affected, OF assms(1,2)]
  from h assms(3,4) show ?thesis by blast
qed

lemma giving_the_soul_its_natural_embodied_beginning_and_allowing_a_gracious_rescue_do_not_require_a_preexistent_soul_facing_an_inevitable_loss:
  fixes beginning :: "'t"
    and body :: "'b"
    and introduced present :: "'t \<Rightarrow> 'b \<Rightarrow> bool"
    and recovered condemned :: "'t \<Rightarrow> bool"
    and possibleAfter :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "introduced beginning body"
    "\<forall> t x. introduced t x \<longrightarrow> present t x"
    "\<exists> t. possibleAfter beginning t \<and> recovered t"
    "\<forall> t. recovered t \<longrightarrow> \<not> condemned t"
  shows "(present beginning body \<and> \<not> (\<forall> x. \<not> present beginning x)) \<and> \<not> (\<forall> t. possibleAfter beginning t \<longrightarrow> condemned t)"
proof -
  note embodied = the_first_actuality_of_this_organic_body_requires_an_appropriate_subject_if_the_soul_is_introduced_as_its_form[where beginning=beginning and living=body and introducedAsForm=introduced and present=present, OF assms(1,2)]
  from embodied assms(3,4) show ?thesis by blast
qed

lemma the_materials_the_design_in_the_builders_mind_and_the_tools_define_three_distinct_senses_in_which_the_form_of_a_house_is_present:
  fixes materials builder tool :: "'e"
    and bearsForm plansForm movedByPlanner confersShape conduces :: "'e \<Rightarrow> bool"
  assumes "bearsForm materials"
    "plansForm builder"
    "movedByPlanner tool \<and> \<not> bearsForm tool"
    "\<forall> x. plansForm x \<longrightarrow> confersShape x"
    "\<forall> x. movedByPlanner x \<longrightarrow> conduces x"
  shows "(bearsForm materials \<and> confersShape builder \<and> conduces tool) \<and> \<not> (\<forall> x. conduces x \<longrightarrow> bearsForm x)"
  using assms by blast

lemma anselms_baptized_infant_can_remain_unable_to_perform_the_deliberate_act_of_justice_after_the_original_liability_has_been_remitted:
  fixes prior baptized :: "'s"
    and canUnderstand personallyKeeps charged forgiven lacksDue :: "'s \<Rightarrow> bool"
  assumes "\<not> canUnderstand prior \<and> \<not> canUnderstand baptized"
    "\<forall> s. personallyKeeps s \<longrightarrow> canUnderstand s"
    "lacksDue prior"
    "\<forall> s. lacksDue s \<longrightarrow> charged s"
    "forgiven baptized"
    "\<forall> s. forgiven s \<longrightarrow> \<not> charged s"
  shows "(\<not> personallyKeeps prior \<and> charged prior) \<and> (\<not> personallyKeeps baptized \<and> \<not> charged baptized) \<and> \<not> (\<forall> s. \<not> personallyKeeps s \<longrightarrow> charged s)"
  using assms by blast

lemma unusual_voluntary_control_of_the_ears_excludes_inferring_a_fixed_limit_of_human_possibility_from_what_is_usual_in_present_experience:
  fixes usual exceptional :: "'p"
    and movesEars movesHands human :: "'p \<Rightarrow> bool"
  assumes "human usual \<and> movesHands usual \<and> \<not> movesEars usual"
    "human exceptional \<and> movesEars exceptional"
  shows "(movesHands usual \<and> \<not> movesEars usual) \<and> (\<exists> p. human p \<and> movesEars p) \<and> \<not> (\<forall> p. human p \<longrightarrow> \<not> movesEars p)"
  using assms by blast

lemma christs_descent_from_adam_tests_the_scope_of_the_participation_asserted_in_the_lecture_on_romans_five:
  fixes ordinary christ :: "'p"
    and material seminal bearsOriginal :: "'p \<Rightarrow> bool"
  assumes "material ordinary \<and> material christ"
    "seminal ordinary \<and> \<not> seminal christ"
    "\<forall> p. bearsOriginal p \<longrightarrow> seminal p"
    "\<forall> p. material p \<longrightarrow> seminal p \<longrightarrow> bearsOriginal p"
  shows "(bearsOriginal ordinary \<and> material christ \<and> \<not> bearsOriginal christ) \<and> ordinary \<noteq> christ \<and> \<not> (\<forall> p. material p \<longrightarrow> seminal p)"
proof -
  note h = sharing_corporeal_substance_and_sharing_a_seminal_principle_are_two_distinguishable_senses_of_presence_in_an_ancestor[where ordinary=ordinary and formed=christ and material=material and seminal=seminal, OF assms(1,2)]
  from h assms(2-4) show ?thesis by blast
qed

end
