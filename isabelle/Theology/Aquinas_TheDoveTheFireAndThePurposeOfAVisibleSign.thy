theory Aquinas_TheDoveTheFireAndThePurposeOfAVisibleSign
  imports Aquinas_NewActsOfGraceAndTheRecipientOfAMission Witnesses_To_Glory_And_The_Two_Voices The_Real_Dove_And_The_Voice_Of_The_Father
begin

lemma the_sons_inferiority_under_the_servant_form_excludes_a_visible_mission_of_the_spirit_only_if_the_sons_case_is_universal:
  fixes son spirit :: "'person"
    and visiblySent calledLess :: "'person \<Rightarrow> bool"
  assumes "visiblySent son \<and> calledLess son"
    "\<not> calledLess spirit"
    "\<forall> p. visiblySent p \<longrightarrow> calledLess p"
  shows "(visiblySent son \<and> \<not> visiblySent spirit) \<and> son \<noteq> spirit"
  using assms by metis

lemma the_dilemma_about_sacramental_signs_turns_on_whether_signification_alone_suffices:
  fixes dove legalFigure :: "'kind"
    and signifies assumed mission :: "'kind \<Rightarrow> bool"
  assumes "signifies dove \<and> signifies legalFigure"
    "\<not> assumed dove"
  shows "((\<forall> x. signifies x \<longrightarrow> mission x) \<longrightarrow> mission dove \<and> mission legalFigure) \<and> ((\<forall> x. mission x \<longrightarrow> assumed x) \<longrightarrow> \<not> mission dove)"
  using assms by blast

lemma reading_a_common_effect_as_the_complete_measure_of_personal_signification_excludes_a_special_referent:
  fixes father spirit :: "'person"
    and makesSign speciallyIndicated :: "'person \<Rightarrow> bool"
  assumes "makesSign father \<and> makesSign spirit"
    "\<forall> p. speciallyIndicated p \<longleftrightarrow> makesSign p"
  shows "(speciallyIndicated father \<and> speciallyIndicated spirit) \<and> \<not> (speciallyIndicated spirit \<and> \<not> speciallyIndicated father)"
  using assms by blast

lemma requiring_the_dignity_of_the_assumed_human_nature_would_exclude_a_bird_as_sign:
  fixes human dove :: "'kind"
    and rational usedInMission :: "'kind \<Rightarrow> bool"
  assumes "rational human \<and> usedInMission human"
    "\<not> rational dove"
    "\<forall> k. usedInMission k \<longrightarrow> rational k"
  shows "(usedInMission human \<and> \<not> usedInMission dove) \<and> human \<noteq> dove"
  using assms by metis

lemma the_minister_who_forms_an_appearance_is_the_one_sent_only_if_the_sign_always_names_its_maker:
  fixes angel spirit :: "'person"
    and appearance :: "'kind"
    and minister referent :: "'kind \<Rightarrow> 'person"
  assumes "minister appearance = angel"
    "\<forall> s. referent s = minister s"
    "angel \<noteq> spirit"
  shows "referent appearance = angel \<and> referent appearance \<noteq> spirit"
  using assms by metis

lemma a_visible_manifestation_of_an_inward_gift_does_not_by_that_description_manifest_every_inward_gift:
  fixes ancient :: "'person"
    and outward inward :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. outward p \<longrightarrow> inward p"
    "inward ancient \<and> \<not> outward ancient"
  shows "(\<forall> p. \<not> inward p \<longrightarrow> \<not> outward p) \<and> \<not> (\<forall> p. inward p \<longrightarrow> outward p)"
  using assms by blast

lemma the_doves_descent_supplies_a_visible_sign_at_the_recipient_without_requiring_spatial_arrival_of_the_spirit:
  fixes christ :: "'person"
    and dove :: "'kind"
    and movesTo signifiesInwardGift :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and present arrives :: "'person \<Rightarrow> bool"
  assumes "movesTo dove christ"
    "signifiesInwardGift dove christ"
    "\<forall> p. present p"
    "\<forall> p. arrives p \<longrightarrow> \<not> present p"
  shows "(\<exists> s. movesTo s christ \<and> signifiesInwardGift s christ) \<and> \<not> arrives christ"
  using the_doves_or_tongues_temporal_arrival_can_signify_inward_gift_without_spatial_arrival_of_the_spirit[where destination=christ and appearance=dove and movesTo=movesTo and signifiesInwardGift=signifiesInwardGift and present=present and arrives=arrives, OF assms] by blast

lemma a_sensible_sign_can_teach_an_invisible_mission_to_a_learner_who_begins_with_perception:
  fixes learner :: "'person"
    and sign :: "'kind"
    and perceives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and signifiesMission :: "'kind \<Rightarrow> bool"
    and accessible :: "'person \<Rightarrow> bool"
  assumes "perceives learner sign"
    "signifiesMission sign"
    "\<forall> p s. perceives p s \<longrightarrow> signifiesMission s \<longrightarrow> accessible p"
  shows "accessible learner \<and> (\<exists> s. perceives learner s \<and> signifiesMission s)"
  using assms by blast

lemma the_order_of_origin_assigns_distinct_signifying_offices_to_the_son_and_spirit:
  fixes son spirit :: "'person"
    and asLove principleOfLove shownAsGift shownAsAuthor :: "'person \<Rightarrow> bool"
  assumes "principleOfLove son \<and> asLove spirit"
    "\<forall> p. principleOfLove p \<longrightarrow> shownAsAuthor p"
    "\<forall> p. asLove p \<longrightarrow> shownAsGift p"
  shows "shownAsAuthor son \<and> shownAsGift spirit"
  using assms by blast

lemma predication_from_the_assumed_human_nature_and_predication_from_a_bodily_sign_obey_different_rules:
  fixes son spirit :: "'person"
    and human dove :: "'kind"
    and appearsThrough unites :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and createdLower :: "'kind \<Rightarrow> bool"
    and carriesInferiority :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "unites son human \<and> appearsThrough spirit dove \<and> \<not> unites spirit dove"
    "createdLower human \<and> createdLower dove"
    "\<forall> p k. carriesInferiority p k \<longleftrightarrow> unites p k \<and> createdLower k"
  shows "(carriesInferiority son human \<and> \<not> carriesInferiority spirit dove) \<and> \<not> (\<forall> p k. appearsThrough p k \<longrightarrow> createdLower k \<longrightarrow> carriesInferiority p k)"
  using assms by blast

lemma a_publicly_visible_form_made_for_the_occasion_differs_from_a_prophetic_image_and_a_preexisting_sacramental_object:
  fixes lamb rock dove :: "'kind"
    and corporeal madeForOccasion signifies :: "'kind \<Rightarrow> bool"
    and specialSign :: "'kind \<Rightarrow> bool"
  assumes "\<not> corporeal lamb"
    "\<not> madeForOccasion rock"
    "corporeal dove \<and> madeForOccasion dove \<and> signifies dove"
    "\<forall> s. specialSign s \<longleftrightarrow> corporeal s \<and> madeForOccasion s \<and> signifies s"
  shows "specialSign dove \<and> \<not> specialSign lamb \<and> \<not> specialSign rock"
  using assms by blast

lemma augustines_two_possible_readings_of_the_fire_leave_the_bodily_descent_of_the_dove_fixed:
  fixes outwardReading inwardReading :: "'person"
    and dove fire :: "'kind"
    and appeared bodySight :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bodySight outwardReading dove \<and> bodySight inwardReading dove"
    "appeared outwardReading fire \<and> appeared inwardReading fire"
    "bodySight outwardReading fire"
    "\<not> bodySight inwardReading fire"
  shows "(bodySight outwardReading dove \<and> bodySight inwardReading dove \<and> outwardReading \<noteq> inwardReading) \<and> (\<not> (\<forall> r. appeared r fire \<longrightarrow> bodySight r fire) \<and> \<not> (\<forall> r. appeared r fire \<longrightarrow> \<not> bodySight r fire))"
  using the_language_of_appearance_in_acts_leaves_open_a_question_that_lukes_bodily_description_of_the_dove_settles[where outward=outwardReading and inward=inwardReading and dove=dove and fire=fire and seen=appeared and byEyes=bodySight, OF assms] assms by blast

lemma the_same_three_makers_can_assign_different_personal_referents_to_their_signs:
  fixes son spirit :: "'person"
    and first second :: "'kind"
    and makes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and designates :: "'kind \<Rightarrow> 'person"
  assumes "\<forall> p. makes p first \<longleftrightarrow> makes p second"
    "designates first = son \<and> designates second = spirit"
    "son \<noteq> spirit"
  shows "(\<forall> p. makes p first \<longleftrightarrow> makes p second) \<and> designates first \<noteq> designates second"
  using assms by metis

lemma the_duration_and_rational_agency_needed_for_personal_action_need_not_belong_to_a_sign_with_a_finished_office:
  fixes human dove :: "'kind"
    and rational canAct indicates endures personallyAssumed :: "'kind \<Rightarrow> bool"
  assumes "canAct human"
    "\<forall> n. canAct n \<longrightarrow> rational n"
    "indicates dove \<and> \<not> rational dove"
    "\<not> endures dove \<and> \<not> personallyAssumed dove"
  shows "(rational human \<and> indicates dove \<and> \<not> canAct dove) \<and> \<not> (\<forall> n. indicates n \<longrightarrow> endures n \<or> personallyAssumed n)"
  using assms by blast

lemma what_an_angel_makes_as_a_minister_can_signify_the_spirit_as_the_one_sent:
  fixes angel spirit :: "'person"
    and sign :: "'kind"
    and minister referent :: "'kind \<Rightarrow> 'person"
    and isSentIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "minister sign = angel"
    "referent sign = spirit"
    "angel \<noteq> spirit"
    "\<forall> p k. isSentIn p k \<longleftrightarrow> p = referent k"
  shows "(isSentIn spirit sign \<and> \<not> isSentIn angel sign) \<and> minister sign \<noteq> referent sign"
  using assms by metis

lemma the_bodily_reality_of_a_visible_sign_and_the_natural_reality_of_a_bird_separate_two_accounts_of_the_baptism:
  fixes dove likeness :: "'kind"
    and truth :: "'person"
    and intended :: "'person \<Rightarrow> bool"
    and denotes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and bird visible :: "'kind \<Rightarrow> bool"
  assumes "intended truth"
    "bird dove"
    "\<not> bird likeness"
    "\<forall> s. denotes s truth \<longleftrightarrow> bird s"
    "visible dove \<and> visible likeness"
  shows "((visible dove \<and> visible likeness) \<and> (denotes dove truth \<and> \<not> denotes likeness truth)) \<and> \<not> (\<forall> x. intended x \<longrightarrow> denotes likeness x)"
  using a_real_bird_contributes_a_signification_that_a_mere_appearance_would_lack[where dove=dove and phantom=likeness and truth=truth and intended=intended and denotes=denotes and realCreature=bird, OF assms(1,2,3,4)] assms(5) by blast

lemma the_ecclesial_purpose_of_a_visible_manifestation_allows_a_prior_hidden_gift:
  fixes conception baptism :: "'kind"
    and inwardBeginning signForChurch :: "'kind \<Rightarrow> bool"
    and makesKnown :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "inwardBeginning conception \<and> \<not> signForChurch conception"
    "signForChurch baptism \<and> \<not> inwardBeginning baptism"
    "makesKnown baptism conception"
  shows "(conception \<noteq> baptism \<and> makesKnown baptism conception) \<and> (\<not> (\<forall> t. inwardBeginning t \<longrightarrow> signForChurch t) \<and> \<not> (\<forall> t. signForChurch t \<longrightarrow> inwardBeginning t))"
  using assms by metis

lemma the_baptismal_dove_and_the_bright_cloud_point_to_distinct_offices_of_the_same_christ:
  fixes jordan mountain :: "'kind"
    and source form :: "'kind \<Rightarrow> 'person"
    and dove cloud :: "'person"
    and manifestsTrinity regeneration teaching :: "'kind \<Rightarrow> bool"
  assumes "source jordan = source mountain"
    "form jordan = dove \<and> form mountain = cloud"
    "dove \<noteq> cloud"
    "manifestsTrinity jordan \<and> manifestsTrinity mountain"
    "regeneration jordan \<and> teaching mountain"
  shows "(source jordan = source mountain \<and> form jordan \<noteq> form mountain) \<and> (regeneration jordan \<and> teaching mountain)"
  using the_dove_and_the_bright_cloud_can_signify_the_same_spirit_by_forms_suited_to_different_gifts[where jordan=jordan and mountain=mountain and source=source and form=form and dove=dove and cloud=cloud and manifestsTrinity=manifestsTrinity, OF assms(1) _ _ assms(3,4)] assms by blast

lemma the_breath_and_tongues_can_designate_two_apostolic_offices_in_the_bestowal_of_one_spirit:
  fixes easter pentecost :: "'person"
    and spirit breath :: "'kind"
    and givenAt :: "'person \<Rightarrow> 'kind"
    and bodily :: "'kind \<Rightarrow> bool"
    and sacramental teaching :: "'person \<Rightarrow> bool"
  assumes "easter \<noteq> pentecost"
    "givenAt easter = spirit"
    "givenAt pentecost = spirit"
    "bodily breath"
    "\<not> bodily spirit"
    "sacramental easter \<and> teaching pentecost"
  shows "(sacramental easter \<and> teaching pentecost) \<and> (breath \<noteq> givenAt easter \<and> (\<exists> a b. a \<noteq> b \<and> givenAt a = givenAt b))"
  using two_occasions_of_giving_the_same_spirit_do_not_make_the_physical_breath_the_personal_gift[where easter=easter and pentecost=pentecost and spirit=spirit and bodilyBreath=breath and givenAt=givenAt and bodily=bodily, OF assms(1,2,3,4,5)] assms(6) by blast

lemma earlier_theophanies_can_disclose_something_divine_without_signifying_a_present_personal_indwelling:
  fixes ancient later :: "'kind"
    and appeared marksIndwelling mission :: "'kind \<Rightarrow> bool"
  assumes "appeared ancient \<and> \<not> marksIndwelling ancient"
    "appeared later \<and> marksIndwelling later"
    "\<forall> s. mission s \<longleftrightarrow> appeared s \<and> marksIndwelling s"
  shows "(\<not> mission ancient \<and> mission later) \<and> \<not> (\<forall> s. appeared s \<longrightarrow> mission s)"
  using assms by blast

end
