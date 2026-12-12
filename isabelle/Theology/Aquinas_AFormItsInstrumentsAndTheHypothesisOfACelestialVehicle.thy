theory Aquinas_AFormItsInstrumentsAndTheHypothesisOfACelestialVehicle
  imports Aquinas_TheFirstActualityAndTheConditionsOfALivingOperation
begin

lemma augustines_light_and_air_as_instruments_would_be_intervening_bodies_in_substantial_union_only_if_government_and_union_were_identified:
  fixes light air :: "'kind"
    and servesMotion body mediatesUnion :: "'kind \<Rightarrow> bool"
  assumes "servesMotion light \<and> servesMotion air"
    "body light \<and> body air"
    "\<forall> x. servesMotion x \<longrightarrow> body x \<longrightarrow> mediatesUnion x"
  shows "(mediatesUnion light \<and> mediatesUnion air) \<and> (\<exists> x. body x \<and> mediatesUnion x)"
  using assms by blast

lemma the_failure_of_union_after_loss_of_bodily_spirit_identifies_an_intermediary_only_if_every_necessary_condition_is_such_an_intermediary:
  fixes spirit :: "'kind"
    and necessary material link :: "'kind \<Rightarrow> bool"
  assumes "necessary spirit"
    "material spirit"
    "\<forall> x. necessary x \<longrightarrow> link x"
  shows "link spirit \<and> (\<exists> x. material x \<and> link x)"
  using assms by blast

lemma a_celestial_light_follows_as_intermediary_only_if_difference_of_natures_demands_a_body_and_only_that_light_qualifies:
  fixes light :: "'kind"
    and unlike :: "bool"
    and bridge incorruptibleBody :: "'kind \<Rightarrow> bool"
  assumes "unlike"
    "unlike \<longrightarrow> (\<exists> x. bridge x \<and> incorruptibleBody x)"
    "\<forall> x. bridge x \<longrightarrow> incorruptibleBody x \<longrightarrow> x = light"
  shows "bridge light \<and> incorruptibleBody light"
  using assms by metis

lemma the_wax_and_its_shape_give_an_example_of_unity_without_a_third_body_in_between:
  fixes wax shape :: "'kind"
    and united :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and thirdBody :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "united wax shape"
    "\<not> (\<exists> z. thirdBody z wax shape)"
  shows "(united wax shape \<and> \<not> (\<exists> z. thirdBody z wax shape)) \<and> \<not> (\<forall> x y. united x y \<longrightarrow> (\<exists> z. thirdBody z x y))"
  using assms by blast

lemma the_agent_which_actualizes_matter_need_not_itself_be_a_third_constituent_between_that_matter_and_its_form:
  fixes soul body agent :: "'kind"
    and informs mediated :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and intermediate :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "informs soul body"
    "\<forall> x y. mediated x y \<longrightarrow> (\<exists> z. intermediate z x y)"
    "\<forall> x y z. informs x y \<longrightarrow> \<not> intermediate z x y"
    "produces agent body"
  shows "(produces agent body \<and> \<not> intermediate agent soul body) \<and> \<not> mediated soul body"
  proof -
  note h = formal_union_requires_no_intermediate_body[where soul=soul and body=body and informs=informs and mediated=mediated and intermediate=intermediate, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

lemma a_perpetual_first_vehicle_could_survive_the_death_of_an_earthly_body_and_would_therefore_be_an_additional_body:
  fixes vehicle earthly :: "'kind"
    and remains firstUsed :: "'kind \<Rightarrow> bool"
  assumes "firstUsed vehicle \<and> remains vehicle"
    "\<not> remains earthly"
  shows "(vehicle \<noteq> earthly \<and> firstUsed vehicle) \<and> (\<exists> x. firstUsed x \<and> x \<noteq> earthly)"
  using assms by metis

lemma the_proposed_starry_crystalline_and_empyrean_lights_cannot_be_bodily_connectors_if_illumination_is_no_body:
  fixes air light :: "'person"
    and region :: "'kind"
    and occupies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and body connector :: "'person \<Rightarrow> bool"
  assumes "body air"
    "light \<noteq> air"
    "occupies light region \<and> occupies air region"
    "\<forall> a b r. body a \<longrightarrow> body b \<longrightarrow> occupies a r \<longrightarrow> occupies b r \<longrightarrow> a = b"
    "\<forall> x. connector x \<longrightarrow> body x"
  shows "(\<not> body light \<and> \<not> connector light) \<and> \<not> (\<forall> x. occupies x region \<longrightarrow> connector x)"
  proof -
  note h = illuminated_air_and_its_light_cannot_both_be_distinct_bodies_if_each_place_admits_only_one_natural_body[where air=air and light=light and region=region and occupies=occupies and body=body, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

lemma augustines_account_of_the_government_of_flesh_and_aristotles_breath_can_support_instrumental_motion_without_a_bodily_origin_of_the_soul:
  fixes air light :: "'kind"
    and usedInMotion sourceOfSoul :: "'kind \<Rightarrow> bool"
  assumes "usedInMotion air \<and> usedInMotion light"
    "\<not> sourceOfSoul air \<and> \<not> sourceOfSoul light"
  shows "(usedInMotion air \<and> \<not> sourceOfSoul air) \<and> (usedInMotion light \<and> \<not> sourceOfSoul light) \<and> \<not> (\<forall> x. usedInMotion x \<longrightarrow> sourceOfSoul x)"
  using assms by blast

lemma the_loss_of_a_required_disposition_can_end_a_union_which_it_does_not_constitute:
  fixes failure :: "'kind"
    and spiritPresent disposed united :: "'kind \<Rightarrow> bool"
    and bodilyLink :: "bool"
  assumes "\<not> spiritPresent failure"
    "\<forall> t. disposed t \<longrightarrow> spiritPresent t"
    "\<forall> t. united t \<longrightarrow> disposed t"
    "\<not> bodilyLink"
  shows "(\<not> disposed failure \<and> \<not> united failure) \<and> \<not> bodilyLink"
  using assms by blast

lemma the_contrast_of_actuality_and_potency_does_not_make_them_two_separately_existing_things_with_an_intermediate_body:
  fixes soul body :: "'person"
    and actOfBeing :: "'person \<Rightarrow> 'kind"
    and actsAsForm :: "'person \<Rightarrow> bool"
  assumes "actOfBeing soul = actOfBeing body"
    "actsAsForm soul \<and> \<not> actsAsForm body"
  shows "(soul \<noteq> body \<and> actOfBeing soul = actOfBeing body) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> actOfBeing x \<noteq> actOfBeing y)"
  using assms by metis

end
