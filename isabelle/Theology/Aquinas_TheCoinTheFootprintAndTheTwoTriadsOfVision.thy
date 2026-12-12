theory Aquinas_TheCoinTheFootprintAndTheTwoTriadsOfVision
  imports Aquinas_TheCommonExemplarAndTheRevealedProcessions
begin

lemma predicating_the_image_of_the_whole_man_does_not_imply_that_every_part_of_him_exhibits_the_relevant_likeness:
  fixes human mind limb :: "'thing"
    and partOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and named represents :: "'thing \<Rightarrow> bool"
  assumes "named human"
    "partOf mind human \<and> represents mind"
    "partOf limb human \<and> \<not> represents limb"
  shows "(\<exists> p. partOf p human \<and> represents p) \<and> \<not> (\<forall> w p. named w \<longrightarrow> partOf p w \<longrightarrow> represents p)"
  using assms by blast

lemma a_distinction_in_body_can_be_present_in_two_persons_who_share_the_same_ground_for_bearing_the_image:
  fixes first second :: "'person"
    and sex :: "'person \<Rightarrow> 'sex"
    and mind image :: "'person \<Rightarrow> bool"
  assumes "sex first \<noteq> sex second"
    "mind first \<and> mind second"
    "\<forall> x. mind x \<longrightarrow> image x"
  shows "(image first \<and> image second) \<and> \<not> (\<forall> x y. image x \<longrightarrow> image y \<longrightarrow> sex x = sex y)"
  using assms by blast

lemma the_need_for_a_figure_in_a_bodily_portrait_cannot_be_extended_to_every_likeness_of_intellectual_operation:
  fixes portrait mind :: "'thing"
    and image bodilyShape intellectualAct :: "'thing \<Rightarrow> bool"
  assumes "image portrait \<and> bodilyShape portrait"
    "intellectualAct mind \<and> \<not> bodilyShape mind"
    "\<forall> x. intellectualAct x \<longrightarrow> image x"
  shows "(image portrait \<and> image mind) \<and> \<not> (\<forall> x. image x \<longrightarrow> bodilyShape x)"
  using assms by blast

lemma a_threefold_structure_in_each_mode_of_vision_leaves_open_which_of_the_three_has_the_origin_needed_for_the_image:
  fixes sensible intellectual :: "'mode"
    and count :: "'mode \<Rightarrow> nat"
    and rightOrigin :: "'mode \<Rightarrow> bool"
  assumes "count sensible = 3 \<and> count intellectual = 3"
    "\<not> rightOrigin sensible \<and> rightOrigin intellectual"
  shows "count sensible = count intellectual \<and> \<not> (\<forall> x y. count x = count y \<longrightarrow> (rightOrigin x \<longleftrightarrow> rightOrigin y))"
  using assms by metis

lemma the_two_pauline_descriptions_of_renewal_connect_knowledge_after_the_creators_image_to_the_spirit_of_the_mind:
  fixes mental :: "'part"
    and renewed renewedInKnowledge bearsRenewedImage :: "'part \<Rightarrow> bool"
  assumes "\<forall> p. renewed p \<longrightarrow> p = mental"
    "\<forall> p. bearsRenewedImage p \<longrightarrow> renewedInKnowledge p"
    "\<forall> p. renewedInKnowledge p \<longrightarrow> renewed p"
    "bearsRenewedImage mental"
  shows "(\<forall> p. bearsRenewedImage p \<longrightarrow> p = mental) \<and> (renewedInKnowledge mental \<and> renewed mental)"
  using assms by blast

lemma ashes_can_indicate_the_fire_that_produced_them_without_having_the_fire_elements_own_form:
  fixes ashes mind :: "'thing"
    and ordered trace image intellectual :: "'thing \<Rightarrow> bool"
  assumes "ordered ashes"
    "\<forall> x. ordered x \<longrightarrow> trace x"
    "\<not> intellectual ashes"
    "\<forall> x. image x \<longrightarrow> intellectual x"
    "image mind"
  shows "(trace ashes \<and> \<not> image ashes) \<and> image mind \<and> \<not> (\<forall> x. trace x \<longrightarrow> image x)"
  using a_trace_of_divine_art_can_fall_short_of_the_image[where body=ashes and mind=mind and ordered=ordered and signOfArt=trace and image=image and intellectual=intellectual, OF assms] by blast

lemma the_plan_and_use_of_a_house_can_show_intelligence_and_intention_in_its_maker_without_endowing_the_house_with_either:
  fixes house maker :: "'being"
    and followsPlan servesEnd :: "'being \<Rightarrow> bool"
    and conceives intends :: "'being \<Rightarrow> bool"
    and formedBy :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "formedBy house maker \<and> followsPlan house \<and> servesEnd house"
    "\<forall> x a. formedBy x a \<longrightarrow> followsPlan x \<longrightarrow> conceives a"
    "\<forall> x a. formedBy x a \<longrightarrow> servesEnd x \<longrightarrow> intends a"
    "\<not> conceives house \<and> \<not> intends house"
  shows "(conceives maker \<and> intends maker) \<and> maker \<noteq> house \<and> \<not> (\<forall> x. followsPlan x \<longrightarrow> conceives x)"
  using assms by blast

lemma naming_a_coin_caesars_image_depends_on_the_mark_it_bears_just_as_naming_a_person_an_image_depends_on_the_mind:
  fixes coin mark caesar blank :: "'thing"
    and contains depicts called :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and grounds :: "'thing \<Rightarrow> 'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "contains coin mark"
    "depicts mark caesar"
    "coin \<noteq> mark"
    "\<forall> x y z. contains x y \<longrightarrow> depicts y z \<longrightarrow> called x z"
    "\<forall> x y z. contains x y \<longrightarrow> depicts y z \<longrightarrow> grounds y x z"
    "\<forall> x z. called x z \<longrightarrow> (\<exists> y. contains x y \<and> depicts y z)"
    "\<not> (\<exists> y. contains blank y \<and> depicts y caesar)"
  shows "(called coin caesar \<and> grounds mark coin caesar) \<and> \<not> called blank caesar \<and> coin \<noteq> blank"
  using the_image_name_can_reach_a_panel_or_a_coin_while_its_representation_of_the_original_still_depends_on_what_it_bears[where support=coin and mark=mark and original=caesar and contains=contains and represents=depicts and namedImage=called and grounds=grounds, OF assms(1,2,3,4,5,6)] assms(7) by blast

lemma the_mothers_role_in_generation_prevents_a_family_of_three_from_reproducing_the_personal_origins_as_proposed:
  fixes mother child :: "'family"
    and spirit son :: "'divine"
    and role :: "'family \<Rightarrow> 'divine"
    and familyOrigin :: "'family \<Rightarrow> 'family \<Rightarrow> bool"
    and divineOrigin :: "'divine \<Rightarrow> 'divine \<Rightarrow> bool"
  assumes "role mother = spirit \<and> role child = son"
    "familyOrigin mother child"
    "\<not> divineOrigin spirit son"
  shows "\<not> (\<forall> a b. familyOrigin a b \<longrightarrow> divineOrigin (role a) (role b))"
  using assms by metis

lemma the_prior_image_in_one_human_and_the_absence_of_a_child_exclude_an_image_that_needs_three_family_members:
  fixes adam child :: "'person"
    and earlier :: "'time"
    and completeImage present :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes "completeImage adam earlier"
    "\<not> present child earlier"
  shows "(\<exists> t. completeImage adam t \<and> \<not> present child t) \<and> \<not> (\<forall> p t. completeImage p t \<longrightarrow> present child t)"
  using assms by blast

lemma renewal_of_women_under_the_same_image_is_compatible_with_the_persistence_of_bodily_difference_after_baptism:
  fixes man woman :: "'person"
    and sex :: "'person \<Rightarrow> 'sex"
    and baptized renewed image :: "'person \<Rightarrow> bool"
  assumes "baptized man \<and> baptized woman"
    "\<forall> x. baptized x \<longrightarrow> renewed x"
    "\<forall> x. renewed x \<longrightarrow> image x"
    "sex man \<noteq> sex woman"
  shows "(image man \<and> image woman) \<and> \<not> (\<forall> x y. renewed x \<longrightarrow> renewed y \<longrightarrow> sex x = sex y)"
  using assms by blast

lemma the_upright_stance_can_point_to_the_minds_contemplation_of_higher_things_without_taking_its_place_as_the_image:
  fixes person mind posture original :: "'subject"
    and contains represents namedImage indicates :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "contains person mind"
    "represents mind original"
    "person \<noteq> mind"
    "\<forall> x y z. contains x y \<longrightarrow> represents y z \<longrightarrow> namedImage x z"
    "indicates posture mind"
    "\<not> represents posture original"
  shows "(indicates posture mind \<and> posture \<noteq> mind) \<and> namedImage person original \<and> \<not> represents posture original"
  using the_upright_body_can_indicate_the_rational_images_orientation_without_being_the_ground_of_the_divine_image[where human=person and mind=mind and posture=posture and exemplar=original and contains=contains and represents=represents and namedImage=namedImage and indicates=indicates, OF assms] assms(6) by blast

lemma three_differences_of_origin_separate_sensible_and_imaginative_vision_from_the_trinitarian_image:
  fixes bodily imaginary :: "'mode"
    and sharesNature soleSource jointOrigin image :: "'mode \<Rightarrow> bool"
  assumes "\<not> sharesNature bodily \<and> \<not> sharesNature imaginary"
    "\<not> soleSource bodily \<and> \<not> soleSource imaginary"
    "\<not> jointOrigin bodily \<and> \<not> jointOrigin imaginary"
    "\<forall> x. image x \<longrightarrow> sharesNature x \<and> soleSource x \<and> jointOrigin x"
  shows "(\<not> image bodily \<and> \<not> image imaginary) \<and> (\<forall> x. image x \<longrightarrow> soleSource x) \<and> (\<forall> x. image x \<longrightarrow> jointOrigin x) \<and> (\<not> soleSource bodily \<and> \<not> jointOrigin imaginary)"
  using assms by blast

end
