theory A_Visible_End_And_The_Mode_Of_Glorious_Brightness
  imports The_Ends_Of_Healing_And_Transformation_Of_Matter
begin

lemma an_apparent_change_of_shape_would_exclude_a_real_body_if_it_required_an_exchange_of_bodily_substance:
  fixes body :: "'b"
    and trueBody transfigured :: "'b \<Rightarrow> bool"
  assumes "trueBody body"
    "\<forall> b. transfigured b \<longrightarrow> \<not> trueBody b"
  shows "\<not> transfigured body"
  using assms by blast

lemma increased_brightness_of_one_and_the_same_face_does_not_require_a_replacement_of_the_body:
  fixes before during :: "'t"
    and body :: "'t \<Rightarrow> 'b"
    and brightness :: "'t \<Rightarrow> 'l"
  assumes "body before = body during"
    "brightness before \<noteq> brightness during"
  shows "(body before = body during \<and> brightness before \<noteq> brightness during) \<and> \<not> (\<forall> s t. body s = body t \<longrightarrow> brightness s = brightness t)"
  using assms by blast

lemma distinct_categories_of_figure_and_brightness_rule_out_the_title_only_if_the_word_figure_is_used_in_one_strict_sense:
  fixes light :: "'q"
    and strictFigure mayDescribeAsTransfiguration :: "'q \<Rightarrow> bool"
  assumes "\<not> strictFigure light"
    "\<forall> q. mayDescribeAsTransfiguration q \<longrightarrow> strictFigure q"
  shows "\<not> mayDescribeAsTransfiguration light"
  using assms by blast

lemma brightness_at_the_surface_can_change_visible_appearance_while_the_strict_geometrical_figure_remains:
  fixes light :: "'q"
    and onSurface affectsAppearance geometricalFigure :: "'q \<Rightarrow> bool"
  assumes "onSurface light"
    "\<forall> q. onSurface q \<longrightarrow> affectsAppearance q"
    "\<not> geometricalFigure light"
  shows "(affectsAppearance light \<and> \<not> geometricalFigure light) \<and> \<not> (\<forall> q. affectsAppearance q \<longrightarrow> geometricalFigure q)"
  using assms by blast

lemma the_presence_of_four_endowments_in_glory_requires_their_joint_display_only_if_manifesting_one_requires_manifesting_them_all:
  fixes brightness agility :: "'g"
    and gift visible :: "'g \<Rightarrow> bool"
  assumes "gift brightness \<and> gift agility"
    "visible brightness"
    "\<forall> x y. gift x \<longrightarrow> gift y \<longrightarrow> visible x \<longrightarrow> visible y"
  shows "visible agility"
  using assms by blast

lemma brightness_can_be_seen_of_a_person_at_rest_whereas_agility_requires_an_act_indicating_it:
  fixes brightness agility :: "'g"
    and immediate needsMotion :: "'g \<Rightarrow> bool"
  assumes "immediate brightness"
    "needsMotion agility"
    "\<forall> g. needsMotion g \<longrightarrow> \<not> immediate g"
  shows "(immediate brightness \<and> \<not> immediate agility) \<and> brightness \<noteq> agility"
  using assms by auto

lemma matthews_identification_of_three_disciples_supplies_witnesses_for_the_event_on_the_mountain:
  fixes peter james john :: "'p"
    and present :: "'p \<Rightarrow> bool"
  assumes "present peter \<and> present james \<and> present john"
    "peter \<noteq> james"
  shows "(present peter \<and> present james \<and> present john) \<and> (\<exists> p q. present p \<and> present q \<and> p \<noteq> q)"
  using assms by blast

lemma similitude_to_future_immortality_excludes_real_glorious_brightness_only_if_the_light_already_entails_an_immortal_body:
  fixes mountain :: "'e"
    and immortal gloriousLight :: "'e \<Rightarrow> bool"
  assumes "\<not> immortal mountain"
    "\<forall> e. gloriousLight e \<longrightarrow> immortal e"
  shows "\<not> gloriousLight mountain"
  using assms by blast

lemma a_genuine_brightness_of_glory_can_be_shown_before_the_body_has_the_permanent_mode_of_immortality:
  fixes mountain :: "'e"
    and glorious permanent passible :: "'e \<Rightarrow> bool"
  assumes "glorious mountain"
    "\<not> permanent mountain"
    "passible mountain"
  shows "\<not> (\<forall> e. glorious e \<longrightarrow> permanent e) \<and> (glorious mountain \<and> passible mountain)"
proof -
  have limit: "\<not> (\<forall> e. glorious e \<longrightarrow> permanent e)" by (rule a_temporary_manifestation_of_brightness_need_not_be_a_permanent_bodily_gift[where appearance=mountain and genuineGloriousLight=glorious and permanentlyInheres=permanent, OF assms(1,2)])
  with assms(1,3) show ?thesis by blast
qed

lemma an_image_of_the_future_state_is_not_the_complete_future_state_it_images:
  fixes present future :: "'s"
    and imageOf :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "imageOf present future"
    "\<forall> s. \<not> imageOf s s"
  shows "present \<noteq> future"
  using assms by auto

lemma real_present_light_can_image_the_future_perfection_without_exhausting_it:
  fixes mountain :: "'e"
    and realLight imagesGlory fullState :: "'e \<Rightarrow> bool"
  assumes "realLight mountain"
    "imagesGlory mountain \<and> \<not> fullState mountain"
  shows "(realLight mountain \<and> imagesGlory mountain) \<and> \<not> (\<forall> e. realLight e \<longrightarrow> fullState e)"
  using assms by blast

lemma brightness_in_a_garment_would_exclude_the_glory_of_the_body_only_if_every_visible_brightness_were_glory_in_the_same_sense:
  fixes garment :: "'s"
    and shines humanBody gloriousBody :: "'s \<Rightarrow> bool"
  assumes "shines garment \<and> \<not> humanBody garment"
    "\<forall> s. gloriousBody s \<longrightarrow> humanBody s"
  shows "\<not> (\<forall> s. shines s \<longrightarrow> gloriousBody s)"
  using assms by blast

lemma garments_can_signify_the_future_glory_of_persons_whose_bodies_are_the_bearers_of_the_glory:
  fixes garment :: "'s"
    and saint :: "'p"
    and shines :: "'s \<Rightarrow> bool"
    and signifies :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and glorified :: "'p \<Rightarrow> bool"
  assumes "shines garment \<and> signifies garment saint"
    "glorified saint"
  shows "\<exists> s p. shines s \<and> signifies s p \<and> glorified p"
  using assms by blast

lemma the_fathers_testimony_treats_the_light_as_a_present_preview_of_the_same_future_glory:
  fixes mountain future :: "'e"
    and appears :: "'e \<Rightarrow> bool"
    and previews :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "appears mountain"
    "previews mountain future"
  shows "\<exists> e. appears e \<and> previews e future"
  using assms by blast

lemma the_sight_of_the_bodys_future_glory_can_encourage_followers_even_when_the_glory_of_christs_soul_is_already_possessed:
  fixes soul body :: "'g"
    and possessed throughPassion shown encourage :: "'g \<Rightarrow> bool"
  assumes "possessed soul"
    "\<not> throughPassion soul"
    "throughPassion body"
    "shown body"
    "\<forall> g. throughPassion g \<longrightarrow> shown g \<longrightarrow> encourage g"
  shows "(possessed soul \<and> soul \<noteq> body) \<and> encourage body"
proof -
  have earlier: "(possessed soul \<and> soul \<noteq> body) \<and> \<not> (\<forall> g. possessed g \<longrightarrow> throughPassion g)" by (rule the_priority_of_merit_for_bodily_glory_supplies_no_priority_requirement_for_the_already_possessed_vision[where soul=soul and body=body and possessedInitially=possessed and acquiredThroughPassion=throughPassion, OF assms(1-3)])
  from earlier assms(3-5) show ?thesis by blast
qed

end
