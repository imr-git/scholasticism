theory Aquinas_TheSubjectThatSensesAndTheObjectThatItApprehends
  imports Aquinas_ThreeOrdersOfPriorityAmongThePowersOfTheSoul
begin

lemma extending_the_subject_relation_of_bodily_powers_to_every_power_named_from_the_soul_would_put_each_in_the_soul_alone:
  fixes soul body :: "'person"
    and muscular sensory :: "'kind"
    and belongs borne :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "belongs muscular body \<and> borne muscular body"
    "belongs sensory soul"
    "\<forall> f s. belongs f s \<longrightarrow> borne f s"
  shows "borne sensory soul \<and> (\<exists> f. belongs f body \<and> borne f body)"
  using assms by blast

lemma attributing_sensation_to_the_body_through_the_soul_gives_a_subject_only_if_priority_of_source_is_priority_of_inherence:
  fixes soul body :: "'person"
    and vision :: "'kind"
    and explains :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and primarySubject :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "explains soul body vision"
    "\<forall> x y f. explains x y f \<longrightarrow> primarySubject x f"
  shows "primarySubject soul vision \<and> (\<exists> y. explains soul y vision)"
  using assms by blast

lemma an_affection_apprehended_without_a_present_external_body_would_entail_disembodied_sensing_only_under_a_further_rule:
  fixes fear :: "'kind"
    and perceived external assisted :: "'kind \<Rightarrow> bool"
    and soulAlone :: "bool"
  assumes "perceived fear \<and> \<not> external fear"
    "\<forall> e. perceived e \<longrightarrow> \<not> external e \<longrightarrow> \<not> assisted e"
    "(\<exists> e. perceived e \<and> \<not> assisted e) \<longrightarrow> soulAlone"
  shows "(perceived fear \<and> \<not> assisted fear) \<and> soulAlone"
  using assms by blast

lemma augustines_example_of_fear_allows_a_bodily_sign_with_an_origin_in_the_soul:
  fixes fright bodilyCause :: "'kind"
    and trembles fromSoul fromBody :: "'kind \<Rightarrow> bool"
  assumes "trembles fright \<and> fromSoul fright \<and> \<not> fromBody fright"
    "trembles bodilyCause \<and> fromBody bodilyCause"
  shows "(trembles fright \<and> fromSoul fright) \<and> fright \<noteq> bodilyCause \<and> \<not> (\<forall> e. trembles e \<longrightarrow> fromBody e)"
  using assms by metis

lemma aristotles_assignment_of_sensation_to_the_living_whole_precludes_ascribing_every_sensory_power_to_the_soul_alone:
  fixes compound soul :: "'person"
    and vision :: "'kind"
    and inWhich :: "'kind \<Rightarrow> 'person"
    and perceiver :: "'person"
    and sensory :: "'kind \<Rightarrow> bool"
  assumes "perceiver = compound"
    "inWhich vision = perceiver"
    "sensory vision"
    "compound \<noteq> soul"
  shows "(inWhich vision = compound \<and> inWhich vision \<noteq> soul) \<and> \<not> (\<forall> p. sensory p \<longrightarrow> inWhich p = soul)"
  using assms by metis

lemma following_the_subjects_of_sight_and_understanding_assigns_their_powers_to_different_bearers:
  fixes sight intellect seeing thinking :: "'kind"
    and compound soul :: "'person"
    and actOf :: "'kind \<Rightarrow> 'kind"
    and bearerOfAct bearerOfPower :: "'kind \<Rightarrow> 'person"
  assumes "\<forall> f. bearerOfPower f = bearerOfAct (actOf f)"
    "actOf sight = seeing"
    "actOf intellect = thinking"
    "bearerOfAct seeing = compound"
    "bearerOfAct thinking = soul"
    "compound \<noteq> soul"
  shows "(bearerOfPower sight = compound \<and> bearerOfPower intellect = soul) \<and> \<not> (\<forall> f. bearerOfPower f = soul) \<and> \<not> (\<forall> f. bearerOfPower f = compound)"
  proof -
  note h = the_subject_of_a_power_follows_the_subject_of_its_operation[where sight=sight and intellect=intellect and seeing=seeing and thinking=thinking and compound=compound and soul=soul and actOf=actOf and subjectOfAct=bearerOfAct and subjectOfPower=bearerOfPower, OF assms(1-5)]
  show ?thesis using h assms by metis
qed

lemma all_powers_can_originate_in_the_soul_while_one_belongs_to_the_composite_as_its_subject:
  fixes soul composite :: "'person"
    and vision :: "'kind"
    and fromSource :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and subject :: "'kind \<Rightarrow> 'person"
  assumes "\<forall> p. fromSource p soul"
    "subject vision = composite"
    "composite \<noteq> soul"
  shows "(fromSource vision soul \<and> subject vision = composite) \<and> \<not> (\<forall> p s. fromSource p s \<longrightarrow> subject p = s)"
  using assms by metis

lemma the_priority_of_the_soul_in_explaining_organic_sight_does_not_transfer_that_exercise_from_its_living_subject:
  fixes soul composite :: "'person"
    and seeing :: "'kind"
    and source subject :: "'kind \<Rightarrow> 'person"
  assumes "source seeing = soul"
    "subject seeing = composite"
    "soul \<noteq> composite"
  shows "source seeing \<noteq> subject seeing \<and> \<not> (\<forall> e. source e = subject e)"
  using assms by metis

lemma a_wound_and_a_sadness_apprehended_on_hearing_news_can_differ_as_objects_while_both_episodes_use_a_bodily_power:
  fixes wound sorrow :: "'kind"
    and organic objectInBody :: "'kind \<Rightarrow> bool"
  assumes "organic wound \<and> objectInBody wound"
    "organic sorrow \<and> \<not> objectInBody sorrow"
  shows "(organic wound \<and> organic sorrow \<and> wound \<noteq> sorrow) \<and> \<not> (\<forall> e. organic e \<longrightarrow> objectInBody e)"
  using assms by metis

lemma an_absent_neighbour_imagined_and_the_love_grasped_in_a_command_exhibit_two_kinds_of_object_beyond_present_visual_stimuli:
  fixes letters neighbor love :: "'kind"
    and presentToEye pictured understood :: "'kind \<Rightarrow> bool"
  assumes "presentToEye letters"
    "\<not> presentToEye neighbor \<and> pictured neighbor"
    "understood love \<and> \<not> pictured love"
  shows "(letters \<noteq> neighbor \<and> neighbor \<noteq> love) \<and> \<not> (\<forall> x. understood x \<longrightarrow> pictured x) \<and> (\<exists> x. pictured x \<and> \<not> presentToEye x)"
  proof -
  note h = the_letters_the_imagined_neighbour_and_the_love_grasped_in_one_command_are_three_distinct_objects_of_attention[where letters=letters and neighbour=neighbor and love=love and presentToEye=presentToEye and pictured=pictured and understood=understood, OF assms]
  show ?thesis using h assms by blast
qed

end
