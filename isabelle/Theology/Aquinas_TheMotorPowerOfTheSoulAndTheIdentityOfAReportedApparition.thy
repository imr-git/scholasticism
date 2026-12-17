theory Aquinas_TheMotorPowerOfTheSoulAndTheIdentityOfAReportedApparition
  imports Aquinas_TheBodyTheSoulInformsAndTheMatterOutsideIt
begin

lemma the_power_of_some_spiritual_substances_to_move_external_bodies_is_not_an_unqualified_property_of_every_spirit:
  fixes angel soul :: "'agent"
    and body :: "'body"
    and spiritual :: "'agent \<Rightarrow> bool"
    and moves :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "spiritual angel \<and> moves angel body"
    "spiritual soul \<and> \<not> moves soul body"
  shows "(spiritual angel \<and> spiritual soul \<and> angel \<noteq> soul) \<and> \<not> (\<forall> x. spiritual x \<longrightarrow> moves x body)"
  using assms by metis

lemma the_narrator_of_a_magicians_claim_and_the_person_whose_soul_he_claims_to_command_have_different_evidentiary_roles:
  fixes aquila simon :: "'agent"
    and statement :: "'claim"
    and repeats asserts verifies :: "'agent \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes "repeats aquila statement"
    "asserts simon statement"
    "aquila \<noteq> simon"
    "\<not> verifies aquila statement"
  shows "(repeats aquila statement \<and> asserts simon statement \<and> aquila \<noteq> simon) \<and> \<not> (\<forall> a c. repeats a c \<longrightarrow> verifies a c)"
  using assms by blast

lemma aristotles_comparison_of_soul_and_body_requires_fitness_of_the_instrument_in_place_of_an_arbitrary_body:
  fixes suitableBody alienBody :: "'tool"
    and fit serves :: "'tool \<Rightarrow> bool"
  assumes "fit suitableBody \<and> serves suitableBody"
    "\<not> fit alienBody"
    "\<forall> b. serves b \<longrightarrow> fit b"
  shows "(serves suitableBody \<and> \<not> serves alienBody \<and> suitableBody \<noteq> alienBody) \<and> \<not> (\<forall> b. serves b)"
  using assms by metis

lemma the_case_of_a_lifeless_member_exposes_the_condition_that_no_body_fulfils_for_a_separated_soul:
  fixes soul member :: "'being"
    and separated :: "'being \<Rightarrow> bool"
    and animates moves gifted :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "separated soul"
    "\<forall> x y. separated x \<longrightarrow> \<not> animates x y"
    "\<forall> x y. moves x y \<longrightarrow> animates x y"
  shows "(\<forall> b. \<not> moves soul b) \<and> (gifted soul member \<longrightarrow> \<not> moves soul member)"
  using a_separated_soul_has_no_living_member_under_its_natural_motor_power[where soul=soul and separated=separated and animates=animates and movesByNature=moves, OF assms] by blast

lemma the_same_inference_from_embodied_to_separated_operation_needs_different_object_conditions_for_motion_and_for_understanding:
  fixes motion intellect :: "'power"
    and needsBodyWhileJoined intrinsicNeed worksApart :: "'power \<Rightarrow> bool"
  assumes "needsBodyWhileJoined motion \<and> needsBodyWhileJoined intellect"
    "intrinsicNeed motion \<and> \<not> intrinsicNeed intellect"
    "\<forall> p. intrinsicNeed p \<longrightarrow> \<not> worksApart p"
    "worksApart intellect"
  shows "(\<not> worksApart motion \<and> worksApart intellect \<and> motion \<noteq> intellect) \<and> \<not> (\<forall> p. needsBodyWhileJoined p \<longrightarrow> \<not> worksApart p)"
  using assms by metis

lemma a_motors_limit_to_its_proper_body_cannot_be_replaced_by_an_unrestricted_power_over_any_smaller_body:
  fixes own smaller :: "'body"
    and size :: "'body \<Rightarrow> nat"
    and proper movable :: "'body \<Rightarrow> bool"
  assumes "size smaller < size own"
    "proper own \<and> \<not> proper smaller"
    "\<forall> b. movable b \<longrightarrow> proper b"
  shows "(size smaller < size own \<and> \<not> movable smaller \<and> proper own) \<and> \<not> (\<forall> b. size b < size own \<longrightarrow> movable b)"
  using assms by blast

lemma identical_reported_speech_can_fit_a_claim_of_identity_and_a_deliberate_impersonation:
  fixes genuine imposture :: "'case"
    and spoken :: "'case \<Rightarrow> bool"
    and byDeparted :: "'case \<Rightarrow> bool"
  assumes "spoken genuine \<and> spoken imposture"
    "byDeparted genuine \<and> \<not> byDeparted imposture"
  shows "genuine \<noteq> imposture \<and> \<not> (\<forall> c. spoken c \<longrightarrow> byDeparted c) \<and> \<not> (\<forall> c. spoken c \<longrightarrow> \<not> byDeparted c)"
  using assms by metis

end
