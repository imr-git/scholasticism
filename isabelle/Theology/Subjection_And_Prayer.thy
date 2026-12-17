theory Subjection_And_Prayer
  imports Concrete_Predication Passions_In_Christ
begin

lemma participated_goodness_providence_and_obedience:
  assumes "created human" "\<And>n. created n \<Longrightarrow> participates n" "\<And>n. created n \<Longrightarrow> governed n"
    "act_of obedience human" "free obedience" "conforms obedience"
    "\<And>a n. act_of a n \<Longrightarrow> free a \<Longrightarrow> conforms a \<Longrightarrow> obeys n"
  shows "participates human \<and> governed human \<and> obeys human" using assms by blast

lemma qualifying_service_preserves_divine_equality:
  assumes human: "serves human" and deity: "equal divine" and equality: "\<And>r. equal r \<Longrightarrow> \<not> serves r"
    and live: "available divine"
  shows "serves human \<and> \<not> (\<forall>r. available r \<longrightarrow> serves r)"
  by (rule qualification_removes_a_false_reading[where personal=divine and human=human and available=available and true_of=serves])
    (use live human deity equality in auto)

lemma final_subjection_of_members_can_follow_the_heads_present_obedience:
  "\<exists>(obedient :: bool \<Rightarrow> bool) (rules :: bool \<Rightarrow> bool) (fulfilled :: bool \<Rightarrow> bool).
    (\<forall>t. obedient t \<and> rules t) \<and> \<not> fulfilled False \<and> fulfilled True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ id]) simp

lemma ordering_two_respects_does_not_require_two_supposits:
  "\<exists>(bearer :: bool \<Rightarrow> unit) (under :: bool \<Rightarrow> bool \<Rightarrow> bool).
    (\<forall>r. \<not> under r r) \<and> under False True \<and> bearer False = bearer True"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>a b. \<not> a \<and> b"]) simp

lemma one_divine_dominion_is_shared_by_father_and_son:
  assumes "dominion father = dominion son" "dominion father human"
  shows "dominion father human \<and> dominion son human" using assms by simp

lemma a_human_petition_can_request_what_divine_power_effects:
  assumes "wants human g" "\<not> effects human g" "wants divine g"
    "\<And>x. wants divine x \<Longrightarrow> effects divine x"
    "\<And>w x. wants w x \<Longrightarrow> \<not> effects w x \<Longrightarrow> asks w x"
  shows "asks human g \<and> effects divine g \<and> human \<noteq> divine" using assms by blast

lemma knowing_a_future_effect_is_compatible_with_its_dependence_on_prayer:
  "\<exists>(prays :: bool \<Rightarrow> bool) (occurs :: bool \<Rightarrow> bool) (knows :: bool \<Rightarrow> bool).
    (\<forall>p. knows p \<longrightarrow> p) \<and> knows (occurs True) \<and> (\<forall>w. occurs w = prays w) \<and> \<not> occurs False"
  by (rule exI[of _ id], rule exI[of _ id], rule exI[of _ id]) simp

lemma abiding_contemplation_can_exercise_an_already_possessed_union:
  "\<exists>(united :: bool \<Rightarrow> bool) (contemplates :: bool \<Rightarrow> bool).
    (\<forall>t. united t \<and> contemplates t) \<and> \<not> begins_between united"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"]) (simp add: begins_between_def)

lemma reason_can_plead_for_a_desire_of_sense:
  assumes "desires sense relief" "\<And>g. desires sense g \<Longrightarrow> asks reason g"
    "\<And>f g. asks f g \<Longrightarrow> orders f" "\<not> orders sense"
  shows "asks reason relief \<and> \<not> asks sense relief \<and> sense \<noteq> reason" using assms by blast

lemma thanksgiving_and_petition_can_concern_different_goods:
  assumes sight: "enjoys vision" and attainment: "\<And>g. enjoys g \<Longrightarrow> possesses g" and way: "tends glory"
    and outstanding: "\<And>g. tends g \<Longrightarrow> \<not> possesses g" and gratitude: "\<And>g. possesses g \<Longrightarrow> thanks g"
    and petition: "\<And>g. tends g \<Longrightarrow> asks g"
  shows "thanks vision \<and> asks glory \<and> vision \<noteq> glory"
proof -
  have "possesses vision \<and> tends glory \<and> vision \<noteq> glory"
    by (rule attained_vision_and_bodily_glory_still_to_come[where vision=vision and glory=glory and enjoys=enjoys and possesses=possesses and tends=tends]) (use sight attainment way outstanding in auto)
  with gratitude petition show ?thesis by blast
qed

lemma asking_for_ones_own_resurrection_can_benefit_another:
  assumes "asks christ resurrection" "good_for christ resurrection" "benefits resurrection other"
    "\<And>p g q. asks p g \<Longrightarrow> benefits g q \<Longrightarrow> for_whom p q"
  shows "good_for christ resurrection \<and> for_whom christ other" using assms by blast

lemma absolute_petitions_are_heard_while_a_conditional_desire_can_remain_unfulfilled:
  assumes "\<And>g. absolute g \<Longrightarrow> divine g" "\<And>g. divine g \<Longrightarrow> fulfilled g"
    "natural relief" "\<not> fulfilled relief"
  shows "(\<forall>g. absolute g \<longrightarrow> fulfilled g) \<and> natural relief \<and> \<not> absolute relief" using assms by blast

lemma an_ungranted_good_outside_the_intended_range_does_not_refute_a_prayer:
  assumes "\<And>x. for_whom x = intended x" "\<And>x. intended x \<Longrightarrow> receives x" "\<not> receives p"
  shows "\<not> for_whom p \<and> (\<forall>x. for_whom x \<longrightarrow> receives x)" using assms by auto


lemma personal_service_has_a_bearer_and_a_natural_ground:
  assumes "agent act = son" "ground act = human" "obeys act father"
  shows "\<exists>a. agent a = son \<and> ground a = human \<and> obeys a father" using assms by blast

lemma audible_prayer_can_teach_when_silent_desire_is_already_heard:
  assumes "expresses silent" "expresses spoken" "audible spoken" "\<not> audible silent"
    "\<And>a. expresses a \<Longrightarrow> heard a" "\<And>a. expresses a \<Longrightarrow> audible a \<Longrightarrow> instructs a"
  shows "heard silent \<and> heard spoken \<and> instructs spoken \<and> silent \<noteq> spoken" using assms by blast

lemma joy_and_personal_union_can_be_common_while_prayer_is_proper_to_reason:
  assumes "united sense" "united reason" "rejoices reason" "rejoices reason \<Longrightarrow> rejoices sense"
    "prays reason" "\<And>f. prays f \<Longrightarrow> orders f" "\<not> orders sense"
  shows "(united sense \<and> united reason) \<and> rejoices sense \<and> prays reason \<and> \<not> prays sense" using assms by blast

lemma a_cup_that_passes_must_have_been_received:
  assumes "comes arrival" "gone departure" "earlier arrival departure"
  shows "(\<exists>t u. comes t \<and> gone u \<and> earlier t u) \<and> \<not> (\<forall>t. \<not> comes t)" using assms by blast

end
