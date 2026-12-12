theory The_Reach_Of_Command_In_An_Embodied_Agent
  imports Moral_Command
begin

lemma regulating_a_particular_presentation_can_leave_an_organic_condition_outside_direct_command:
  fixes image body :: "'input"
    and governed organic affects :: "'input \<Rightarrow> bool"
  assumes presentation: "governed image"
    and organ: "organic body"
    and limit: "(\<forall> x. organic x \<longrightarrow> \<not> governed x)"
    and sensitive: "affects image \<and> affects body"
  shows "(governed image \<and> \<not> governed body \<and> image \<noteq> body) \<and> \<not> ((\<forall> x. affects x \<longrightarrow> governed x))"
proof -
  have partial_rule: "governed image \<and> \<not> governed body \<and> image \<noteq> body"
    by (rule sensitive_appetite_partially_governable[where governed=governed and bodilyDisposition=organic, OF presentation organ limit])
  then show ?thesis using sensitive by blast
qed

lemma a_sudden_movement_can_escape_an_actual_direction_even_when_foresight_could_have_prevented_it:
  fixes actual guarded :: "'occasion"
    and desires foreseen restrains :: "'occasion \<Rightarrow> bool"
  assumes surprise: "desires actual \<and> \<not> foreseen actual"
    and forethought: "foreseen guarded \<and> restrains guarded"
    and remedy: "(\<forall> t. foreseen t \<longrightarrow> restrains t \<longrightarrow> \<not> desires t)"
  shows "desires actual \<and> \<not> desires guarded \<and> actual \<noteq> guarded"
using assms by metis

lemma a_bodily_quality_can_follow_a_directed_passion_without_an_earlier_disposition_being_chosen:
  fixes before after :: "'quality"
    and directlyChanged followsPassion indirectlyAffected :: "'quality \<Rightarrow> bool"
  assumes antecedent: "\<not> directlyChanged before"
    and effect: "followsPassion after"
    and throughMotion: "(\<forall> q. followsPassion q \<longrightarrow> indirectlyAffected q)"
    and distinction: "\<not> followsPassion before"
  shows "indirectlyAffected after \<and> before \<noteq> after \<and> \<not> directlyChanged before"
using assms by metis

lemma a_direction_to_imagine_or_sense_requires_the_appropriate_object_and_capacity:
  fixes absent immaterial impeded :: "'object"
    and sensed present imagined imaginable organReady :: "'object \<Rightarrow> bool"
  assumes sensation: "(\<forall> x. sensed x \<longrightarrow> present x)"
    and image: "(\<forall> x. imagined x \<longrightarrow> imaginable x \<and> organReady x)"
    and missing: "\<not> present absent"
    and unpictured: "\<not> imaginable immaterial"
    and organ: "\<not> organReady impeded"
  shows "\<not> sensed absent \<and> \<not> imagined immaterial \<and> \<not> imagined impeded"
using assms by blast

lemma directing_the_choice_of_food_need_not_direct_the_digestive_act_to_which_it_is_ordered:
  fixes chooseFood digestion :: "'act"
    and vegetative apprehensive commandable morallyAppraised :: "'act \<Rightarrow> bool"
  assumes natural: "(\<forall> x. vegetative x \<longrightarrow> \<not> apprehensive x)"
    and rational: "(\<forall> x. commandable x \<longrightarrow> apprehensive x)"
    and organic: "vegetative digestion"
    and action: "commandable chooseFood \<and> morallyAppraised chooseFood"
    and praise: "(\<forall> x. morallyAppraised x \<longrightarrow> commandable x)"
  shows "(commandable chooseFood \<and> morallyAppraised chooseFood) \<and> \<not> commandable digestion \<and> \<not> morallyAppraised digestion"
proof -
  have n: "\<not> commandable digestion"
    by (rule vegetative_action_outside_command[where vegetative=vegetative and followsApprehension=apprehensive and commandable=commandable, OF natural rational organic])
  then show ?thesis using action praise by blast
qed

lemma ranking_sensitive_power_above_nutrition_does_not_extend_command_down_the_order:
  fixes sensitive nutritive :: "'power"
    and higher :: "'power \<Rightarrow> 'power \<Rightarrow> bool"
    and followsIdea governable :: "'power \<Rightarrow> bool"
  assumes ranked: "higher sensitive nutritive"
    and rational: "(\<forall> p. governable p \<longrightarrow> followsIdea p)"
    and contrast: "governable sensitive \<and> \<not> followsIdea nutritive"
  shows "\<not> ((\<forall> x y. higher x y \<longrightarrow> governable x \<longrightarrow> governable y))"
using assms by blast

lemma a_shared_relation_of_moving_does_not_transfer_creation_or_total_governance_to_the_soul:
  fixes god soul world body :: "'being"
    and moves creates totallyDirects :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes creator: "moves god world \<and> creates god world"
    and soulMoves: "moves soul body \<and> \<not> creates soul body"
    and creationOrder: "(\<forall> x y. creates x y \<longrightarrow> totallyDirects x y)"
  shows "totallyDirects god world \<and> \<not> ((\<forall> x y. moves x y \<longrightarrow> creates x y))"
using assms by blast

lemma the_commandability_of_a_hand_motion_and_the_involuntary_pulse_track_different_powers:
  fixes sensory vital :: "'power"
    and hand pulse :: "'movement"
    and faculty :: "'movement \<Rightarrow> 'power"
    and governable :: "'power \<Rightarrow> bool"
    and directable :: "'movement \<Rightarrow> bool"
  assumes instrument: "(\<forall> m. directable m \<longleftrightarrow> governable (faculty m))"
    and handPower: "faculty hand = sensory"
    and pulsePower: "faculty pulse = vital"
    and control: "governable sensory"
    and automatic: "\<not> governable vital"
  shows "(directable hand \<and> \<not> directable pulse) \<and> \<not> ((\<forall> m. \<not> directable m))"
proof -
  have r: "directable hand \<and> \<not> directable pulse"
    by (rule limb_obedience_tracks_its_power[where faculty=faculty and controllable=governable and commandable=directable and sensitive=sensory and natural=vital and gesture=hand and pulse=pulse, OF instrument handPower pulsePower control automatic])
  then show ?thesis by blast
qed

lemma the_natural_start_of_a_bodily_movement_does_not_exclude_a_voluntary_later_use:
  fixes pulse gesture :: "'movement"
    and grounds :: "'movement \<Rightarrow> 'movement \<Rightarrow> bool"
    and subjectToChoice :: "'movement \<Rightarrow> bool"
  assumes origin: "grounds pulse gesture"
    and natural: "\<not> subjectToChoice pulse"
    and chosen: "subjectToChoice gesture"
  shows "\<not> ((\<forall> x y. grounds x y \<longrightarrow> \<not> subjectToChoice x \<longrightarrow> \<not> subjectToChoice y))"
using assms by blast

lemma an_image_can_provoke_a_bodily_response_without_putting_its_occurrence_under_command:
  fixes unsought frustrated :: "'occasion"
    and wants responds :: "'occasion \<Rightarrow> bool"
  assumes unexpected: "\<not> wants unsought \<and> responds unsought"
    and failure: "wants frustrated \<and> \<not> responds frustrated"
  shows "(\<not> ((\<forall> t. wants t \<longrightarrow> responds t)) \<and> \<not> ((\<forall> t. responds t \<longrightarrow> wants t))) \<and> unsought \<noteq> frustrated"
using assms by metis

lemma loss_of_a_gift_of_subjection_can_expose_a_natural_condition_already_required_for_movement:
  fixes fallen :: "'state"
    and gift bodilyReady wishes moves :: "'state \<Rightarrow> bool"
  assumes loss: "\<not> gift fallen"
    and naturalOrder: "(\<forall> s. \<not> gift s \<longrightarrow> moves s \<longrightarrow> bodilyReady s)"
    and blockage: "\<not> bodilyReady fallen"
    and desire: "wishes fallen"
  shows "\<not> moves fallen \<and> \<not> ((\<forall> s. wishes s \<longrightarrow> moves s))"
using assms by blast

end
