theory The_Object_Of_Vision
  imports Contemplation_And_Its_Limits Aquinas_HumanOrigins Aquinas_Vision
begin

lemma sharing_the_angels_feast_can_mean_contemplating_god_with_them:
  fixes human angel :: "'p" and god :: "'g" and sees :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and with_whom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "with_whom human angel" "sees human god" "sees angel god"
  shows "\<exists>g. sees human g \<and> sees angel g \<and> with_whom human angel" using assms by blast

lemma angels_can_illuminate_the_soul_without_being_its_creative_origin:
  fixes god angel :: "'e" and soul :: "'f" and produces creates illuminates :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes production: "\<exists>x. produces x soul" and mode: "\<forall>x. produces x soul \<longrightarrow> creates x soul"
    and first_cause: "\<forall>x y. creates x y \<longrightarrow> x = god" and ministry: "illuminates angel soul" and distinct: "angel \<noteq> god"
  shows "produces god soul \<and> illuminates angel soul \<and> \<not> produces angel soul"
proof -
  have origin: "produces god soul \<and> (\<forall>x. produces x soul \<longrightarrow> x = god)"
    by (rule the_soul_has_no_created_maker_as_intermediate_creator[where god=god and soul=soul and produces=produces and creates=creates, OF production mode first_cause])
  show ?thesis using origin ministry distinct by blast
qed

lemma attaining_an_angelic_mode_of_vision_can_leave_a_distinct_object:
  fixes human angel god :: "'e" and mode obj :: "'e \<Rightarrow> 'e"
  assumes "mode human = mode angel" "obj human = god" "obj angel = god" "god \<noteq> angel"
  shows "mode human = mode angel \<and> obj human = obj angel \<and> obj human \<noteq> angel" using assms by simp

lemma jeremiahs_object_of_final_glory_identifies_the_end_of_blessed_knowledge:
  fixes g god :: "'g" and beatifying glory :: "'g \<Rightarrow> bool"
  assumes "beatifying g" "\<And>x. beatifying x \<Longrightarrow> glory x" "\<And>x. glory x \<Longrightarrow> x = god"
  shows "g = god" using assms by blast

lemma truth_by_participation_excludes_the_angel_while_truth_by_essence_meets_the_criterion:
  fixes angel god :: "'g" and angelic received_being received_truth complete essential_truth :: "'g \<Rightarrow> bool"
  assumes creature: "angelic angel" and receipt: "\<forall>x. angelic x \<longrightarrow> received_being x"
    and convertible: "\<forall>x. received_being x \<longrightarrow> received_truth x" and limit: "\<forall>x. complete x \<longrightarrow> \<not> received_truth x"
    and divine: "essential_truth god" and adequacy: "\<And>x. essential_truth x \<Longrightarrow> complete x"
  shows "\<not> complete angel \<and> complete god \<and> angel \<noteq> god"
proof -
  have bounded: "\<not> complete angel" by (rule angelic_truth_participated[where angel=angelic and receivedBeing=received_being and
    receivedTruth=received_truth and completes=complete and g=angel, OF creature receipt convertible limit])
  show ?thesis using bounded divine adequacy by metis
qed

lemma dionysian_unknowing_on_the_way_is_compatible_with_vision_at_the_end:
  fixes on_way sees :: "'s \<Rightarrow> bool" and now later :: "'s"
  assumes "on_way now" "\<And>s. on_way s \<Longrightarrow> \<not> sees s" "sees later"
  shows "\<not> sees now \<and> \<not> on_way later \<and> \<not> (\<forall>s. \<not> sees s)" using assms by blast

lemma a_common_object_of_vision_allows_unequal_comprehension_by_the_viewers:
  fixes human angel god :: "'p" and essence :: "'g" and sees :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and created comprehends unlimited :: "'p \<Rightarrow> bool"
  assumes finite_light: "\<forall>p. created p \<longrightarrow> \<not> unlimited p" and adequate: "\<forall>p. comprehends p \<longrightarrow> unlimited p"
    and h: "created human \<and> sees human essence" and a: "created angel \<and> sees angel essence"
    and divine: "sees god essence \<and> comprehends god"
  shows "(sees human essence \<and> \<not> comprehends human) \<and> (sees angel essence \<and> \<not> comprehends angel) \<and> (sees god essence \<and> comprehends god)"
proof -
  have bounded: "\<forall>p. created p \<longrightarrow> \<not> comprehends p" by (rule vision_falls_short_of_comprehension[where created=created and
    comprehends=comprehends and unlimitedLight=unlimited, OF finite_light adequate])
  show ?thesis using bounded h a divine by blast
qed

lemma the_promised_manifestation_supplies_a_witness_of_likeness_and_vision:
  fixes appears like_god sees_as_he_is :: "'s \<Rightarrow> bool"
  assumes "\<exists>s. appears s" "\<And>s. appears s \<Longrightarrow> like_god s \<and> sees_as_he_is s"
  shows "\<exists>s. like_god s \<and> sees_as_he_is s" using assms by blast

lemma observing_an_effect_can_leave_its_explanation_underdetermined:
  shows "\<exists>observation cause :: bool \<Rightarrow> bool. observation False = observation True \<and> cause False \<noteq> cause True \<and>
    \<not> (\<exists>decode :: bool \<Rightarrow> bool. \<forall>s. decode (observation s) = cause s)"
proof -
  have undecodable: "\<not> (\<exists>decode :: bool \<Rightarrow> bool. \<forall>s. decode True = s)" by metis
  show ?thesis by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>s. s"], simp add: undecodable)
qed

lemma inquiry_from_a_created_effect_requires_vision_if_the_inquirer_is_perfectly_happy:
  fixes p :: "'p" and knows_effect knows_cause sees_essence seeks_essence satisfied :: "'p \<Rightarrow> bool"
  assumes observes: "knows_effect p" and inference: "\<And>x. knows_effect x \<Longrightarrow> knows_cause x"
    and wonder: "\<forall>x. knows_cause x \<longrightarrow> \<not> sees_essence x \<longrightarrow> seeks_essence x" and rest: "\<forall>x. satisfied x \<longrightarrow> \<not> seeks_essence x"
  shows "(\<not> sees_essence p \<longrightarrow> seeks_essence p \<and> \<not> satisfied p) \<and> (satisfied p \<longrightarrow> sees_essence p)"
proof
  have effect: "knows_cause p" by (rule inference[OF observes])
  show "\<not> sees_essence p \<longrightarrow> seeks_essence p \<and> \<not> satisfied p" using effect wonder rest by blast
  show "satisfied p \<longrightarrow> sees_essence p" by (rule impI, rule first_cause_must_be_known_in_essence[where knowsCause=knows_cause and
    seesEssence=sees_essence and seeksEssence=seeks_essence and satisfied=satisfied and p=p, OF effect wonder rest], assumption)
qed

lemma the_possibility_argument_requires_a_bridge_from_natural_desire_to_attainability:
  fixes rational wonders wants can_attain :: "'p \<Rightarrow> bool"
  assumes observer: "\<exists>x. rational x \<and> wonders x" and wonder: "\<forall>x. wonders x \<longrightarrow> wants x"
    and fulfillment: "\<forall>x. rational x \<longrightarrow> wants x \<longrightarrow> can_attain x"
  shows "\<exists>x. rational x \<and> can_attain x" by (rule desire_to_know_the_first_cause[where rational=rational and
    wonders=wonders and desiresCause=wants and canAttain=can_attain, OF observer wonder fulfillment])

lemma the_relative_excellence_of_angelic_contemplation_leaves_a_higher_object:
  fixes science angel divine :: "'g" and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "higher angel science" "higher divine angel" "\<And>x y z. higher x y \<Longrightarrow> higher y z \<Longrightarrow> higher x z"
  shows "higher divine science \<and> \<not> (\<forall>x. \<not> higher x angel)" using assms by blast

end
