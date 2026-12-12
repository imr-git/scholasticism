theory The_Opposites_Of_Fear
  imports Moral_Daring Withdrawal_From_A_Desired_Good
begin

lemma the_movement_named_by_daring_can_be_common_to_a_reasonable_act_and_a_vicious_one:
  shows "\<exists>approaches ordered vicious :: bool \<Rightarrow> bool.
    (\<forall>x. vicious x \<longleftrightarrow> approaches x \<and> \<not> ordered x) \<and>
    (\<exists>x. approaches x \<and> ordered x \<and> \<not> vicious x) \<and> (\<exists>x. approaches x \<and> vicious x)"
  apply (rule exI[of _ "\<lambda>b :: bool. True"])
  apply (rule exI[of _ "\<lambda>b :: bool. b"])
  apply (rule exI[of _ "\<lambda>b :: bool. \<not> b"])
  by auto

lemma two_vices_can_be_equally_avoidable_while_only_one_is_the_contrary_of_confidence:
  fixes resembles contrary vicious avoid :: "'h \<Rightarrow> bool"
  assumes "resembles rash \<and> \<not> contrary rash" "contrary distrust"
    "vicious rash \<and> vicious distrust" "\<forall>h. vicious h \<longrightarrow> avoid h"
  shows "(avoid rash \<and> resembles rash \<and> \<not> contrary rash) \<and> (avoid distrust \<and> contrary distrust) \<and>
    \<not> (\<forall>h. avoid h \<longrightarrow> contrary h)"
  using assms by blast

lemma fixing_the_ground_picks_out_daring_or_hope_as_the_unique_attested_opposite_of_fear:
  shows "(\<forall>p. attested_contrast OpposedObjects Fear p \<longleftrightarrow> p = Hope) \<and>
    (\<forall>p. attested_contrast DirectionAboutOneObject Fear p \<longleftrightarrow> p = Daring) \<and> Hope \<noteq> Daring"
proof -
  have ground: "\<And>g p. attested_contrast g Fear p \<Longrightarrow> relative_partner g Fear = Some p"
    using fixing_the_ground_makes_each_of_the_attested_comparisons_single_valued by blast
  have object: "attested_contrast OpposedObjects Fear Hope" and direction: "attested_contrast DirectionAboutOneObject Fear Daring"
    using fear_has_contraries_on_two_grounds_and_the_objects_agree_only_on_one_of_them by blast+
  show ?thesis using ground[of OpposedObjects] ground[of DirectionAboutOneObject] object direction by auto
qed

datatype bearing_of_danger = Recede | Remain | Advance
fun position_of_bearing :: "bearing_of_danger \<Rightarrow> nat" where
    "position_of_bearing Recede = 0" | "position_of_bearing Remain = 1" | "position_of_bearing Advance = 2"
definition bearing_interval where "bearing_interval x y =
  (position_of_bearing x - position_of_bearing y) + (position_of_bearing y - position_of_bearing x)"

lemma maximal_separation_of_direction_is_compatible_with_one_and_the_same_arduous_object:
  shows "paired Fear = Some Daring \<and> passion_object Fear = passion_object Daring \<and>
    (\<forall>b. bearing_interval Recede b \<le> bearing_interval Recede Advance) \<and>
    (\<forall>b. bearing_interval Recede b = bearing_interval Recede Advance \<longleftrightarrow> b = Advance)"
proof -
  have largest: "\<And>b. bearing_interval Recede b \<le> bearing_interval Recede Advance"
    by (rename_tac b, case_tac b; simp add: bearing_interval_def)
  have unique: "\<And>b. bearing_interval Recede b = bearing_interval Recede Advance \<longleftrightarrow> b = Advance"
    by (rename_tac b, case_tac b; simp add: bearing_interval_def)
  show ?thesis using fear_and_daring_pair largest unique by blast
qed

datatype example_of_fearlessness = BlessedRest | RashMovement | LifelessBody | FrightenedAgent
definition example_afraid where "example_afraid x \<longleftrightarrow> x = FrightenedAgent"
definition example_rash where "example_rash x \<longleftrightarrow> x = RashMovement"
definition example_sentient where "example_sentient x \<longleftrightarrow> x \<noteq> LifelessBody"

lemma fearlessness_alone_determines_neither_positive_daring_nor_even_the_presence_of_sensation:
  shows "(\<forall>x. example_rash x \<longrightarrow> \<not> example_afraid x) \<and>
    (\<not> example_afraid BlessedRest \<and> example_sentient BlessedRest \<and> \<not> example_rash BlessedRest) \<and>
    (\<not> example_afraid LifelessBody \<and> \<not> example_sentient LifelessBody) \<and>
    \<not> (\<forall>x. \<not> example_afraid x \<longrightarrow> example_rash x)"
  by (auto simp: example_afraid_def example_rash_def example_sentient_def)

lemma taking_precautions_for_security_can_occur_while_security_is_still_absent:
  fixes fears protects secure :: "'t \<Rightarrow> bool"
  assumes "fears now" "\<forall>t. fears t \<longrightarrow> protects t" "\<forall>t. secure t \<longleftrightarrow> \<not> fears t" "\<not> fears later"
  shows "(protects now \<and> \<not> secure now) \<and> secure later \<and> now \<noteq> later"
  using assms by blast
end
