theory The_Common_Measure_Of_Fear_And_Daring
  imports Moral_Passion_Order Moral_Virtue_Species
begin

datatype practical_matter = AttractionOrAversion | SeriousDanger | DifficultGood | InjuryReceived
fun matter_for_virtue :: "passion \<Rightarrow> practical_matter" where
  "matter_for_virtue Love = AttractionOrAversion" | "matter_for_virtue Desire = AttractionOrAversion"
| "matter_for_virtue Joy = AttractionOrAversion" | "matter_for_virtue Hatred = AttractionOrAversion"
| "matter_for_virtue Aversion = AttractionOrAversion" | "matter_for_virtue Sorrow = AttractionOrAversion"
| "matter_for_virtue Fear = SeriousDanger" | "matter_for_virtue Daring = SeriousDanger"
| "matter_for_virtue Hope = DifficultGood" | "matter_for_virtue Despair = DifficultGood" | "matter_for_virtue Anger = InjuryReceived"

lemma a_remote_principle_and_end_common_to_all_the_passions_leave_distinct_practical_matters:
  fixes beginning :: "passion \<Rightarrow> 'b" and endOf :: "passion \<Rightarrow> 'e"
  assumes commonStart: "\<forall>p q. beginning p = beginning q" and commonEnd: "\<forall>p q. endOf p = endOf q"
  shows "(beginning Fear = beginning Hope \<and> endOf Fear = endOf Hope) \<and>
    matter_for_virtue Fear \<noteq> matter_for_virtue Hope \<and> \<not> (\<forall>p q. beginning p = beginning q \<longrightarrow> endOf p = endOf q \<longrightarrow> matter_for_virtue p = matter_for_virtue q)"
proof -
  have diff: "matter_for_virtue Fear \<noteq> matter_for_virtue Hope" by simp
  show ?thesis using commonStart commonEnd diff by blast
qed

lemma the_mean_governing_fear_and_daring_also_respects_the_earlier_pairs_of_contraries:
  fixes governs :: "practical_matter \<Rightarrow> 'v"
  shows "(Fear \<noteq> Daring \<and> governs (matter_for_virtue Fear) = governs (matter_for_virtue Daring)) \<and>
    (\<forall>p q. paired p = Some q \<longrightarrow> matter_for_virtue p = matter_for_virtue q)"
proof -
  have pair: "Fear \<noteq> Daring \<and> governs (matter_for_virtue Fear) = governs (matter_for_virtue Daring)"
    by (rule opposite_passions_can_share_one_virtue[where measureOf=matter_for_virtue and governing=governs and fear=Fear and daring=Daring]) simp_all
  have all: "\<And>p q. paired p = Some q \<Longrightarrow> matter_for_virtue p = matter_for_virtue q" by (case_tac p) auto
  show ?thesis using all pair by blast
qed

lemma the_order_from_love_through_desire_to_joy_preserves_one_matter_as_does_the_opposed_series:
  "(stage Love < stage Desire \<and> stage Desire < stage Joy) \<and>
   (matter_for_virtue Love = matter_for_virtue Desire \<and> matter_for_virtue Desire = matter_for_virtue Joy) \<and>
   (stage Hatred < stage Aversion \<and> stage Aversion < stage Sorrow) \<and>
   (matter_for_virtue Hatred = matter_for_virtue Aversion \<and> matter_for_virtue Aversion = matter_for_virtue Sorrow)"
proof -
  have series: "stage Love < stage Desire \<and> stage Desire < stage Joy" by (rule love_desire_enjoyment)
  show ?thesis by (rule conjI[OF series]) simp
qed

lemma anger_has_its_own_practical_matter_even_without_a_paired_contrary:
  "paired Anger = None \<and> (faculty_of Anger = faculty_of Fear \<and> passion_object Anger = passion_object Fear) \<and>
   (matter_for_virtue Anger \<noteq> matter_for_virtue Fear \<and> matter_for_virtue Anger \<noteq> matter_for_virtue Hope)"
proof -
  have separate: "paired Anger = None" using anger_has_no_paired_contrary[of Anger] by blast
  show ?thesis by (rule conjI[OF separate]) simp
qed

lemma the_six_concupiscible_kinds_share_a_matter_while_the_five_irascibles_fall_under_three:
  "(\<forall>p. (p \<in> set concupiscible_kinds) = (matter_for_virtue p = AttractionOrAversion)) \<and>
   (\<forall>p. (p \<in> set irascible_kinds) = (matter_for_virtue p = SeriousDanger \<or> matter_for_virtue p = DifficultGood \<or> matter_for_virtue p = InjuryReceived)) \<and>
   (\<forall>p. p \<in> set concupiscible_kinds \<or> p \<in> set irascible_kinds)"
proof -
  have con: "\<And>p. (p \<in> set concupiscible_kinds) = (matter_for_virtue p = AttractionOrAversion)" by (case_tac p) (simp_all add: concupiscible_kinds_def)
  have ir: "\<And>p. (p \<in> set irascible_kinds) = (matter_for_virtue p = SeriousDanger \<or> matter_for_virtue p = DifficultGood \<or> matter_for_virtue p = InjuryReceived)" by (case_tac p) (simp_all add: irascible_kinds_def)
  show ?thesis using con ir eleven_kinds by blast
qed

end
