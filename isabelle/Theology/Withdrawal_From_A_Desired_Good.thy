theory Withdrawal_From_A_Desired_Good
  imports Two_Grounds_Of_Opposition Moral_Hope
begin

fun relative_partner :: "contrast_ground \<Rightarrow> passion \<Rightarrow> passion option" where
  "relative_partner OpposedObjects Hope = Some Fear"
| "relative_partner OpposedObjects Fear = Some Hope"
| "relative_partner DirectionAboutOneObject Hope = Some Despair"
| "relative_partner DirectionAboutOneObject Despair = Some Hope"
| "relative_partner DirectionAboutOneObject Fear = Some Daring"
| "relative_partner DirectionAboutOneObject Daring = Some Fear"
| "relative_partner _ _ = None"

lemma fixing_the_ground_makes_each_of_the_attested_comparisons_single_valued:
  assumes "attested_contrast g a b"
  shows "relative_partner g a = Some b \<and> relative_partner g b = Some a"
  using assms by (induction rule: attested_contrast.induct) simp_all

lemma fear_and_despair_are_each_the_unique_attested_contrary_of_hope_on_their_own_ground:
  shows "(\<forall>b. attested_contrast OpposedObjects Hope b = (b = Fear)) \<and>
    (\<forall>b. attested_contrast DirectionAboutOneObject Hope b = (b = Despair)) \<and> Fear \<noteq> Despair"
proof -
  have determinate: "\<And>g b. attested_contrast g Hope b \<Longrightarrow> relative_partner g Hope = Some b"
    using fixing_the_ground_makes_each_of_the_attested_comparisons_single_valued by blast
  have same: "attested_contrast DirectionAboutOneObject Hope Despair"
    using no_single_partner_can_record_all_the_contraries_aquinas_gives_for_fear by blast
  show ?thesis using determinate[of OpposedObjects] determinate[of DirectionAboutOneObject] hope_and_fear same by auto
qed

lemma one_desired_good_can_be_hoped_for_and_later_given_up_when_the_estimate_changes:
  fixes hopes despairs possible :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
    and first last :: "'t"
  assumes approach: "\<forall>t g. hopes t g \<longrightarrow> possible t g" and retreat: "\<forall>t g. despairs t g \<longrightarrow> \<not> possible t g"
    and start: "hopes first good" and stop: "despairs last good"
  shows "(hopes first good \<and> \<not> despairs first good) \<and> (despairs last good \<and> \<not> hopes last good) \<and> first \<noteq> last"
  using despair_recedes_from_the_same_good[OF approach retreat start] stop start approach retreat by blast

lemma a_good_can_exceed_ones_estimated_power_without_an_intervening_evil:
  fixes power :: nat
  shows "\<exists>magnitude :: nat. \<exists>obstacle :: bool.
    power < magnitude \<and> obstacle = False \<and> \<not> (magnitude \<le> power \<and> obstacle = False)"
  by (rule exI[of _ "Suc power"], rule exI[of _ False], simp)

datatype appetitive_stance = Approaching | Withdrawing | AtRest

lemma simple_absence_of_hope_also_holds_at_rest_and_does_not_identify_withdrawal:
  shows "(\<forall>s. s = Withdrawing \<longrightarrow> s \<noteq> Approaching) \<and> (\<exists>s. s \<noteq> Approaching \<and> s \<noteq> Withdrawing) \<and>
    (\<exists>s. s \<noteq> Approaching \<and> s = Withdrawing)"
  using appetitive_stance.distinct by (metis)

lemma goods_outside_desire_are_outside_both_hope_and_despair:
  fixes desires hopes withdraws :: "'g \<Rightarrow> bool"
  assumes "\<And>g. hopes g \<Longrightarrow> desires g" "\<And>g. withdraws g \<Longrightarrow> desires g" "withdraws wanted" "\<not> desires indifferent"
  shows "(withdraws wanted \<and> desires wanted) \<and> (\<not> hopes indifferent \<and> \<not> withdraws indifferent) \<and> wanted \<noteq> indifferent"
  using assms by blast

end
