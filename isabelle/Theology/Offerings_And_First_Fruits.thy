theory Offerings_And_First_Fruits
  imports Sacrifice_And_Signs
begin

datatype offering_use = Consumed_In_Rite | Retained_For_Worship | Maintains_Ministers

fun sacrificial_use :: "offering_use \<Rightarrow> bool" where
  "sacrificial_use Consumed_In_Rite = True"
| "sacrificial_use _ = False"

lemma offered_goods_have_both_sacrificial_and_other_uses:
  "(\<exists>u. sacrificial_use u) \<and> (\<exists>u. \<not> sacrificial_use u)"
  by (auto intro: exI[where x=Consumed_In_Rite] exI[where x=Retained_For_Worship])

lemma entrusted_offerings_can_be_administered_for_the_poor:
  fixes administers receivesSupport :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and minister beneficiary :: "'p"
    and gift :: "'g"
  assumes "administers minister gift"
    "receivesSupport beneficiary gift"
    "minister \<noteq> beneficiary"
  shows "\<exists> p q g. administers p g \<and> receivesSupport q g \<and> p \<noteq> q"
  using assms by blast

lemma ownership_alone_cannot_authorize_a_gift_owed_for_a_parents_support:
  fixes lawfullyPossessed owedForSupport mayOffer :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "lawfullyPossessed goods"
    "owedForSupport goods"
    "\<forall> g. owedForSupport g \<longrightarrow> \<not> mayOffer g"
  shows "\<not> (\<forall> g. lawfullyPossessed g \<longrightarrow> mayOffer g)"
  using assms by blast

lemma first_fruits_particularize_the_acknowledgment_of_a_received_good:
  fixes chosenFirstFruit offeredInThanks acknowledgesGift :: "'g \<Rightarrow> bool"
    and harvest :: "'g"
  assumes "chosenFirstFruit harvest"
    "\<forall> g. chosenFirstFruit g \<longrightarrow> offeredInThanks g"
    "\<forall> g. offeredInThanks g \<longrightarrow> acknowledgesGift g"
  shows "acknowledgesGift harvest"
  using assms by blast

end
