theory Gratitude_And_Benefit
  imports Disobedience_And_Charity
begin

lemma a_person_without_public_office_can_be_owed_gratitude:
  fixes freelyBenefits owedGratitude holdsDignity :: "'p \<Rightarrow> bool"
    and benefactor :: "'p"
  assumes "freelyBenefits benefactor"
    "\<forall> p. freelyBenefits p \<longrightarrow> owedGratitude p"
    "\<not> holdsDignity benefactor"
  shows "\<exists> p. owedGratitude p \<and> \<not> holdsDignity p"
  using assms by blast

lemma magnitude_of_the_gift_and_gratuity_relative_to_the_recipient_can_rank_differently:
  fixes greaterAbsolutely moreGratuitousForRecipient :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and preservation pardon :: "'g"
  assumes "greaterAbsolutely preservation pardon"
    "moreGratuitousForRecipient pardon preservation"
    "\<forall> a c. moreGratuitousForRecipient a c \<longrightarrow> \<not> moreGratuitousForRecipient c a"
  shows "\<not> (\<forall> a c. greaterAbsolutely a c \<longrightarrow> moreGratuitousForRecipient a c)"
  using assms by blast

lemma need_can_add_support_to_the_recognition_due_a_benefactor:
  fixes benefactor inNeed owedHonor owedSupport :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "benefactor person"
    "inNeed person"
    "\<forall> p. benefactor p \<longrightarrow> owedHonor p"
    "\<forall> p. benefactor p \<longrightarrow> inNeed p \<longrightarrow> owedSupport p"
  shows "owedHonor person \<and> owedSupport person"
  using assms by (rule need_can_add_support_to_the_honor_owed_a_parent)

lemma prompt_gratitude_of_will_can_precede_a_suitable_material_return:
  fixes owesAcknowledgment suitableForReturn owesImmediateGift :: "'t \<Rightarrow> bool"
    and now :: "'t"
  assumes "owesAcknowledgment now"
    "\<not> suitableForReturn now"
    "\<forall> t. owesImmediateGift t \<longrightarrow> suitableForReturn t"
  shows "owesAcknowledgment now \<and> \<not> owesImmediateGift now"
  using assms by blast

lemma equal_transfers_can_differ_in_generosity_of_intention:
  fixes amount :: "'g \<Rightarrow> 'm"
    and intention :: "'g \<Rightarrow> 'i"
    and first second :: "'g"
  assumes "amount first = amount second"
    "intention first \<noteq> intention second"
  shows "\<not> (\<forall> x y. amount x = amount y \<longrightarrow> intention x = intention y)"
  using assms by blast

lemma a_return_beyond_equivalence_contains_a_positive_free_excess:
  fixes gift returned :: nat
  shows "gift < returned \<longleftrightarrow> (\<exists>surplus :: nat. 0 < surplus \<and> returned = gift + surplus)"
proof
  assume "gift < returned"
  then show "\<exists>surplus :: nat. 0 < surplus \<and> returned = gift + surplus"
    by (intro exI[where x="returned - gift"]) arith
next
  assume "\<exists>surplus :: nat. 0 < surplus \<and> returned = gift + surplus"
  then show "gift < returned" by auto
qed

end
