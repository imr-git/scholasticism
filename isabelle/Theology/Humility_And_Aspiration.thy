theory Humility_And_Aspiration
  imports Modesty_And_Other_Acts
begin

lemma humility_and_magnanimity_can_concur_on_the_same_due_undertaking:
  fixes checksPresumption resistsDespair fitsCapacity :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "checksPresumption undertaking"
    "resistsDespair undertaking"
    "fitsCapacity undertaking"
  shows "\<exists> a. fitsCapacity a \<and> checksPresumption a \<and> resistsDespair a"
  using assms by blast

lemma knowledge_of_a_limit_can_direct_the_appetite_without_being_its_act:
  fixes knowsLimit canDirectDesire restrainsDesire :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "knowsLimit person"
    "\<forall> p. knowsLimit p \<longrightarrow> canDirectDesire p"
    "restrainsDesire person"
  shows "canDirectDesire person \<and> restrainsDesire person"
  using assms by blast

lemma recognizing_a_neighbors_gift_does_not_require_denying_a_gift_in_oneself:
  fixes hasGift :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and selfPerson neighbor :: "'p"
    and first second :: "'g"
  assumes "hasGift neighbor first \<and> \<not> hasGift selfPerson first"
    "hasGift selfPerson second"
  shows "\<exists> g. hasGift neighbor g \<and> \<not> hasGift selfPerson g \<and> (\<exists> h. hasGift selfPerson h)"
  using assms by blast

lemma humility_can_be_allied_to_temperance_through_its_restraining_mode:
  fixes restrainsImmoderateHope sharesTemperateMode allied :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "restrainsImmoderateHope humility"
    "\<forall> v. restrainsImmoderateHope v \<longrightarrow> sharesTemperateMode v"
    "\<forall> v. sharesTemperateMode v \<longrightarrow> allied v"
  shows "allied humility"
  using assms by blast

lemma disposing_the_appetite_to_right_order_and_having_the_last_end_as_object_differ:
  fixes disposesToOrder reachesLastEnd ranksFirst :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "disposesToOrder humility"
    "\<not> reachesLastEnd humility"
    "\<forall> v. ranksFirst v \<longrightarrow> reachesLastEnd v"
  shows "\<exists> v. disposesToOrder v \<and> \<not> ranksFirst v"
  using assms by blast

lemma a_disposition_can_be_manifested_by_different_outward_signs:
  fixes signifiesHumilityOf :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and words gesture :: "'a"
    and monk :: "'p"
  assumes "signifiesHumilityOf words monk"
    "signifiesHumilityOf gesture monk"
    "words \<noteq> gesture"
  shows "\<exists> a c p. signifiesHumilityOf a p \<and> signifiesHumilityOf c p \<and> a \<noteq> c"
  using assms by blast

end
