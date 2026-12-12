theory Promises_Administration_And_The_Use_Of_Offerings_Disputed
  imports Offering_First_Fruits_And_The_Obligation_Of_Worship_Disputed Offerings_And_First_Fruits
begin

lemma exodus_establishes_a_ceremonial_ground_for_the_offering_at_the_three_feasts:
  fixes boundSolelyByOldCeremony stillBinding :: "'a \<Rightarrow> bool"
    and feastOffering :: "'a"
  assumes "boundSolelyByOldCeremony feastOffering"
    "\<forall> a. boundSolelyByOldCeremony a \<longrightarrow> \<not> stillBinding a"
  shows "\<not> stillBinding feastOffering"
  using assms by blast

lemma the_before_and_after_objection_has_no_place_for_a_pledge_awaiting_delivery:
  fixes beforeVoluntaryChoice alreadyDelivered owedNow :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. beforeVoluntaryChoice t \<or> alreadyDelivered t"
    "\<forall> t. beforeVoluntaryChoice t \<longrightarrow> \<not> owedNow t"
    "\<forall> t. alreadyDelivered t \<longrightarrow> \<not> owedNow t"
  shows "\<forall> t. \<not> owedNow t"
  using assms by blast

lemma the_synodal_prohibition_of_a_charge_for_communion_does_not_by_itself_address_every_antecedent_debt:
  fixes preexistingDebt chargeForCommunion :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "preexistingDebt gift"
    "\<not> chargeForCommunion gift"
  shows "\<not> (\<forall> g. preexistingDebt g \<longrightarrow> chargeForCommunion g)"
  using assms by blast

lemma gregorys_exhortation_at_mass_requires_some_offering_without_naming_its_quantity:
  fixes amongFaithful :: "'p \<Rightarrow> bool"
    and shouldProvide :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
  assumes "amongFaithful person"
    "\<forall> p. amongFaithful p \<longrightarrow> (\<exists> g. shouldProvide p g)"
  shows "\<exists> g. shouldProvide person g"
  using assms by blast

lemma ending_the_obligation_peculiar_to_an_ancient_feast_does_not_end_an_obligation_from_an_agreement:
  fixes promised oldFestivalDuty owesOffering :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "promised gift"
    "\<forall> a. promised a \<longrightarrow> owesOffering a"
    "\<not> oldFestivalDuty gift"
  shows "owesOffering gift \<and> \<not> oldFestivalDuty gift"
  using assms by blast

lemma a_gift_pledged_in_advance_can_still_be_due_for_actual_delivery:
  fixes pledged delivered owesDelivery :: "'g \<Rightarrow> bool"
    and promisedGift :: "'g"
  assumes "pledged promisedGift"
    "\<not> delivered promisedGift"
    "\<forall> g. pledged g \<longrightarrow> (\<not> delivered g) \<longrightarrow> owesDelivery g"
  shows "owesDelivery promisedGift \<and> \<not> delivered promisedGift"
  using assms by blast

lemma the_historical_reply_distinguishes_adjudicating_an_antecedent_duty_from_charging_for_a_sacrament:
  fixes adjudicatesAntecedentDebt receivesOffering :: "'p \<Rightarrow> bool"
    and superior priest :: "'p"
  assumes "adjudicatesAntecedentDebt superior"
    "receivesOffering priest"
    "superior \<noteq> priest"
  shows "\<exists> p q. adjudicatesAntecedentDebt p \<and> receivesOffering q \<and> p \<noteq> q"
  using assms by blast

lemma hebrews_uses_sacrificial_language_of_goods_shared_with_people_in_need:
  fixes sharedWithPoor calledSacrifice :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "sharedWithPoor gift"
    "\<forall> a. sharedWithPoor a \<longrightarrow> calledSacrifice a"
  shows "\<exists> a. sharedWithPoor a \<and> calledSacrifice a"
  using assms by blast

lemma a_monk_receiving_parish_goods_would_defeat_an_exclusive_claim_about_all_beneficiaries:
  fixes receivesShare priest :: "'p \<Rightarrow> bool"
    and monk :: "'p"
  assumes "receivesShare monk"
    "\<not> priest monk"
  shows "\<not> (\<forall> p. receivesShare p \<longrightarrow> priest p)"
  using assms by blast

lemma an_authorized_sale_to_a_layperson_can_transfer_the_use_of_a_material_good:
  fixes buysWithPermission mayUse :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and buyer :: "'p"
    and bread :: "'g"
  assumes "buysWithPermission buyer bread"
    "\<forall> p g. buysWithPermission p g \<longrightarrow> mayUse p g"
  shows "mayUse buyer bread"
  using assms by blast

lemma the_canon_attributed_to_damasus_is_invoked_by_analogy_with_the_consecrated_bread:
  fixes admittedToPriestlyUse :: "'p \<Rightarrow> bool"
    and permittedUse :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and layperson :: "'p"
    and consecratedBread :: "'g"
  assumes "\<forall> p. permittedUse p consecratedBread \<longrightarrow> admittedToPriestlyUse p"
    "\<not> admittedToPriestlyUse layperson"
  shows "\<not> permittedUse layperson consecratedBread"
  using assms by blast

lemma the_poor_can_receive_the_benefit_of_a_proper_offering_through_a_ministers_distribution:
  fixes administers receivesSupport :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and minister beneficiary :: "'p"
    and gift :: "'g"
  assumes "administers minister gift"
    "receivesSupport beneficiary gift"
    "minister \<noteq> beneficiary"
  shows "\<exists> p q g. administers p g \<and> receivesSupport q g \<and> p \<noteq> q"
  using assms by (rule entrusted_offerings_can_be_administered_for_the_poor)

lemma receipt_by_a_monk_can_be_grounded_in_need_or_in_an_office_connected_with_the_parish:
  fixes poorRecipient altarMinister parishRector mayReceive :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. poorRecipient p \<longrightarrow> mayReceive p"
    "\<forall> p. altarMinister p \<longrightarrow> mayReceive p"
    "\<forall> p. parishRector p \<longrightarrow> mayReceive p"
  shows "\<forall> p. (poorRecipient p \<or> altarMinister p \<or> parishRector p) \<longrightarrow> mayReceive p"
  using assms by blast

lemma permitted_transfer_of_unconsecrated_goods_does_not_extend_the_permission_to_consecrated_vessels:
  fixes offered consecrated permittedLayUse :: "'g \<Rightarrow> bool"
    and vessel bread :: "'g"
  assumes "offered vessel \<and> offered bread"
    "consecrated vessel"
    "\<forall> g. consecrated g \<longrightarrow> \<not> permittedLayUse g"
    "permittedLayUse bread"
  shows "(\<exists> g. offered g \<and> permittedLayUse g) \<and> (\<exists> g. offered g \<and> \<not> permittedLayUse g)"
  using assms by blast

end
