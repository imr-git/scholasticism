theory Free_Service_Attached_Goods_And_The_Titles_Of_Transfer_Disputed
  imports The_Price_Of_Grace_And_The_Support_Of_A_Minister_Disputed
begin

lemma a_gift_recorded_in_a_prophetic_narrative_is_evidence_of_purchase_only_if_it_was_a_price:
  fixes offeredToProphet priceForProphecy :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "offeredToProphet gift"
    "\<forall> g. offeredToProphet g \<longrightarrow> priceForProphecy g"
  shows "priceForProphecy gift"
  using assms by blast

lemma provision_for_a_preacher_is_enough_to_show_temporal_support_can_accompany_a_spiritual_act:
  fixes preaches isSupported :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "preaches minister"
    "\<forall> p. preaches p \<longrightarrow> isSupported p"
  shows "\<exists> p. preaches p \<and> isSupported p"
  using assms by blast

lemma the_analogy_with_a_paid_teacher_requires_the_same_title_for_the_use_of_spiritual_office:
  fixes payableLabor :: "'a \<Rightarrow> bool"
    and teaching exerciseOfOffice :: "'a"
  assumes "payableLabor teaching"
    "payableLabor teaching \<longrightarrow> payableLabor exerciseOfOffice"
  shows "payableLabor exerciseOfOffice"
  using assms by blast

lemma a_monetary_contribution_at_monastic_entry_is_a_price_only_if_obtaining_entry_is_its_ground:
  fixes accompaniesEntry purchasesEntry :: "'t \<Rightarrow> bool"
    and fundsForFood :: "'t"
  assumes "accompaniesEntry fundsForFood"
    "\<not> purchasesEntry fundsForFood"
  shows "\<not> (\<forall> t. accompaniesEntry t \<longrightarrow> purchasesEntry t)"
  using assms by blast

lemma the_canonical_prohibition_applies_to_what_is_given_from_invisible_grace:
  fixes proceedsFromGrace saleForProfitAllowed :: "'a \<Rightarrow> bool"
    and spiritualService :: "'a"
  assumes "proceedsFromGrace spiritualService"
    "\<forall> a. proceedsFromGrace a \<longrightarrow> \<not> saleForProfitAllowed a"
  shows "\<not> saleForProfitAllowed spiritualService"
  using assms by blast

lemma jeromes_interpretation_of_the_prophetic_gifts_assigns_them_a_maintenance_title:
  fixes ground :: "'t \<Rightarrow> 'g"
    and support price :: "'g"
    and offering :: "'t"
  assumes "ground offering = support"
    "support \<noteq> price"
  shows "ground offering \<noteq> price"
  using assms by blast

lemma promising_a_funeral_office_to_donors_and_withholding_it_from_all_nondonors_are_different_rules:
  fixes gives receives :: "'p \<Rightarrow> bool"
    and giftless :: "'p"
  assumes "\<forall> p. gives p \<longrightarrow> receives p"
    "\<not> gives giftless"
    "receives giftless"
  shows "(\<forall> p. gives p \<longrightarrow> receives p) \<and> \<not> (\<forall> p. receives p \<longrightarrow> gives p)"
  using assms by blast

lemma remunerating_a_teachers_labor_and_charging_again_for_a_service_already_owed_have_different_titles:
  fixes owedUnderOffice mayChargeAsNewLabor :: "'a \<Rightarrow> bool"
    and allottedLesson :: "'a"
  assumes "owedUnderOffice allottedLesson"
    "\<forall> a. mayChargeAsNewLabor a \<longrightarrow> \<not> owedUnderOffice a"
  shows "\<not> mayChargeAsNewLabor allottedLesson"
  using assms by blast

lemma free_admission_to_a_poor_monastery_can_be_distinguished_from_support_for_the_new_members_food:
  fixes supportsFood bargainForEntry :: "'t \<Rightarrow> bool"
    and contribution :: "'t"
  assumes "supportsFood contribution"
    "\<not> bargainForEntry contribution"
  shows "\<not> (\<forall> t. supportsFood t \<longrightarrow> bargainForEntry t)"
  using assms by blast

lemma an_indiscriminate_ban_on_selling_anything_ordered_to_a_spiritual_end_would_exclude_every_temporal_sale:
  fixes temporal orderedToSpiritual saleAllowed :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. temporal g \<longrightarrow> orderedToSpiritual g"
    "\<forall> g. orderedToSpiritual g \<longrightarrow> \<not> saleAllowed g"
  shows "\<forall> g. temporal g \<longrightarrow> \<not> saleAllowed g"
  using assms by blast

lemma ambroses_case_of_a_vessel_in_a_work_of_mercy_questions_the_scope_of_the_ban:
  fixes connectedWithWorship saleUnderSomeDescription :: "'g \<Rightarrow> bool"
    and vessel :: "'g"
  assumes "connectedWithWorship vessel"
    "saleUnderSomeDescription vessel"
  shows "\<not> (\<forall> g. connectedWithWorship g \<longrightarrow> \<not> saleUnderSomeDescription g)"
  using assms by blast

lemma abrahams_purchase_of_land_for_burial_does_not_alone_show_that_a_sacred_right_was_purchased:
  fixes forBurial purchaseOfSacredRight :: "'t \<Rightarrow> bool"
    and field :: "'t"
  assumes "forBurial field"
    "\<not> purchaseOfSacredRight field"
  shows "\<not> (\<forall> t. forBurial t \<longrightarrow> purchaseOfSacredRight t)"
  using assms by blast

lemma paschals_rule_of_inseparability_applies_when_the_attachment_cannot_be_transferred_apart_from_the_office:
  fixes transfersBenefit subjectsOffice :: "'t \<Rightarrow> bool"
    and transaction :: "'t"
  assumes "transfersBenefit transaction"
    "\<forall> t. transfersBenefit t \<longrightarrow> subjectsOffice t"
  shows "\<not> (transfersBenefit transaction \<and> \<not> subjectsOffice transaction)"
  using assms by blast

lemma a_temporal_good_and_its_order_to_a_spiritual_end_need_not_be_sold_under_the_same_description:
  fixes saleAllowed :: "'d \<Rightarrow> bool"
    and temporal spiritualRelation :: "'d"
  assumes "saleAllowed temporal"
    "\<not> saleAllowed spiritualRelation"
  shows "temporal \<noteq> spiritualRelation"
  using assms by blast

lemma continuity_of_the_material_does_not_by_itself_carry_the_consecration_of_a_vessel:
  fixes material :: "'v \<Rightarrow> 'm"
    and alreadyConsecrated :: "'v \<Rightarrow> bool"
    and prior newVessel :: "'v"
  assumes "material prior = material newVessel"
    "alreadyConsecrated prior"
    "\<not> alreadyConsecrated newVessel"
  shows "\<not> (\<forall> a c. material a = material c \<longrightarrow> (alreadyConsecrated a \<longleftrightarrow> alreadyConsecrated c))"
  using assms by blast

lemma a_lay_recipient_of_tithe_proceeds_need_not_acquire_the_spiritual_right_to_tithes:
  fixes grantedProceeds canReceive hasTitheTitle :: "'p \<Rightarrow> bool"
    and beneficiary :: "'p"
  assumes "grantedProceeds beneficiary"
    "\<forall> p. grantedProceeds p \<longrightarrow> canReceive p"
    "\<not> hasTitheTitle beneficiary"
  shows "\<not> (\<forall> p. canReceive p \<longrightarrow> hasTitheTitle p)"

proof -
  have recipient: "\<exists>p. canReceive p \<and> \<not> hasTitheTitle p"
    by (rule a_delegated_collection_or_transfer_of_proceeds_need_not_transfer_the_underlying_spiritual_title[where grantedProceeds=grantedProceeds and beneficiary=beneficiary]) (use assms in auto)+
  then show ?thesis by blast
qed

end
