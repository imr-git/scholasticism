theory Inviting_The_Poor_And_Standing_Firm_In_The_Eighth_Beatitude
  imports The_Child_Called_Happy_And_The_Hearers_On_The_Plain
begin

datatype early_blessing = PovertyBlessing | MeeknessBlessing | MourningBlessing | HungerForJustice | ShowingMercy

fun material_gift :: "early_blessing \<Rightarrow> gift_kind" where
  "material_gift PovertyBlessing = FearGift"
| "material_gift MeeknessBlessing = FortitudeGift"
| "material_gift MourningBlessing = FearGift"
| "material_gift HungerForJustice = PietyGift"
| "material_gift ShowingMercy = PietyGift"

fun motive_gift :: "early_blessing \<Rightarrow> gift_kind" where
  "motive_gift PovertyBlessing = FearGift"
| "motive_gift MeeknessBlessing = PietyGift"
| "motive_gift MourningBlessing = KnowledgeGift"
| "motive_gift HungerForJustice = FortitudeGift"
| "motive_gift ShowingMercy = CounselGift"

lemma the_effects_of_active_life_can_be_merits_while_the_contemplation_they_prepare_is_a_reward:
  fixes inward just pure peace prepared :: "'p \<Rightarrow> bool" and merit reward named :: "'a \<Rightarrow> bool"
  assumes act: "inward p \<and> just p" and clean: "\<forall>x. inward x \<longrightarrow> pure x" and pacifies: "\<forall>x. just x \<longrightarrow> peace x" and disposes: "\<forall>x. pure x \<longrightarrow> peace x \<longrightarrow> prepared x"
    and promised: "reward vision" and incl: "\<And>a. reward a \<Longrightarrow> named a" and finalAct: "\<not> merit vision"
  shows "prepared p \<and> (named vision \<and> \<not> merit vision) \<and> \<not> (\<forall>a. named a \<longrightarrow> merit a)"
  using purity_and_peace_prepare_for_contemplation[where inwardOrder=inward and outwardJustice=just and pure=pure and peaceful=peace and prepared=prepared and a=p] assms by blast

lemma a_directive_gift_can_be_present_through_the_work_it_directs:
  fixes listed :: "'a \<Rightarrow> bool" and orders :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "orders counsel mercy" "listed mercy" "\<not> listed counsel"
  shows "(\<exists>work. listed work \<and> orders counsel work) \<and> counsel \<noteq> mercy \<and> \<not> (\<forall>a b. orders a b \<longrightarrow> listed b \<longrightarrow> listed a)" using assms by blast

lemma ranking_the_first_five_by_material_execution_and_by_principal_motive_changes_four_attributions:
  shows "material_gift b = motive_gift b \<longleftrightarrow> b = PovertyBlessing" by (cases b; simp)

lemma three_scriptural_reductions_do_not_by_themselves_establish_an_exhaustive_classification:
  shows "\<exists>(classified :: nat \<Rightarrow> bool). classified 0 \<and> classified 1 \<and> classified 2 \<and> \<not> (\<forall>n. classified n)"
  by (rule exI[where x="\<lambda>n. n < 3"], auto)

lemma the_eighth_beatitude_tests_firmness_in_the_earlier_goods_under_persecution:
  fixes earlier :: "'b \<Rightarrow> bool" and trial :: "'t \<Rightarrow> bool" and keeps :: "'b \<Rightarrow> 't \<Rightarrow> bool"
  assumes "firm \<Longrightarrow> \<forall>b t. earlier b \<longrightarrow> trial t \<longrightarrow> keeps b t" "earlier b" "trial t"
  shows "(firm \<longrightarrow> keeps b t) \<and> (\<not> keeps b t \<longrightarrow> \<not> firm)" using assms by blast

lemma the_need_of_an_unconnected_guest_can_be_sufficient_for_an_invitation:
  fixes need related repays invite :: "'p \<Rightarrow> bool"
  assumes "need guest" "\<not> related guest" "\<not> repays guest" "\<And>x. need x \<Longrightarrow> invite x"
  shows "(invite guest \<and> \<not> related guest \<and> \<not> repays guest) \<and> \<not> (\<forall>x. invite x \<longrightarrow> related x \<or> repays x)" using assms by blast

lemma lukes_four_blessings_can_displace_four_temporal_tests_even_in_a_mixed_audience:
  fixes present addressed disciple :: "'p \<Rightarrow> bool" and required :: "nat \<Rightarrow> bool"
  assumes direct: "addressed learner \<and> disciple learner" and hears: "\<And>p. addressed p \<Longrightarrow> present p" and crowd: "present other \<and> \<not> disciple other"
    and reversal: "\<And>i. i < 4 \<Longrightarrow> \<not> required i"
  shows "(\<exists>x. present x \<and> disciple x) \<and> (\<exists>x. present x \<and> \<not> disciple x) \<and> \<not> (\<exists>i<4. required i)"
  using luke_can_address_disciples_in_the_presence_of_a_crowd[where present=present and addressed=addressed and disciple=disciple and hearer=learner and bystander=other] assms by blast

lemma conditional_renunciation_of_pleasure_does_not_make_every_use_of_pleasure_an_obstacle:
  fixes necessary renounce allowed :: "'c \<Rightarrow> bool"
  assumes "necessary grave" "\<And>s. necessary s \<Longrightarrow> renounce s" "allowed ordinary \<and> \<not> renounce ordinary"
  shows "(renounce grave \<and> allowed ordinary) \<and> ordinary \<noteq> grave \<and> \<not> (\<forall>s. renounce s)" using assms by blast
lemma humility_can_satisfy_the_reading_about_honors_without_an_inference_to_material_destitution:
  fixes humble disdainsHonor poorSpirit ownsGoods :: "'p \<Rightarrow> bool"
  assumes "humble p" "ownsGoods p" "\<And>x. humble x \<Longrightarrow> disdainsHonor x" "\<And>x. disdainsHonor x \<Longrightarrow> poorSpirit x"
  shows "(poorSpirit p \<and> ownsGoods p) \<and> \<not> (\<forall>x. poorSpirit x \<longrightarrow> \<not> ownsGoods x)" using assms by blast

end
