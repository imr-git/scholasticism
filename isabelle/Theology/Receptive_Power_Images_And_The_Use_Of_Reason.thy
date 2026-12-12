theory Receptive_Power_Images_And_The_Use_Of_Reason
  imports Infused_And_Acquired_Knowledge
begin

lemma restricting_all_receptive_capacity_to_the_natural_agent_would_exclude_supernatural_infused_objects:
  fixes infused receptive natural :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. infused x \<longrightarrow> receptive x"
    "\<forall> x. receptive x \<longrightarrow> natural x"
  shows "\<forall> x. \<not> natural x \<longrightarrow> \<not> infused x"
  using assms by blast

lemma the_natural_agent_limits_a_natural_order_of_reception_while_leaving_a_revealed_object_open_to_another_agent:
  fixes mystery :: "'o"
    and natural revealed known :: "'o \<Rightarrow> bool"
    and impressed :: "'f \<Rightarrow> bool"
    and represents :: "'f \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "revealed mystery"
    "\<not> natural mystery"
    "\<forall> x. natural x \<or> revealed x \<longrightarrow> (\<exists> f. impressed f \<and> represents f x)"
    "\<forall> f x. impressed f \<longrightarrow> represents f x \<longrightarrow> known x"
  shows "(known mystery \<and> \<not> natural mystery) \<and> \<not> (\<forall> x. known x \<longrightarrow> natural x)"
proof -
  have h: "(\<forall>x. natural x \<longrightarrow> known x) \<and> (\<forall>x. revealed x \<longrightarrow> known x)"
    by (rule natural_and_revealed_objects_of_infused_knowledge[where impressed=impressed and represents=represents]) (use assms in blast)+
  from h assms(1,2) show ?thesis by blast
qed

lemma the_analogy_with_color_excludes_separate_substances_from_infused_knowledge_if_every_object_requires_an_image:
  fixes separate :: "'o"
    and imaged known :: "'o \<Rightarrow> bool"
  assumes "\<not> imaged separate"
    "\<forall> x. known x \<longrightarrow> imaged x"
  shows "\<not> known separate"
  using assms by blast

lemma the_wayfaring_and_blessed_conditions_can_coexist_in_christ_without_imposing_every_limit_of_ordinary_wayfarers:
  fixes christ :: "'s"
    and angel :: "'o"
    and wayfarer blessed :: "'s \<Rightarrow> bool"
    and separate :: "'o \<Rightarrow> bool"
    and knows :: "'s \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "wayfarer christ \<and> blessed christ"
    "separate angel"
    "\<forall> s x. blessed s \<longrightarrow> separate x \<longrightarrow> knows s x"
  shows "(wayfarer christ \<and> knows christ angel) \<and> \<not> (\<forall> s. wayfarer s \<longrightarrow> \<not> knows s angel)"
  using assms by blast

lemma excluding_particulars_from_intellectual_perfection_would_exclude_them_from_a_knowledge_having_only_that_end:
  fixes singular perfective infused :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. singular x \<longrightarrow> \<not> perfective x"
    "\<forall> x. infused x \<longrightarrow> perfective x"
  shows "\<forall> x. singular x \<longrightarrow> \<not> infused x"
  using assms by blast

lemma the_four_gifts_named_from_isaiah_cover_the_contemplative_and_practical_orders_on_their_assigned_ranges:
  fixes divine immaterial conclusion practicable known :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. divine x \<or> immaterial x \<or> conclusion x \<or> practicable x"
    "\<forall> x. divine x \<longrightarrow> known x"
    "\<forall> x. immaterial x \<longrightarrow> known x"
    "\<forall> x. conclusion x \<longrightarrow> known x"
    "\<forall> x. practicable x \<longrightarrow> known x"
  shows "\<forall> x. known x"
  using assms by blast

lemma the_transfer_from_visual_attention_to_color_requires_the_same_necessity_for_intellectual_attention_to_images:
  fixes visualColorRequired imageRequired canKnowWithoutImage :: "bool"
  assumes "visualColorRequired"
    "visualColorRequired \<longrightarrow> imageRequired"
    "imageRequired \<longrightarrow> \<not> canKnowWithoutImage"
  shows "\<not> canKnowWithoutImage"
  using assms by blast

lemma the_intelligible_form_remains_necessary_across_modes_although_one_mode_can_supply_it_without_a_phantasm:
  fixes blessedAct :: "'a"
    and understands hasForm usesImage :: "'a \<Rightarrow> bool"
  assumes "understands blessedAct"
    "\<forall> a. understands a \<longrightarrow> hasForm a"
    "\<not> usesImage blessedAct"
  shows "(hasForm blessedAct \<and> \<not> usesImage blessedAct) \<and> \<not> (\<forall> a. understands a \<longrightarrow> usesImage a)"
  using assms by blast

lemma philippians_supports_a_common_human_nature_while_the_objections_inference_requires_a_common_present_condition:
  fixes christ disciple :: "'p"
    and nature :: "'p \<Rightarrow> 'n"
    and needsImages :: "'p \<Rightarrow> bool"
  assumes "nature christ = nature disciple"
    "needsImages disciple"
    "\<forall> a b. nature a = nature b \<longrightarrow> needsImages b \<longrightarrow> needsImages a"
  shows "needsImages christ"
  using assms by blast

lemma a_blessed_state_already_present_in_one_human_subject_can_still_be_hoped_for_by_another_of_the_same_nature:
  fixes christ disciple :: "'p"
    and nature :: "'p \<Rightarrow> 'n"
    and enjoys hopes :: "'p \<Rightarrow> bool"
  assumes "nature christ = nature disciple"
    "enjoys christ"
    "hopes disciple \<and> \<not> enjoys disciple"
  shows "(nature christ = nature disciple \<and> hopes disciple) \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> enjoys p \<longrightarrow> enjoys q)"
  using assms by blast

lemma the_claim_that_sensation_would_be_idle_requires_every_use_of_sense_to_be_indispensable_for_intellection:
  fixes withoutImages sensesUseful necessaryToIntellect :: "bool"
  assumes "sensesUseful"
    "sensesUseful \<longrightarrow> necessaryToIntellect"
    "necessaryToIntellect \<longrightarrow> \<not> withoutImages"
  shows "\<not> withoutImages"
  using assms by blast

lemma a_known_separate_substance_supplies_a_witness_against_universal_dependence_on_images:
  fixes angel :: "'o"
    and known accessibleByImage :: "'o \<Rightarrow> bool"
  assumes "known angel"
    "\<not> accessibleByImage angel"
  shows "(\<exists> x. known x \<and> \<not> accessibleByImage x) \<and> \<not> (\<forall> x. known x \<longrightarrow> accessibleByImage x)"
  using assms by blast

lemma removing_deliberation_and_choice_excludes_all_reasoning_only_if_every_inference_has_that_deliberative_mode:
  fixes compares deliberates chooses :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. \<not> deliberates a \<and> \<not> chooses a"
    "\<forall> a. compares a \<longrightarrow> deliberates a \<or> chooses a"
  shows "\<forall> a. \<not> compares a"
  using assms by blast

lemma the_exclusion_of_doubtful_deliberation_leaves_the_use_of_a_settled_reason:
  fixes inference :: "'a"
    and usesReason uncertain deliberatesInDoubt :: "'a \<Rightarrow> bool"
  assumes "usesReason inference"
    "\<not> uncertain inference"
    "\<forall> a. deliberatesInDoubt a \<longrightarrow> uncertain a"
  shows "(usesReason inference \<and> \<not> deliberatesInDoubt inference) \<and> \<not> (\<forall> a. usesReason a \<longrightarrow> deliberatesInDoubt a)"
  using assms by blast

lemma all_objects_being_known_excludes_every_discourse_only_if_each_discourse_acquires_previously_unknown_knowledge:
  fixes known :: "'o \<Rightarrow> bool"
    and reasons :: "'a \<Rightarrow> bool"
  assumes "\<forall> x. known x"
    "\<forall> a. reasons a \<longrightarrow> (\<exists> x. \<not> known x)"
  shows "\<forall> a. \<not> reasons a"
  using assms by blast

lemma conformity_to_angels_transfers_the_absence_of_discourse_only_if_it_extends_to_the_natural_mode_of_thought:
  fixes christ angel :: "'p"
    and conforms :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and usesDiscourse :: "'p \<Rightarrow> bool"
  assumes "conforms christ angel"
    "\<not> usesDiscourse angel"
    "\<forall> p q. conforms p q \<longrightarrow> usesDiscourse p \<longrightarrow> usesDiscourse q"
  shows "\<not> usesDiscourse christ"
  using assms by blast

lemma conformity_in_the_gift_of_glory_can_coexist_with_different_natural_modes_of_intellectual_operation:
  fixes soul angel :: "'p"
    and gift :: "'p \<Rightarrow> 'g"
    and humanReason angelicIntuition usesDiscourse :: "'p \<Rightarrow> bool"
  assumes "gift soul = gift angel"
    "humanReason soul \<and> angelicIntuition angel"
    "\<forall> p. humanReason p \<longrightarrow> usesDiscourse p"
    "\<forall> p. angelicIntuition p \<longrightarrow> \<not> usesDiscourse p"
  shows "(gift soul = gift angel \<and> usesDiscourse soul) \<and> \<not> usesDiscourse angel"
  using assms by blast

lemma assuming_an_integral_rational_soul_supplies_a_power_for_its_proper_comparative_operation:
  fixes christ :: "'p"
    and rational :: "'p \<Rightarrow> bool"
    and capable :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and compares :: "'a \<Rightarrow> bool"
  assumes "rational christ"
    "\<forall> p. rational p \<longrightarrow> (\<exists> a. capable p a \<and> compares a)"
  shows "\<not> (\<forall> a. capable christ a \<longrightarrow> \<not> compares a)"
  using assms by blast

end
