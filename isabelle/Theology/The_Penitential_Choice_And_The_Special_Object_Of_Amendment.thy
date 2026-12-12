theory The_Penitential_Choice_And_The_Special_Object_Of_Amendment
  imports Moral_Habit_Distinctions Shame_And_Reproach One_Regeneration_And_Repeated_Healing
begin

lemma classification_among_the_sacraments_would_exclude_every_virtue_if_the_other_sacraments_supplied_an_exhaustive_analogy:
  fixes penance baptism :: "'x"
    and sacramental virtue :: "'x \<Rightarrow> bool"
  assumes "sacramental penance \<and> sacramental baptism"
    "\<not> virtue baptism"
    "\<forall> x y. sacramental x \<longrightarrow> sacramental y \<longrightarrow> \<not> virtue x \<longrightarrow> \<not> virtue y"
  shows "\<not> virtue penance"
  using assms by blast

lemma penance_provides_a_virtuous_inner_act_and_an_outward_sign_where_baptism_itself_is_sacramental_without_being_a_virtue:
  fixes inward outward baptism :: "'a"
    and virtue sacramental saves justifies asMatter :: "'a \<Rightarrow> bool"
  assumes "virtue inward"
    "sacramental outward"
    "sacramental baptism \<and> \<not> virtue baptism"
    "\<forall> x. (x = inward \<or> x = outward) \<longrightarrow> saves x \<and> justifies x"
    "asMatter outward"
  shows "(virtue inward \<and> saves inward \<and> justifies inward) \<and> (asMatter outward \<and> sacramental outward) \<and> \<not> (\<forall> x. sacramental x \<longrightarrow> virtue x)"
proof -
  note h = a_virtuous_inward_act_and_an_outward_sacramental_sign_can_share_a_saving_end_in_distinct_respects[where inward=inward and outward=outward and baptism=baptism and virtue=virtue and sacramental=sacramental and saves=saves and justifies=justifies, OF assms(1-4)]
  from h assms(5) show ?thesis by blast
qed

lemma the_exclusion_of_shame_from_perfected_virtue_supplies_a_comparison_that_still_needs_a_premise_applying_to_penitential_sorrow:
  fixes shame sorrow :: "'a"
    and laudable unsettled perfected bodilyPassion :: "'a \<Rightarrow> bool"
  assumes "laudable shame"
    "unsettled shame"
    "\<forall> a. perfected a \<longrightarrow> \<not> unsettled a"
    "bodilyPassion sorrow"
    "\<forall> a. bodilyPassion a \<longrightarrow> \<not> perfected a"
  shows "(\<exists> a. laudable a \<and> \<not> perfected a) \<and> \<not> perfected sorrow"
proof -
  have h: "\<exists>a. laudable a \<and> \<not> perfected a" by (rule a_praiseworthy_fear_need_not_be_a_perfected_virtue[where praiseworthy=laudable and presupposesUnsettledDisposition=unsettled and perfectedVirtue=perfected and shame=shame, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

lemma a_past_wrong_can_be_the_object_of_right_choice_in_someone_who_now_possesses_virtue:
  fixes convert :: "'p"
    and previouslyWrong nowWrong nowVirtuous mayRepent :: "'p \<Rightarrow> bool"
  assumes "previouslyWrong convert"
    "nowVirtuous convert"
    "\<forall> p. nowVirtuous p \<longrightarrow> \<not> nowWrong p"
    "\<forall> p. previouslyWrong p \<longrightarrow> nowVirtuous p \<longrightarrow> mayRepent p"
  shows "(mayRepent convert \<and> nowVirtuous convert) \<and> \<not> nowWrong convert"
  using assms by blast

lemma regret_would_be_futile_if_its_chosen_end_were_to_make_a_past_occurrence_never_have_happened:
  fixes regret :: "'a"
    and aimsToUndoPast impossibleAim foolish :: "'a \<Rightarrow> bool"
  assumes "aimsToUndoPast regret"
    "\<forall> a. aimsToUndoPast a \<longrightarrow> impossibleAim a"
    "\<forall> a. impossibleAim a \<longrightarrow> foolish a"
  shows "foolish regret"
  using assms by blast

lemma reparation_can_address_an_outstanding_liability_even_while_the_offense_remains_a_fact_about_the_past:
  fixes later :: "'t"
    and deedOccurred liabilityRemoved liabilityOutstanding :: "'t \<Rightarrow> bool"
  assumes "deedOccurred later"
    "liabilityRemoved later"
    "\<forall> t. liabilityRemoved t \<longrightarrow> \<not> liabilityOutstanding t"
  shows "(deedOccurred later \<and> \<not> liabilityOutstanding later) \<and> \<not> (\<forall> t. deedOccurred t \<longrightarrow> liabilityOutstanding t)"
  using assms by blast

lemma the_divine_precept_in_matthew_supports_classing_penance_among_acts_that_the_lawgiver_directs_to_virtue:
  fixes repent :: "'a"
    and commanded directsToVirtue virtuousAct :: "'a \<Rightarrow> bool"
  assumes "commanded repent"
    "\<forall> a. commanded a \<longrightarrow> directsToVirtue a"
    "\<forall> a. directsToVirtue a \<longrightarrow> virtuousAct a"
  shows "virtuousAct repent"
  using assms by blast

lemma sorrow_measured_by_reason_and_chosen_for_amendment_is_a_virtuous_act_distinguishable_from_a_mere_bodily_passion:
  fixes choice passion :: "'a"
    and mourns aimsAmend reasonable virtuous bodily :: "'a \<Rightarrow> bool"
  assumes "mourns choice"
    "aimsAmend choice"
    "\<forall> a. mourns a \<longrightarrow> aimsAmend a \<longrightarrow> reasonable a"
    "\<forall> a. reasonable a \<longrightarrow> virtuous a"
    "bodily passion \<and> \<not> aimsAmend passion"
  shows "virtuous choice \<and> \<not> (\<forall> a. bodily a \<longrightarrow> aimsAmend a)"
proof -
  have h: "virtuous choice" by (rule sorrow_for_a_past_act_can_be_voluntarily_ordered_to_its_amendment[where actOfPenance=choice and sorrowsForFault=mourns and intendsAmendment=aimsAmend and conformsToReason=reasonable and virtuousAct=virtuous, OF assms(1-4)])
  from h assms(5) show ?thesis by blast
qed

lemma the_symmetry_between_joy_at_good_and_sorrow_at_evil_would_suffice_if_the_act_of_penance_were_exhausted_by_displeasure:
  fixes repentance :: "'a"
    and fromCharity simpleAffection requiresSpecialVirtue :: "'a \<Rightarrow> bool"
  assumes "fromCharity repentance"
    "\<forall> a. fromCharity a \<longrightarrow> simpleAffection a"
    "\<forall> a. simpleAffection a \<longrightarrow> \<not> requiresSpecialVirtue a"
  shows "\<not> requiresSpecialVirtue repentance"
  using assms by blast

lemma charity_can_command_a_reparative_act_whose_immediate_principle_is_a_distinct_virtue:
  fixes amendment joy :: "'a"
    and repairs elicitedByCharity commandedByCharity fromSpecialVirtue :: "'a \<Rightarrow> bool"
  assumes "repairs amendment"
    "\<forall> a. repairs a \<longrightarrow> commandedByCharity a \<and> fromSpecialVirtue a"
    "elicitedByCharity joy \<and> \<not> fromSpecialVirtue joy"
  shows "(commandedByCharity amendment \<and> fromSpecialVirtue amendment) \<and> \<not> (\<forall> a. elicitedByCharity a \<longrightarrow> fromSpecialVirtue a)"
  using assms by blast

lemma the_generality_of_the_faults_admitting_repentance_would_exclude_specificity_only_if_material_extension_determined_every_formal_distinction:
  fixes penance :: "'h"
    and specialHabit limitedMaterial allKinds :: "'h \<Rightarrow> bool"
  assumes "allKinds penance"
    "\<forall> h. allKinds h \<longrightarrow> \<not> limitedMaterial h"
    "\<forall> h. specialHabit h \<longrightarrow> limitedMaterial h"
  shows "\<not> specialHabit penance"
  using assms by blast

lemma the_same_range_of_offenses_can_be_considered_under_distinct_formal_aspects:
  fixes penance other :: "'h"
    and rangeOf :: "'h \<Rightarrow> 'r"
    and aspect :: "'h \<Rightarrow> 'o"
  assumes "rangeOf penance = rangeOf other"
    "aspect penance \<noteq> aspect other"
  shows "\<not> (\<forall> h k. rangeOf h = rangeOf k \<longrightarrow> aspect h = aspect k)"
  using assms by blast

lemma identifying_effective_removal_with_formal_contrariety_would_make_penance_the_opposite_of_every_vice:
  fixes removes contrary :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. removes v"
    "\<forall> v. removes v \<longrightarrow> contrary v"
  shows "\<forall> v. contrary v"
  using assms by blast

lemma a_special_virtue_can_contribute_to_remission_of_a_fault_whose_opposite_habit_is_a_different_virtue:
  fixes fault :: "'v"
    and remissible cooperatesInRemoval formallyOpposed :: "'v \<Rightarrow> bool"
  assumes "remissible fault"
    "\<forall> v. remissible v \<longrightarrow> cooperatesInRemoval v"
    "\<not> formallyOpposed fault"
  shows "cooperatesInRemoval fault \<and> \<not> (\<forall> v. cooperatesInRemoval v \<longrightarrow> formallyOpposed v)"
  using assms by blast

lemma a_precept_specifically_directed_to_amendment_supplies_the_counterauthoritys_reason_to_distinguish_the_corresponding_act:
  fixes amend :: "'a"
    and expresslyRequired speciallySpecified distinctAct :: "'a \<Rightarrow> bool"
  assumes "expresslyRequired amend"
    "speciallySpecified amend"
    "\<forall> a. expresslyRequired a \<longrightarrow> speciallySpecified a \<longrightarrow> distinctAct a"
  shows "distinctAct amend"
  using assms by blast

lemma the_inherited_rule_for_distinguishing_habits_by_their_formal_objects_applies_to_the_work_of_amending_an_offense_against_god:
  fixes penance other :: "'h"
    and species :: "'h \<Rightarrow> 's"
    and characteristic :: "'s \<Rightarrow> 'o"
    and objectOf :: "'h \<Rightarrow> 'o"
    and rangeOf :: "'h \<Rightarrow> 'r"
  assumes "\<forall> x. objectOf x = characteristic (species x)"
    "objectOf penance \<noteq> objectOf other"
    "rangeOf penance = rangeOf other"
  shows "species penance \<noteq> species other \<and> \<not> (\<forall> h k. rangeOf h = rangeOf k \<longrightarrow> species h = species k)"
proof -
  have h: "species penance \<noteq> species other" by (rule formal_object_distinguishes_habits[where species=species and characteristic=characteristic and object=objectOf and h=penance and k=other, OF assms(1,2)])
  from h assms(3) show ?thesis by blast
qed

end
