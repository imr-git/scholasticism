theory Canons_Pauline_Lists_And_The_Formal_Ground_Of_Moral_Division_Disputed
  imports The_Four_Acts_Of_Practical_Reason_And_Isidores_Four_Aspects_Of_Speech_Disputed
begin

lemma material_variation_alone_cannot_establish_a_new_moral_species_if_the_formal_object_is_preserved:
  fixes object :: "'a \<Rightarrow> 'o"
    and kind :: "'a \<Rightarrow> 'k"
    and differs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "differs first second"
    "object first = object second"
    "\<forall> a b. object a = object b \<longrightarrow> kind a = kind b"
  shows "differs first second \<and> kind first = kind second"
  by (rule a_difference_in_circumstance_need_not_be_a_difference_in_moral_species[where formalObject=object and kind=kind and differentCircumstance=differs and first=first and second=second, OF assms])

lemma a_breach_of_justice_would_exclude_a_second_classification_only_under_a_disjointness_assumption:
  fixes wrongUnderChastity unjust :: "'a \<Rightarrow> bool"
    and double other :: "'a"
  assumes "wrongUnderChastity double \<and> unjust double"
    "wrongUnderChastity other \<and> \<not> unjust other"
  shows "(\<exists> a. wrongUnderChastity a \<and> unjust a) \<and> \<not> (\<forall> a. wrongUnderChastity a \<longrightarrow> unjust a)"
  by (rule accidentally_conjoined_species_can_diverge[where theft=wrongUnderChastity and adulterousPurpose=unjust and both=double and other=other, OF assms])

lemma the_objection_from_a_vow_compares_two_kinds_of_bond_whose_objects_remain_distinct:
  fixes bondTo :: "'a \<Rightarrow> 'x"
    and marriage vow :: "'a"
    and spouse god :: "'x"
  assumes "bondTo marriage = spouse"
    "bondTo vow = god"
    "spouse \<noteq> god"
  shows "bondTo marriage \<noteq> bondTo vow"
  using assms by metis

lemma a_wrong_circumstance_within_marriage_does_not_by_itself_require_an_additional_species_in_an_object_based_division:
  fixes object :: "'a \<Rightarrow> 'o"
    and kind :: "'a \<Rightarrow> 'k"
    and differs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "differs first second"
    "object first = object second"
    "\<forall> a b. object a = object b \<longrightarrow> kind a = kind b"
  shows "differs first second \<and> kind first = kind second"
  by (rule a_difference_in_circumstance_need_not_be_a_difference_in_moral_species[where formalObject=object and kind=kind and differentCircumstance=differs and first=first and second=second, OF assms])

lemma three_names_in_second_corinthians_do_not_automatically_denote_three_species_of_one_taxonomic_division:
  fixes listed specificKind :: "'w \<Rightarrow> bool"
    and lexeme :: "'w"
  assumes "listed lexeme"
    "\<not> specificKind lexeme"
  shows "\<not> (\<forall> w. listed w \<longrightarrow> specificKind w)"
  using assms by blast

lemma a_list_in_galatians_contradicts_a_genus_species_account_only_if_the_disputed_word_has_its_strict_sense_in_both:
  fixes broad narrow :: "'g \<Rightarrow> bool"
    and exampleCase :: "'g"
  assumes "broad exampleCase \<and> \<not> narrow exampleCase"
  shows "\<not> (\<forall> g. broad g \<longleftrightarrow> narrow g)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=broad and narrowPolitical=narrow and legislativeOffice=exampleCase, OF assms])

datatype medieval_lust_class = Simple_Fornication_Class | Adultery_Class | Incest_Class | Stuprum_Class | Raptus_Class | Against_Nature_Class
datatype claimed_moral_ground = Claimed_Generative_End | Claimed_Upbringing | Claimed_Kinship_Honor | Claimed_Marital_Bond | Claimed_Paternal_Authority
fun claimed_ground :: "medieval_lust_class \<Rightarrow> claimed_moral_ground" where
 "claimed_ground Simple_Fornication_Class = Claimed_Upbringing"
| "claimed_ground Adultery_Class = Claimed_Marital_Bond"
| "claimed_ground Incest_Class = Claimed_Kinship_Honor"
| "claimed_ground Stuprum_Class = Claimed_Paternal_Authority"
| "claimed_ground Raptus_Class = Claimed_Paternal_Authority"
| "claimed_ground Against_Nature_Class = Claimed_Generative_End"

lemma the_six_canonical_labels_have_five_principal_grounds_in_aquinass_explanation_with_a_further_distinction_in_the_guardianship_branch: "(\<forall>g. \<exists>c. claimed_ground c = g) \<and> Stuprum_Class \<noteq> Raptus_Class \<and> claimed_ground Stuprum_Class = claimed_ground Raptus_Class"
proof -
  have cover: "\<exists>c. claimed_ground c = g" for g
  proof (cases g)
    case Claimed_Generative_End then show ?thesis by (intro exI[where x=Against_Nature_Class]) simp
  next
    case Claimed_Upbringing then show ?thesis by (intro exI[where x=Simple_Fornication_Class]) simp
  next
    case Claimed_Kinship_Honor then show ?thesis by (intro exI[where x=Incest_Class]) simp
  next
    case Claimed_Marital_Bond then show ?thesis by (intro exI[where x=Adultery_Class]) simp
  next
    case Claimed_Paternal_Authority then show ?thesis by (intro exI[where x=Stuprum_Class]) simp
  qed
  show ?thesis using cover by simp
qed

lemma a_difference_of_matter_can_be_relevant_when_it_changes_the_formal_ground_of_the_moral_classification:
  fixes formalGround :: "'a \<Rightarrow> 'r"
    and kind :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "formalGround first \<noteq> formalGround second"
    "\<forall> a b. kind a = kind b \<longrightarrow> formalGround a = formalGround b"
  shows "kind first \<noteq> kind second"
  by (rule a_circumstance_can_supply_a_new_motive[where motive=formalGround and species=kind and early=first and delicate=second, OF assms])

lemma a_chosen_act_can_be_judged_under_chastity_and_the_additional_injustice_of_breaching_an_existing_marital_bond:
  fixes wrongUnderChastity unjust :: "'a \<Rightarrow> bool"
    and adultery other :: "'a"
  assumes "wrongUnderChastity adultery \<and> unjust adultery"
    "wrongUnderChastity other \<and> \<not> unjust other"
  shows "(\<exists> a. wrongUnderChastity a \<and> unjust a) \<and> \<not> (\<forall> a. wrongUnderChastity a \<longrightarrow> unjust a)"
  by (rule accidentally_conjoined_species_can_diverge[where theft=wrongUnderChastity and adulterousPurpose=unjust and both=adultery and other=other, OF assms])

lemma a_violation_of_a_religious_dedication_can_bear_a_second_description_as_sacrilege:
  fixes breach violatesDedication sacrilegious :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "breach act"
    "violatesDedication act"
    "\<forall> a. violatesDedication a \<longrightarrow> sacrilegious a"
  shows "\<exists> a. breach a \<and> sacrilegious a"
  by (rule violation_of_a_religious_dedication_can_add_a_sacrilegious_aspect[where breachOfChastity=breach and violatesDedication=violatesDedication and sacrilegious=sacrilegious and act=act, OF assms])

lemma where_the_formal_object_remains_fixed_a_change_of_other_circumstances_need_not_add_a_species:
  fixes object :: "'a \<Rightarrow> 'o"
    and kind :: "'a \<Rightarrow> 'k"
    and differs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "differs first second"
    "object first = object second"
    "\<forall> a b. object a = object b \<longrightarrow> kind a = kind b"
  shows "differs first second \<and> kind first = kind second"
  by (rule a_difference_in_circumstance_need_not_be_a_difference_in_moral_species[where formalObject=object and kind=kind and differentCircumstance=differs and first=first and second=second, OF assms])

lemma either_a_reduced_species_or_a_circumstantial_reading_can_explain_a_pauline_word_without_adding_an_independent_species:
  fixes coveredByExisting circumstantial newSpecies :: "'w \<Rightarrow> bool"
    and word :: "'w"
  assumes "coveredByExisting word \<or> circumstantial word"
    "\<forall> w. coveredByExisting w \<longrightarrow> \<not> newSpecies w"
    "\<forall> w. circumstantial w \<longrightarrow> \<not> newSpecies w"
  shows "\<not> newSpecies word"
  using assms by blast

lemma the_glosss_broad_sense_of_superfluity_preserves_a_distinction_between_the_pauline_word_and_the_strict_genus:
  fixes excess specific :: "'g \<Rightarrow> bool"
    and other :: "'g"
  assumes "excess other \<and> \<not> specific other"
  shows "\<not> (\<forall> g. excess g \<longleftrightarrow> specific g)"
  by (rule augustines_language_of_satiety_and_abundance_in_the_confessions_gives_a_broader_use_of_the_term[where broad=excess and principal=specific and plenty=other, OF assms])

end
