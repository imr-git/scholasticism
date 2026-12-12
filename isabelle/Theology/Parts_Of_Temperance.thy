theory Parts_Of_Temperance
  imports Failures_Of_Temperance
begin

datatype temperate_part = Shame_At_Base_Acts | Love_Of_Moral_Beauty | Abstinence_Of_Food |
  Sobriety_Of_Drink | Chastity_Of_Act | Modest_Purity | Continence_Of_Will |
  Humility_Of_Hope | Clemency_Of_Anger | Modesty_Of_Conduct

datatype temperate_relation_kind = Temperate_Condition | Temperate_Species | Temperate_Ally

fun temperate_relation :: "temperate_part \<Rightarrow> temperate_relation_kind" where
  "temperate_relation Shame_At_Base_Acts = Temperate_Condition"
| "temperate_relation Love_Of_Moral_Beauty = Temperate_Condition"
| "temperate_relation Abstinence_Of_Food = Temperate_Species"
| "temperate_relation Sobriety_Of_Drink = Temperate_Species"
| "temperate_relation Chastity_Of_Act = Temperate_Species"
| "temperate_relation Modest_Purity = Temperate_Species"
| "temperate_relation _ = Temperate_Ally"

lemma condition_species_and_allied_virtue_are_three_witnessed_relations_to_temperance:
  "\<forall>r :: temperate_relation_kind. \<exists>p. temperate_relation p = r"
proof
  fix r :: temperate_relation_kind
  show "\<exists>p. temperate_relation p = r"
  proof (cases r)
    case Temperate_Condition
    then show ?thesis by (intro exI[where x=Love_Of_Moral_Beauty]) simp
  next
    case Temperate_Species
    then show ?thesis by (intro exI[where x=Sobriety_Of_Drink]) simp
  next
    case Temperate_Ally
    then show ?thesis by (intro exI[where x=Humility_Of_Hope]) simp
  qed
qed

lemma restricting_every_part_to_perfect_virtue_would_exclude_continence:
  fixes perfectVirtue partOfTemperance :: "'v \<Rightarrow> bool"
    and continence :: "'v"
  assumes "\<not> perfectVirtue continence"
    "\<forall> v. partOfTemperance v \<longrightarrow> perfectVirtue v"
  shows "\<not> partOfTemperance continence"
  using assms by blast

lemma requiring_identical_matter_would_exclude_clemency:
  fixes tactileMatter partOfTemperance :: "'v \<Rightarrow> bool"
    and clemency :: "'v"
  assumes "\<not> tactileMatter clemency"
    "\<forall> v. partOfTemperance v \<longrightarrow> tactileMatter v"
  shows "\<not> partOfTemperance clemency"
  using assms by blast

lemma classification_by_exterior_action_alone_would_assign_modesty_to_justice:
  fixes regulatesExterior belongsToJustice :: "'v \<Rightarrow> bool"
    and modesty :: "'v"
  assumes "regulatesExterior modesty"
    "\<forall> v. regulatesExterior v \<longrightarrow> belongsToJustice v"
  shows "belongsToJustice modesty"
  using assms by blast

lemma the_longer_lists_contain_names_absent_from_ciceros_shorter_enumeration:
  fixes macrobian ciceronian :: "'n \<Rightarrow> bool"
    and sobriety :: "'n"
  assumes "macrobian sobriety"
    "\<not> ciceronian sobriety"
  shows "\<not> (\<forall> n. macrobian n \<longrightarrow> ciceronian n)"
  using assms by blast

lemma continence_can_share_temperances_work_without_its_full_perfection:
  fixes restrainsWill hasFullyOrderedAppetite allied :: "'v \<Rightarrow> bool"
    and continence :: "'v"
  assumes "restrainsWill continence"
    "\<not> hasFullyOrderedAppetite continence"
    "\<forall> v. restrainsWill v \<longrightarrow> allied v"
  shows "\<exists> v. allied v \<and> \<not> hasFullyOrderedAppetite v"
  using assms by blast

lemma clemency_shares_a_mode_of_restraint_without_sharing_tactile_matter:
  fixes restrainingMode tactileMatter allied :: "'v \<Rightarrow> bool"
    and clemency :: "'v"
  assumes "restrainingMode clemency"
    "\<not> tactileMatter clemency"
    "\<forall> v. restrainingMode v \<longrightarrow> allied v"
  shows "\<exists> v. allied v \<and> \<not> tactileMatter v"
  using assms by blast

lemma an_exterior_act_can_be_considered_in_respect_of_measure_or_of_debt:
  fixes exterior displaysModesty rendersStrictDebt :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "exterior gesture"
    "displaysModesty gesture"
    "\<not> rendersStrictDebt gesture"
  shows "\<exists> a. exterior a \<and> displaysModesty a \<and> \<not> rendersStrictDebt a"
  using assms by blast

lemma the_shorter_list_can_group_different_modifications_under_modesty:
  fixes groupedUnder :: "'n \<Rightarrow> 'c"
    and dress restraint :: "'n"
    and modesty :: "'c"
  assumes "groupedUnder dress = modesty"
    "groupedUnder restraint = modesty"
    "dress \<noteq> restraint"
  shows "\<not> (\<forall> x y. groupedUnder x = groupedUnder y \<longrightarrow> x = y)"
  using assms by metis

end
