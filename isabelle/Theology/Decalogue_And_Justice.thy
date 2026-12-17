theory Decalogue_And_Justice
  imports Filial_Piety_And_Beatitude
begin

datatype decalogue_creditor = Debt_To_God | Debt_To_Parent | Debt_To_Neighbor

definition table_of_debts :: "decalogue_creditor list" where
  "table_of_debts = [Debt_To_God, Debt_To_God, Debt_To_God, Debt_To_Parent, Debt_To_Neighbor,
    Debt_To_Neighbor, Debt_To_Neighbor, Debt_To_Neighbor, Debt_To_Neighbor, Debt_To_Neighbor]"
lemma the_ten_precepts_express_three_one_and_six_relations_of_debt:
  "(length (filter ((=) Debt_To_God) table_of_debts),
    length (filter ((=) Debt_To_Parent) table_of_debts),
    length (filter ((=) Debt_To_Neighbor) table_of_debts)) = (3, 1, 6)"
  by (simp add: table_of_debts_def)

lemma removing_false_worship_prepares_the_will_for_true_religion:
  fixes adheresToFalseGod obstructsTrueWorship formedInTrueWorship :: "'a \<Rightarrow> bool"
    and disposition :: "'a"
  assumes "adheresToFalseGod disposition"
    "\<forall> a. adheresToFalseGod a \<longrightarrow> obstructsTrueWorship a"
    "\<forall> a. formedInTrueWorship a \<longrightarrow> \<not> obstructsTrueWorship a"
  shows "\<not> formedInTrueWorship disposition"
  using assms by blast

lemma accepting_the_one_worshipped_precedes_honoring_that_one_duly:
  fixes presupposes precedesInInstruction :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and dueReverence rightRecipient :: "'a"
  assumes "presupposes dueReverence rightRecipient"
    "\<forall> a c. presupposes a c \<longrightarrow> precedesInInstruction c a"
  shows "precedesInInstruction rightRecipient dueReverence"
  using assms by blast

lemma the_sabbath_signifies_divine_rest_through_a_time_set_apart:
  fixes recallsRest setApart permitsLeisureForWorship :: "'d \<Rightarrow> bool"
    and seventh :: "'d"
  assumes "recallsRest seventh"
    "setApart seventh"
    "\<forall> d. setApart d \<longrightarrow> permitsLeisureForWorship d"
  shows "recallsRest seventh \<and> permitsLeisureForWorship seventh"
  using assms by blast

lemma the_parental_precept_connects_the_first_table_to_neighbor_love:
  fixes proximateOrigin neighbor specialDebt :: "'p \<Rightarrow> bool"
    and parent :: "'p"
  assumes "proximateOrigin parent"
    "neighbor parent"
    "\<forall> p. proximateOrigin p \<longrightarrow> specialDebt p"
  shows "\<exists> p. neighbor p \<and> specialDebt p"
  using assms by blast

lemma general_justice_extends_to_neighbors_without_a_special_family_tie:
  fixes neighbor relative owedOrdinaryJustice :: "'p \<Rightarrow> bool"
    and stranger :: "'p"
  assumes "neighbor stranger"
    "\<not> relative stranger"
    "\<forall> p. neighbor p \<longrightarrow> owedOrdinaryJustice p"
  shows "\<exists> p. owedOrdinaryJustice p \<and> \<not> relative p"
  using assms by blast

end
