theory Precepts_Of_Temperance
  imports Dress_And_Intention
begin

lemma an_offense_against_a_marital_bond_has_a_direct_relation_to_neighbor_love:
  fixes violatesMaritalBond injuresNeighbor directlyConcernsCharity :: "'a \<Rightarrow> bool"
    and adultery :: "'a"
  assumes "violatesMaritalBond adultery"
    "\<forall> a. violatesMaritalBond a \<longrightarrow> injuresNeighbor a"
    "\<forall> a. injuresNeighbor a \<longrightarrow> directlyConcernsCharity a"
  shows "directlyConcernsCharity adultery"
  using assms by blast

lemma a_precept_about_an_effect_can_indirectly_concern_an_inner_vice:
  fixes leadsTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and prohibited :: "'e \<Rightarrow> bool"
    and indirectlyCovered :: "'a \<Rightarrow> bool"
    and vice :: "'a"
    and dishonor :: "'e"
  assumes "leadsTo vice dishonor"
    "prohibited dishonor"
    "\<forall> a e. leadsTo a e \<longrightarrow> prohibited e \<longrightarrow> indirectlyCovered a"
  shows "indirectlyCovered vice"
  using assms by blast

end
