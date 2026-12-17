theory The_Melting_Heart_And_The_Absent_Beloved
  imports Moral_Love_Effects
begin

lemma the_absence_that_brings_languor_and_fervor_can_give_way_to_enjoyment_upon_possession:
  assumes "\<And>t. loves t" "\<not> has False" "has True"
    "\<And>t. loves t \<Longrightarrow> \<not> has t \<Longrightarrow> sorrow t \<and> longs t"
    "\<And>t. loves t \<Longrightarrow> has t \<Longrightarrow> enjoys t" "\<And>t. enjoys t \<Longrightarrow> has t"
  shows "(sorrow False \<and> longs False \<and> \<not> enjoys False) \<and> enjoys True \<and> \<not> (\<forall>t. loves t \<longrightarrow> enjoys t)"
  using assms by blast

lemma the_heart_can_become_receptive_without_the_subject_ceasing_to_be_intact:
  shows "\<exists>(receptive :: bool \<Rightarrow> bool) (intact :: bool \<Rightarrow> bool).
    \<not> receptive False \<and> receptive True \<and> (\<forall>t. intact t) \<and> \<not> (\<forall>t. receptive t \<longrightarrow> \<not> intact t)"
  by (rule exI[of _ "\<lambda>t::bool. t"], rule exI[of _ "\<lambda>_::bool. True"]) auto

lemma the_same_fervor_can_have_bodily_harm_only_on_the_occasion_with_excessive_alteration:
  assumes "\<And>t. fervent t" "\<not> excess False" "excess True" "\<And>t. hurtFromChange t \<longleftrightarrow> excess t"
  shows "(fervent False \<and> \<not> hurtFromChange False) \<and> (fervent True \<and> hurtFromChange True) \<and>
    \<not> (\<forall>t. fervent t \<longrightarrow> hurtFromChange t)"
  using assms by blast

lemma the_perfection_of_appetite_and_injury_to_an_organ_can_belong_to_the_same_act_of_loving:
  fixes loves fitting adapted improves harms organHurt :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes appropriate: "loves p good \<and> fitting p good" and unfit: "loves p bad \<and> \<not> fitting p bad"
    and receive: "\<forall>x y. loves x y \<longrightarrow> adapted x y" and better: "\<forall>x y. adapted x y \<longrightarrow> fitting x y \<longrightarrow> improves x y"
    and worse: "\<forall>x y. adapted x y \<longrightarrow> \<not> fitting x y \<longrightarrow> harms x y" and excess: "organHurt p good"
  shows "(improves p good \<and> organHurt p good) \<and> harms p bad \<and> good \<noteq> bad"
  using love_perfects_or_injures_by_its_object[where loves=loves and fitting=fitting and adapted=adapted
    and improves=improves and harms=harms and p=p and g=good and h=bad, OF appropriate unfit receive better worse]
    appropriate unfit excess by auto

lemma one_preservative_self_love_refutes_universal_harm_without_excluding_a_harmful_love:
  assumes "loved ownBeing" "preserved ownBeing" "loved sin \<and> harmed sin" "\<And>g. preserved g \<Longrightarrow> \<not> harmed g"
  shows "\<not> (\<forall>g. loved g \<longrightarrow> harmed g) \<and> (\<exists>g. loved g \<and> harmed g) \<and> ownBeing \<noteq> sin"
  using assms by blast

end
