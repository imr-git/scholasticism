theory Hot_Water_And_The_Fevered_Palate
  imports Moral_Delight
begin

lemma contemplation_and_nourishment_require_both_senses_of_human_nature:
  assumes "rational truth \<and> \<not> bodily truth" "bodily food \<and> \<not> rational food"
    "\<And>g. natural g \<longleftrightarrow> rational g \<or> bodily g"
  shows "natural truth \<and> natural food \<and> \<not> (\<forall>g. natural g \<longrightarrow> bodily g) \<and>
    \<not> (\<forall>g. natural g \<longrightarrow> rational g)"
  using assms by blast

lemma water_can_communicate_an_acquired_heat_without_heat_becoming_essential_to_water:
  shows "\<exists>(water::bool \<Rightarrow> bool) hot canWarm. (\<forall>t. water t) \<and>
    (\<forall>t. canWarm t \<longleftrightarrow> hot t) \<and> \<not> canWarm False \<and> canWarm True \<and> \<not> (\<forall>t. water t \<longrightarrow> hot t)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id]) auto

lemma one_taste_can_please_the_fevered_person_and_fail_to_please_the_healthy_person:
  assumes abnormal: "\<not> species taste" and fitsNow: "fits sick taste" and other: "\<not> fits healthy taste"
    and response: "\<And>p g. enjoys p g \<longleftrightarrow> fits p g"
  shows "enjoys sick taste \<and> \<not> enjoys healthy taste \<and> \<not> species taste \<and> sick \<noteq> healthy"
proof -
  have causal: "\<forall>p x. fits p x \<longrightarrow> enjoys p x" using response by blast
  have current: "enjoys sick taste \<and> \<not> species taste"
    by (rule individual_disposition_and_species_norm[where speciesFitting=species and individuallyFitting=fits
      and pleases=enjoys and fevered=sick and g=taste, OF fitsNow abnormal causal])
  from current other response show ?thesis by auto
qed

lemma a_departure_from_the_species_norm_need_not_be_imposed_against_the_present_inclination:
  shows "\<exists>(fitting::bool \<Rightarrow> bool) welcomed forced painful. (\<forall>t. forced t \<longrightarrow> painful t) \<and>
    (forced True \<and> painful True) \<and> (\<not> fitting False \<and> welcomed False \<and> \<not> forced False \<and> \<not> painful False)"
  by (rule exI[of _ id], rule exI[of _ Not], rule exI[of _ id], rule exI[of _ id]) simp

lemma reporting_the_same_pleasure_does_not_identify_its_origin_in_constitution_or_habit:
  shows "\<exists>(pleased::bool \<Rightarrow> bool) bodily habit. (\<forall>p. pleased p) \<and>
    (bodily False \<and> \<not> habit False) \<and> (habit True \<and> \<not> bodily True) \<and>
    \<not> (\<exists>f::bool \<Rightarrow> bool. \<forall>p. bodily p \<longleftrightarrow> f (pleased p))"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ Not], rule exI[of _ id]) auto

end
