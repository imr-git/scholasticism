theory Aquinas_LombardsAuthoritiesAndTheAccountsOfMutualIndwelling
  imports Aquinas_ThePlacesOfTrialAndTheContinuityOfPunishment Lombard_Equality_And_Exclusion_Arguments
begin

lemma the_whole_common_nature_gives_reciprocal_indwelling_without_making_mutual_spatial_enclosure_or_reversed_origin_follow:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and entireIn :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and indwells enclosed begottenOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "nature father = nature son"
    "nature father = nature spirit"
    "\<forall> p. entireIn (nature p) p"
    "\<forall> x y. entireIn (nature x) y \<longrightarrow> indwells x y"
    "\<forall> x y. enclosed x y \<longrightarrow> enclosed y x \<longrightarrow> x = y"
    "begottenOf son father \<and> \<not> begottenOf father son"
  shows "(indwells father son \<and> indwells son father) \<and> \<not> (\<forall> x y. indwells x y \<longrightarrow> enclosed x y) \<and> \<not> (\<forall> x y. indwells x y \<longrightarrow> begottenOf x y)"
  proof -
  note h = the_ground_of_indwelling_in_the_whole_common_nature_covers_the_sons_two_directions_as_well_as_those_of_father_and_spirit[where father=father and son=son and spirit=spirit and nature=nature and entireIn=entireIn and indwells=indwells, OF assms(1,2,3,4,5)]
  have pair: "indwells father son \<and> indwells son father" using h by blast
  note space = hilarys_reciprocal_indwelling_cannot_mean_that_each_of_two_distinct_persons_is_spatially_enclosed_by_the_other[where father=father and son=son and indwells=indwells and enclosedBy=enclosed, OF assms(1) pair assms(6)]
  have noBirth: "\<not> (\<forall>x y. indwells x y \<longrightarrow> begottenOf x y)" using pair assms(7) by blast
  show ?thesis using pair space noBirth by blast
qed

end
