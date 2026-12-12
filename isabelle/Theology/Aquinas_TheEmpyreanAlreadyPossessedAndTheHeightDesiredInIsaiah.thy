theory Aquinas_TheEmpyreanAlreadyPossessedAndTheHeightDesiredInIsaiah
  imports Aquinas_TheThirdDayTheCausalInstitutionOfPlantsAndTheirLaterGrowth Lombard_First_Creation_Arguments
begin

lemma the_ascent_read_in_isaiahs_taunt_does_not_multiply_the_place_of_origin_and_requires_a_further_account_of_the_desire:
  fixes empyrean divineHeight object :: "'kind"
    and has seeks :: "'kind \<Rightarrow> bool"
    and residence :: "bool"
  assumes "residence"
    "residence \<longrightarrow> has empyrean"
    "\<not> has divineHeight"
    "seeks object"
    "\<forall> x. seeks x \<longrightarrow> \<not> has x"
    "object = empyrean \<or> object = divineHeight"
  shows "(has empyrean \<and> \<not> seeks empyrean) \<and> (object = divineHeight \<and> \<not> has divineHeight) \<and> object \<noteq> empyrean"
  proof -
  note h = isaiahs_ascent_cannot_be_a_first_entry_into_the_heaven_already_possessed_but_can_name_a_desired_height[where empyrean=empyrean and divineHeight=divineHeight and object=object and has=has and seeks=seeks and dwelling=residence, OF assms]
  show ?thesis using h by blast
qed

lemma the_appellation_heaven_can_apply_to_the_empyrean_and_to_the_spiritual_height_desired_without_identifying_them:
  fixes empyrean divineHeight object :: "'kind"
    and has seeks calledHeaven :: "'kind \<Rightarrow> bool"
    and residence :: "bool"
  assumes "residence"
    "residence \<longrightarrow> has empyrean"
    "\<not> has divineHeight"
    "seeks object"
    "\<forall> x. seeks x \<longrightarrow> \<not> has x"
    "object = empyrean \<or> object = divineHeight"
    "calledHeaven empyrean \<and> calledHeaven divineHeight"
  shows "(calledHeaven empyrean \<and> calledHeaven object \<and> object \<noteq> empyrean) \<and> \<not> (\<forall> x y. calledHeaven x \<longrightarrow> calledHeaven y \<longrightarrow> x = y)"
  proof -
  note h = the_ascent_read_in_isaiahs_taunt_does_not_multiply_the_place_of_origin_and_requires_a_further_account_of_the_desire[where empyrean=empyrean and divineHeight=divineHeight and object=object and has=has and seeks=seeks and residence=residence, OF assms(1,2,3,4,5,6)]
  show ?thesis using h assms(7) by blast
qed

end
