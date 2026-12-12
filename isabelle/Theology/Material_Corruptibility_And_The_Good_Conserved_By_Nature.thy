theory Material_Corruptibility_And_The_Good_Conserved_By_Nature
  imports Aquinas_Paradise Loss_Of_Protection_And_The_Two_Times_Of_Restoration
begin

lemma the_inference_from_membership_in_the_same_animal_genus_depends_on_corruptibility_being_common_at_that_level:
  fixes human animal :: "'b"
    and genus :: "'b \<Rightarrow> 'g"
    and corruptible :: "'b \<Rightarrow> bool"
  assumes "genus human = genus animal"
    "corruptible animal"
    "\<forall> x y. genus x = genus y \<longrightarrow> corruptible y \<longrightarrow> corruptible x"
  shows "corruptible human"
  using assms by blast

lemma a_human_body_containing_mutually_opposed_material_principles_has_an_internal_basis_of_dissolution_on_the_physical_premise:
  fixes body :: "'b"
    and contraryParts internalPrinciple corruptible :: "'b \<Rightarrow> bool"
  assumes "contraryParts body"
    "\<forall> b. contraryParts b \<longrightarrow> internalPrinciple b"
    "\<forall> b. internalPrinciple b \<longrightarrow> corruptible b"
  shows "internalPrinciple body \<and> corruptible body"
  using assms by blast

lemma the_historical_heat_and_moisture_account_needs_the_further_premise_that_the_material_loss_cannot_always_be_repaired:
  fixes body :: "'b"
    and heatActive expenditure eventualDeficit corruptible :: "'b \<Rightarrow> bool"
  assumes "heatActive body"
    "\<forall> b. heatActive b \<longrightarrow> expenditure b"
    "\<forall> b. expenditure b \<longrightarrow> eventualDeficit b"
    "\<forall> b. eventualDeficit b \<longrightarrow> corruptible b"
  shows "expenditure body \<and> corruptible body"
  using assms by blast

lemma the_wisdom_text_excludes_death_as_a_good_positively_intended_for_the_creature_under_the_proposed_sense_of_natural:
  fixes death :: "'g"
    and madeAsGood naturalInThisSense :: "'g \<Rightarrow> bool"
  assumes "\<not> madeAsGood death"
    "\<forall> g. naturalInThisSense g \<longrightarrow> madeAsGood g"
  shows "\<not> naturalInThisSense death"
  using assms by blast

lemma a_penalty_can_be_contrary_to_the_individuals_good_even_when_the_material_basis_of_corruption_is_present:
  fixes death :: "'c"
    and penalty harmful fitting :: "'c \<Rightarrow> bool"
  assumes "penalty death"
    "\<forall> c. penalty c \<longrightarrow> harmful c"
    "\<forall> c. harmful c \<longrightarrow> \<not> fitting c"
  shows "harmful death \<and> \<not> fitting death"
  using assms by blast

lemma the_argument_from_an_incorruptible_form_to_an_incorruptible_body_needs_unqualified_conformity_of_matter_to_form:
  fixes soul :: "'f"
    and body :: "'b"
    and enduringForm :: "'f \<Rightarrow> bool"
    and enduringBody :: "'b \<Rightarrow> bool"
    and proportioned :: "'b \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "enduringForm soul"
    "proportioned body soul"
    "\<forall> b f. proportioned b f \<longrightarrow> enduringForm f \<longrightarrow> enduringBody b"
  shows "enduringBody body"
  using assms by blast

lemma the_body_can_be_preserved_under_its_original_endowment_while_its_constituents_remain_corruptible_and_its_form_directs_it_to_life:
  fixes adam :: "'p"
    and obedient endowed preserved dissoluble seeksLife :: "'p \<Rightarrow> bool"
  assumes "obedient adam"
    "endowed adam"
    "dissoluble adam"
    "\<forall> p. obedient p \<longrightarrow> endowed p \<longrightarrow> preserved p"
    "seeksLife adam"
  shows "((preserved adam \<and> dissoluble adam) \<and> seeksLife adam) \<and> \<not> (\<forall> p. preserved p \<longrightarrow> \<not> dissoluble p)"
proof -
 note r = conditional_preservation_differs_from_intrinsic_indissolubility[where adam=adam and obedient=obedient and endowed=endowed and preserved=preserved and dissolubleByNature=dissoluble, OF assms(1-4)]
 from r assms(5) show ?thesis by blast
qed

end
