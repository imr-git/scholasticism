theory Lombard_Baptism_And_Table
  imports Lombard_Virtues_And_Law
begin

lemma a_remedy_before_circumcision_exceeds_the_later_rite:
  fixes early :: "'recipient"
    and hasRemedy circumcised riteInstituted :: "'recipient \<Rightarrow> bool"
  assumes faith: "hasRemedy early"
    and priorAge: "\<not> riteInstituted early"
    and rite: "\<forall>p. circumcised p \<longrightarrow> riteInstituted p"
  shows "\<exists>p. hasRemedy p \<and> \<not> circumcised p"
  using assms by metis

lemma johns_baptism_signifies_beyond_what_it_confers:
  fixes johns :: "'rite"
    and preparesForRemission confersRemission :: "'rite \<Rightarrow> bool"
  assumes preparation: "preparesForRemission johns"
    and limit: "\<not> confersRemission johns"
  shows "\<not> (\<forall>r. preparesForRemission r \<longrightarrow> confersRemission r)"
  using assms by metis

lemma valid_single_immersion_and_local_custom:
  fixes single :: "'rite"
    and baptism followsCustom triple :: "'rite \<Rightarrow> bool"
  assumes valid: "baptism single"
    and once: "\<not> triple single"
    and localRule: "\<forall>r. followsCustom r \<longrightarrow> triple r"
  shows "\<exists>r. baptism r \<and> \<not> followsCustom r"
  using assms by metis

lemma baptismal_sign_and_fruit_have_different_extensions:
  fixes insincere martyr :: "'recipient"
    and waterRite savingFruit opposed :: "'recipient \<Rightarrow> bool"
  assumes sign: "waterRite insincere"
    and obstruction: "opposed insincere"
    and barrier: "\<forall>p. opposed p \<longrightarrow> \<not> savingFruit p"
    and passion: "savingFruit martyr"
    and noWater: "\<not> waterRite martyr"
  shows "\<not> (\<forall>p. waterRite p \<longrightarrow> savingFruit p) \<and> \<not> (\<forall>p. savingFruit p \<longrightarrow> waterRite p)"
  using assms by metis

lemma distinct_ministers_can_administer_one_principals_baptism:
  fixes goodRite badRite :: "'rite"
    and christ :: "'agent"
    and principal minister :: "'rite \<Rightarrow> 'agent"
    and power :: "'agent \<Rightarrow> 'effect"
  assumes first: "principal goodRite = christ"
    and second: "principal badRite = christ"
    and different: "minister goodRite \<noteq> minister badRite"
  shows "minister goodRite \<noteq> minister badRite \<and> power (principal goodRite) = power (principal badRite)"
  using assms by metis

lemma a_simulated_washing_can_satisfy_outward_features:
  fixes play :: "'act"
    and immerses formula intendsBaptism baptism :: "'act \<Rightarrow> bool"
  assumes water: "immerses play"
    and words: "formula play"
    and onlyPlay: "\<not> intendsBaptism play"
    and intention: "\<forall>a. baptism a \<longrightarrow> intendsBaptism a"
  shows "\<not> (\<forall>a. immerses a \<longrightarrow> formula a \<longrightarrow> baptism a)"
  using assms by metis

lemma confirmation_strengthening_is_not_another_regeneration:
  fixes afterBaptism :: "'stage"
    and regenerated strengthenedByConfirmation :: "'stage \<Rightarrow> bool"
  assumes baptism: "regenerated afterBaptism"
    and awaits: "\<not> strengthenedByConfirmation afterBaptism"
  shows "\<not> (\<forall>s. regenerated s \<longleftrightarrow> strengthenedByConfirmation s)"
  using assms by metis

lemma eucharistic_signification_exceeds_sacramental_containment:
  fixes body unity :: "'reality"
    and signified contained :: "'reality \<Rightarrow> bool"
  assumes realBody: "contained body"
    and signOfBody: "signified body"
    and church: "signified unity"
    and otherMode: "\<not> contained unity"
  shows "(signified body \<and> contained body) \<and> \<not> (\<forall>x. signified x \<longrightarrow> contained x)"
  using assms by metis

lemma unworthy_communicant_distinguishes_two_modes_of_eating:
  fixes unworthy :: "'recipient"
    and receivesSacrament eatsSpiritually unitedInCharity :: "'recipient \<Rightarrow> bool"
  assumes receives: "receivesSacrament unworthy"
    and unworthyState: "\<not> unitedInCharity unworthy"
    and fruit: "\<forall>p. eatsSpiritually p \<longrightarrow> unitedInCharity p"
  shows "\<exists>p. receivesSacrament p \<and> \<not> eatsSpiritually p"
  using assms by metis

lemma two_species_refer_to_the_same_present_christ:
  fixes bread wine :: "'species"
    and christ :: "'person"
    and present :: "'species \<Rightarrow> 'person"
  assumes species: "bread \<noteq> wine"
    and first: "present bread = christ"
    and second: "present wine = christ"
  shows "bread \<noteq> wine \<and> present bread = present wine"
  using assms by metis

end
