theory Passions_In_Christ
  imports Bodily_Infirmity Infused_And_Acquired_Knowledge
begin

lemma fault_fulfils_none_of_the_three_ends:
  assumes "\<And>x. helps_satisfaction x \<Longrightarrow> efficacious x"
    "\<And>x. manifests_humanity x \<Longrightarrow> proper_to_nature x"
    "\<And>x. exemplifies_virtue x \<Longrightarrow> virtuous x"
    "\<not> efficacious fault" "\<not> proper_to_nature fault" "\<not> virtuous fault"
  shows "\<not> (helps_satisfaction fault \<or> manifests_humanity fault \<or> exemplifies_virtue fault)"
  using assms by blast

lemma sensitive_inclination_can_be_present_without_the_fomes:
  assumes "\<exists>m. sensitive m" "\<And>m. sensitive m \<Longrightarrow> ordered m"
  shows "(\<exists>m. sensitive m \<and> ordered m) \<and> \<not> (\<exists>m. sensitive m \<and> \<not> ordered m)"
  using assms by blast

lemma fullness_excludes_privative_ignorance:
  fixes natural revealed due known :: "'ob \<Rightarrow> bool" and impressed :: "'f \<Rightarrow> bool"
    and represents :: "'f \<Rightarrow> 'ob \<Rightarrow> bool"
  assumes obligation: "\<And>x. due x \<Longrightarrow> natural x \<or> revealed x"
    and forms: "\<And>x. natural x \<or> revealed x \<Longrightarrow> \<exists>f. impressed f \<and> represents f x"
    and actualizes: "\<And>f x. impressed f \<Longrightarrow> represents f x \<Longrightarrow> known x"
  shows "\<not> (\<exists>x. due x \<and> \<not> known x)"
proof -
  have "(\<forall>x. natural x \<longrightarrow> known x) \<and> (\<forall>x. revealed x \<longrightarrow> known x)"
    by (rule natural_and_revealed_objects_of_infused_knowledge[OF forms actualizes])
  with obligation show ?thesis by blast
qed

lemma one_can_know_a_fault_without_knowing_it_by_committing_it:
  "\<exists>understood committed experienced. understood True \<and> \<not> experienced True \<and>
    (\<forall>f. experienced f = committed f)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>_. False"]) simp

lemma a_real_passion_can_remain_subject_to_judgment:
  assumes "\<exists>m. sensitive m" "\<And>m. sensitive m \<Longrightarrow> licit m"
    "\<And>m. sensitive m \<Longrightarrow> directed m" "\<And>m. directed m \<Longrightarrow> \<not> dominates m"
  shows "\<exists>m. sensitive m \<and> licit m \<and> directed m \<and> \<not> dominates m" using assms by blast

lemma actual_sensation_distinguishes_pain_from_unnoticed_injury:
  fixes pain perceived injury :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes wound: "injury christ felt" and senses: "perceived christ felt"
    and unnoticed: "\<not> perceived christ hidden"
    and produces: "\<And>p e. perceived p e \<Longrightarrow> injury p e \<Longrightarrow> pain p e"
    and requires_sense: "\<forall>p e. pain p e \<longrightarrow> perceived p e \<and> injury p e"
  shows "pain christ felt \<and> \<not> pain christ hidden"
proof -
  have "\<not> pain christ hidden" by (rule pain_requires_apprehended_injury[OF requires_sense unnoticed])
  with wound senses produces show ?thesis by blast
qed

lemma anothers_loss_can_be_an_object_of_sorrow:
  assumes "inward loss" "evil loss" "\<not> touched loss"
    "\<And>e. inward e \<Longrightarrow> evil e \<Longrightarrow> sad e" "\<And>e. touch_pain e \<Longrightarrow> touched e"
  shows "sad loss \<and> \<not> touch_pain loss" using assms by blast

lemma foreknowledge_allows_recoil_without_fear_from_uncertainty:
  assumes "future_harm e" "certain e" "\<And>x. future_harm x \<Longrightarrow> sensitive_recoil x"
    "\<And>x. fear_of_unknown x \<Longrightarrow> \<not> certain x"
  shows "sensitive_recoil e \<and> \<not> fear_of_unknown e" using assms by blast

lemma novelty_can_be_confined_to_experience:
  "\<exists>(acquired :: bool \<Rightarrow> bool \<Rightarrow> bool) (infused :: bool \<Rightarrow> bool \<Rightarrow> bool) obj.
    acquired True obj \<and> \<not> acquired False obj \<and> \<not> (\<exists>x. infused True x \<and> \<not> infused False x)"
  using later_abstraction_can_enlarge_the_acquired_habit by blast

lemma the_centurions_case_requires_a_comparison_class:
  "\<exists>(peer :: nat) centurion observer. peer < centurion \<and> centurion < observer"
  by (rule exI[of _ 0], rule exI[of _ 1], rule exI[of _ 2]) simp

lemma anger_ordered_to_justice_can_coexist_with_meekness:
  assumes "sorrow m" "seeks_redress m" "ordered m"
    "\<And>x. sorrow x \<Longrightarrow> seeks_redress x \<Longrightarrow> ordered x \<Longrightarrow> zealous x"
    "\<And>x. vicious x \<Longrightarrow> \<not> ordered x" "\<And>x. seeks_redress x \<Longrightarrow> ordered x \<Longrightarrow> meek x"
  shows "zealous m \<and> \<not> vicious m \<and> meek m" using assms by blast

lemma attained_vision_and_bodily_glory_still_to_come:
  assumes "enjoys vision" "\<And>g. enjoys g \<Longrightarrow> possesses g" "tends glory"
    "\<And>g. tends g \<Longrightarrow> \<not> possesses g"
  shows "possesses vision \<and> tends glory \<and> vision \<noteq> glory" using assms by blast

end
