theory The_Passions_That_Meet_In_Anger
  imports Moral_Anger Moral_Love_Causes
begin

lemma the_terminal_passion_need_not_be_predicated_of_every_movement_in_its_faculty:
  shows "(\<forall>p. faculty_of p = Irascible \<longrightarrow> p \<noteq> Anger \<longrightarrow> stage p < stage Anger) \<and>
    \<not> (\<forall>p. faculty_of p = Irascible \<longrightarrow> p = Anger)"
proof -
  have rank: "\<forall>p. faculty_of p = Irascible \<longrightarrow> p \<noteq> Anger \<longrightarrow> stage p < stage Anger"
    using anger_last_among_irascibles by blast
  have counter: "faculty_of Hope = Irascible \<and> Hope \<noteq> Anger" by simp
  show ?thesis using rank counter by blast
qed

definition contributes_to_anger :: "passion \<Rightarrow> bool" where
  "contributes_to_anger p = (p = Sorrow \<or> p = Desire \<or> p = Hope)"

lemma opposed_valences_within_angers_causes_can_coexist_with_no_external_partner:
  shows "(contributes_to_anger Hope \<and> passion_object Hope = ArduousGood) \<and> (contributes_to_anger Sorrow \<and> passion_object Sorrow = SimpleEvil) \<and>
    (paired Anger = None \<and> \<not> (\<exists>p. paired Anger = Some p))"
proof -
  have absent: "paired Anger = None" using anger_has_no_paired_contrary[of Anger] by blast
  have rest: "\<not> (\<exists>p. paired Anger = Some p)" using absent by simp
  have valences: "(contributes_to_anger Hope \<and> passion_object Hope = ArduousGood) \<and> (contributes_to_anger Sorrow \<and> passion_object Sorrow = SimpleEvil)" by (simp add: contributes_to_anger_def)
  show ?thesis using valences absent rest by blast
qed

lemma sorrow_can_enter_the_production_of_anger_without_being_a_species_of_anger:
  fixes hurt grieves angry hopes :: "'e \<Rightarrow> bool"
  assumes given: "hurt e" and injury: "\<forall>e. hurt e \<longrightarrow> grieves e" and contributes: "\<forall>e. angry e \<longrightarrow> grieves e"
    and needs: "\<forall>e. angry e \<longrightarrow> hopes e" and closed: "\<not> hopes e"
  shows "(\<forall>e. angry e \<longrightarrow> grieves e) \<and> (grieves e \<and> \<not> angry e) \<and> \<not> (\<forall>e. grieves e \<longrightarrow> angry e)"
proof -
  note example = anger_requires_grief_and_prospective_redress[where p=e and injured=hurt and sorrowful=grieves and angry=angry and expectsRedress=hopes, OF given injury needs closed]
  show ?thesis using example contributes by blast
qed

lemma a_passion_with_many_antecedents_does_not_thereby_acquire_loves_universal_priority:
  fixes love grief hope :: "'e \<Rightarrow> bool" and prior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes root: "\<exists>e. love e \<and> prior e anger"
    and causes: "\<exists>s h. grief s \<and> hope h \<and> prior s anger \<and> prior h anger"
    and strict: "\<forall>x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "(\<exists>s h. grief s \<and> hope h \<and> prior s anger \<and> prior h anger) \<and> \<not> (\<forall>e. love e \<longrightarrow> prior anger e)"
  using another_passion_cannot_originate_all_love[where love=love and prior=prior and passion=anger, OF root strict] causes by blast

lemma pain_over_an_injury_can_coexist_with_pleasure_in_a_prospect_of_redress:
  fixes realized hurts hoped pleasantToImagine :: "'o \<Rightarrow> bool"
  assumes "realized injury \<and> hurts injury" "hoped remedy \<and> \<not> realized remedy" "\<forall>x. hoped x \<longrightarrow> pleasantToImagine x"
  shows "(hurts injury \<and> pleasantToImagine remedy \<and> injury \<noteq> remedy) \<and> \<not> (\<forall>x. pleasantToImagine x \<longrightarrow> realized x)"
  using assms by blast

lemma universality_of_an_agents_effects_is_distinct_from_generality_as_a_predicate:
  fixes recipient illuminated nourished isSun :: "'r \<Rightarrow> bool"
  assumes "recipient seen \<and> recipient growing" "\<forall>r. recipient r \<longrightarrow> illuminated r \<or> nourished r"
    "illuminated seen \<and> \<not> nourished seen" "nourished growing" "\<not> isSun growing"
  shows "(\<forall>r. recipient r \<longrightarrow> illuminated r \<or> nourished r) \<and> seen \<noteq> growing \<and> \<not> (\<forall>r. recipient r \<longrightarrow> isSun r)"
  using assms by blast


lemma angers_final_rank_does_not_require_every_episode_of_hope_to_end_in_anger:
  shows "(\<forall>p. faculty_of p = Irascible \<longrightarrow> p \<noteq> Anger \<longrightarrow> stage p < stage Anger) \<and>
    (\<exists>course :: passion list. Hope \<in> set course \<and> Anger \<notin> set course)"
proof -
  have course: "Hope \<in> set [Hope] \<and> Anger \<notin> set [Hope]" by simp
  show ?thesis using course the_terminal_passion_need_not_be_predicated_of_every_movement_in_its_faculty by blast
qed

end
