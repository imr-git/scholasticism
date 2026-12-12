theory The_Retreat_From_An_Imminent_Evil
  imports Moral_Fear_Effects What_Nature_Inclines_And_Apprehension_Completes
begin

lemma retreat_to_the_interior_can_narrow_activity_while_leaving_a_real_range_of_action:
  fixes retained formerly :: "'a \<Rightarrow> bool"
  assumes "retained inside" "\<forall>x. retained x \<longrightarrow> formerly x" "formerly outside \<and> \<not> retained outside"
  shows "(\<forall>x. retained x \<longrightarrow> formerly x) \<and> (\<exists>x. retained x \<and> formerly x) \<and>
    (\<exists>x. formerly x \<and> \<not> retained x) \<and> inside \<noteq> outside"
  using assms by blast

lemma the_bodily_consequence_in_mortal_fear_adds_a_premise_to_the_contraction_of_appetite:
  fixes fears weak narrowed shrinks mortal bodily :: "'p \<Rightarrow> bool"
  assumes fright: "fears p" and danger: "mortal p"
    and appraisal: "\<forall>x. fears x \<longrightarrow> weak x" and limited: "\<forall>x. weak x \<longrightarrow> narrowed x"
    and recoil: "\<forall>x. narrowed x \<longrightarrow> shrinks x" and correspondence: "\<forall>x. mortal x \<longrightarrow> shrinks x \<longrightarrow> bodily x"
  shows "shrinks p \<and> bodily p"
proof -
  have first: "shrinks p"
    by (rule fear_contracts_through_perceived_weakness[OF fright appraisal limited recoil])
  show ?thesis using first danger correspondence by blast
qed

lemma the_preservative_end_of_damascenes_recoil_can_accompany_foreknowledge:
  fixes harm recoil uncertain known clings :: "'g \<Rightarrow> bool"
  assumes prospect: "harm death" and knowledge: "known death" and nature: "\<forall>g. harm g \<longrightarrow> recoil g"
    and doubt: "\<forall>g. uncertain g \<longrightarrow> \<not> known g" and preserves: "\<forall>g. recoil g \<longrightarrow> clings g"
  shows "(clings death \<and> known death \<and> \<not> uncertain death) \<and> \<not> (\<forall>g. clings g \<longrightarrow> uncertain g)"
proof -
  have earlier: "(recoil death \<and> known death) \<and> \<not> uncertain death \<and> \<not> (\<forall>g. recoil g \<longrightarrow> uncertain g)"
    by (rule the_natural_recoil_in_damascenes_example_need_not_be_fear_born_of_ignorance[OF prospect knowledge nature doubt])
  show ?thesis using earlier preserves by blast
qed

lemma inward_movement_alone_does_not_determine_readiness_to_attack:
  fixes inward upward downward ready :: "'p \<Rightarrow> bool"
  assumes "inward angry \<and> inward afraid" "upward angry \<and> downward afraid"
    "\<forall>x. upward x \<longrightarrow> ready x" "\<forall>x. downward x \<longrightarrow> \<not> ready x"
  shows "(inward angry \<and> ready angry) \<and> (inward afraid \<and> \<not> ready afraid) \<and> \<not> (\<forall>x. inward x \<longrightarrow> ready x)"
  using assms by blast

lemma the_disposition_to_cry_out_in_pain_can_be_distinguished_from_its_exercise:
  shows "\<exists>inward tends cries :: (bool \<times> bool) \<Rightarrow> bool.
    (\<forall>p. cries p \<longrightarrow> tends p) \<and> (\<exists>p. inward p \<and> tends p \<and> cries p) \<and>
    (\<exists>p. inward p \<and> tends p \<and> \<not> cries p) \<and> (\<exists>p. inward p \<and> \<not> tends p \<and> \<not> cries p)"
  apply (rule exI[of _ "\<lambda>p :: bool \<times> bool. True"])
  apply (rule exI[of _ "\<lambda>p :: bool \<times> bool. fst p"])
  apply (rule exI[of _ "\<lambda>p :: bool \<times> bool. fst p \<and> snd p"])
  by auto

lemma the_common_appetitive_recoil_leaves_room_for_opposite_visible_responses:
  fixes shrinks chills pale blushes :: "'p \<Rightarrow> bool"
  assumes "shrinks terror \<and> shrinks shame" "chills terror \<and> \<not> chills shame"
    "\<forall>x. shrinks x \<longrightarrow> chills x \<longrightarrow> pale x" "blushes shame" "\<forall>x. blushes x \<longrightarrow> \<not> pale x"
  shows "(shrinks terror \<and> pale terror) \<and> (shrinks shame \<and> blushes shame \<and> \<not> pale shame) \<and>
    \<not> (\<forall>x. shrinks x \<longrightarrow> chills x) \<and> \<not> (\<forall>x. shrinks x \<longrightarrow> pale x)"
  using assms by blast
end
