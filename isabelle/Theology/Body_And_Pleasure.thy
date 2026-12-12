theory Body_And_Pleasure
  imports Fame_And_Power Aquinas_HumanSoul
begin

lemma health_can_outrank_wealth_and_still_have_a_superior_good:
  assumes "higher health wealth" "higher wisdom health" "\<And>x y z. higher x y \<Longrightarrow> higher y z \<Longrightarrow> higher x z"
  shows "higher wisdom wealth \<and> \<not> (\<forall>g. \<not> higher g health)" using assms by blast

lemma being_without_restriction_and_bare_participated_being_have_different_ranges:
  assumes "\<And>k. full k" "\<And>k. bare k \<Longrightarrow> living k" "living life" "\<not> bare life"
  shows "(\<forall>k. living k \<longrightarrow> full k) \<and> (\<forall>k. bare k \<longrightarrow> living k) \<and> \<not> (\<forall>k. living k \<longrightarrow> bare k)" using assms by blast

lemma a_shared_source_of_being_leaves_unequal_modes_of_participation:
  fixes degree :: "'p \<Rightarrow> nat"
  assumes origin: "\<And>x. source x = first" and correspondence: "\<And>x. goal x = source x" and different: "degree stone < degree sage"
  shows "goal stone = goal sage \<and> \<not> (\<forall>x y. degree x = degree y)"
proof -
  have common: "\<forall>a b. goal a = goal b" by (rule a_common_first_principle_gives_a_common_end_under_the_correspondence_premise[where source=source and goal=goal and g=first, OF origin correspondence])
  have uneven: "degree stone \<noteq> degree sage" using different by auto
  from common uneven show ?thesis by blast
qed

lemma an_animal_that_surpasses_a_human_on_a_trait_refutes_that_trait_as_measure:
  fixes trait_rank :: "'p \<Rightarrow> nat" and above :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "above human animal" "trait_rank human < trait_rank animal"
  shows "\<not> (\<forall>x y. above x y \<longrightarrow> trait_rank y < trait_rank x)" using assms by fastforce

lemma preserving_an_entrusted_thing_is_intermediate_if_it_serves_a_further_end:
  assumes "serves hull voyage" "serves life ultimate"
  shows "\<not> final_good serves hull \<and> \<not> final_good serves life" using assms unfolding final_good_def by blast

lemma bodily_preservation_retains_an_instrumental_role_when_human_life_is_preserved:
  assumes body_good: "bodily body" and instrument: "\<And>x. bodily x \<Longrightarrow> \<exists>y. operation y \<and> serves x y"
  shows "(\<exists>y. operation y \<and> serves body y) \<and> \<not> final_good serves body"
  using instrument[OF body_good] bodily_goods_instrumental[where bodily=bodily and subordinate=serves and operation=operation and b=body, OF body_good instrument] by blast

lemma an_intrinsically_wanted_delight_can_receive_its_motive_from_a_good:
  assumes "\<And>x. \<not> for_end joy x" "motivated_by joy good"
  shows "final_good for_end joy \<and> \<not> (\<forall>x. \<not> motivated_by joy x)" using assms unfolding final_good_def by blast

lemma sensible_salience_can_explain_stronger_attraction_to_a_lesser_good:
  "\<exists>(salience :: bool \<Rightarrow> nat) (attraction :: bool \<Rightarrow> nat) (excellence :: bool \<Rightarrow> nat).
    (\<forall>x y. salience x < salience y \<longrightarrow> attraction x < attraction y) \<and>
    attraction False < attraction True \<and> excellence True < excellence False"
  by (rule exI[of _ "\<lambda>x. if x then 1 else 0"], rule exI[of _ "\<lambda>x. if x then 1 else 0"],
    rule exI[of _ "\<lambda>x. if x then 0 else 1"], simp)

lemma everyone_can_seek_delight_through_a_good_without_seeking_one_identical_delight:
  "\<exists>(takes_pleasure :: bool \<Rightarrow> bool \<Rightarrow> bool) (for_good :: bool \<Rightarrow> bool \<Rightarrow> bool).
    (\<forall>p. \<exists>g. takes_pleasure p g \<and> for_good p g) \<and> \<not> (\<exists>g. \<forall>p. takes_pleasure p g)"
  by (rule exI[of _ "(=)"], rule exI[of _ "(=)"], metis True_not_False)

lemma sensitive_delight_can_leave_regret_and_can_belong_to_a_nonrational_subject:
  assumes "pleased human \<and> regrets human" "pleased beast" "\<not> rational beast" "\<And>p. happy p \<Longrightarrow> rational p"
  shows "(\<exists>p. pleased p \<and> regrets p) \<and> \<not> (\<forall>p. pleased p \<longrightarrow> happy p)" using assms by blast

lemma joy_at_perfect_possession_can_be_coextensive_without_being_its_essence:
  assumes coextensive: "\<And>p. has p joy \<longleftrightarrow> has p attainment" and consequent: "follows joy attainment"
    and asymmetric: "\<And>x y. follows x y \<Longrightarrow> \<not> follows y x"
  shows "(\<forall>p. has p joy \<longleftrightarrow> has p attainment) \<and> joy \<noteq> attainment"
  using coextensive delight_follows_possession[where follows=follows and delight=joy and possession=attainment, OF consequent asymmetric] by blast

lemma an_object_beyond_sense_excludes_the_adequacy_of_bodily_pleasure:
  assumes scope: "\<And>g. supplies joy g \<Longrightarrow> sensible g" and intellect: "\<not> sensible wisdom" and desire: "sought wisdom"
  shows "\<not> adequate_good sought supplies joy"
proof -
  have lack: "\<not> supplies joy wisdom" using scope intellect by blast
  show ?thesis by (rule unmet_desire_excludes[where desired=sought and supplies=supplies and x=wisdom and g=joy, OF desire lack])
qed

lemma dependence_of_the_living_body_does_not_reverse_for_a_subsistent_soul:
  assumes knowledge: "\<forall>f. knows soul f" and limit: "\<forall>x. bodily x \<or> organ_bound x \<longrightarrow> (\<exists>f. \<not> knows x f)"
    and exercise: "\<forall>x. \<not> organ_bound x \<longrightarrow> operates_apart x" and mode: "\<forall>x. operates_apart x \<longrightarrow> subsists x"
    and living: "needs body soul" and independent: "subsists soul \<Longrightarrow> \<not> needs soul body"
  shows "subsists soul \<and> needs body soul \<and> \<not> needs soul body"
  using unrestricted_intellection_and_subsistence[where knows=knows and organBound=organ_bound and operatesApart=operates_apart and bodily=bodily and subsists=subsists and soul=soul, OF knowledge limit exercise mode] living independent by blast

lemma no_single_sensed_instance_exhausts_an_unbounded_concepts_extension:
  fixes seen :: nat
  shows "\<exists>(sensed :: nat \<Rightarrow> bool) (exemplifies :: nat \<Rightarrow> bool). sensed seen \<and>
    (\<forall>n. sensed n \<longrightarrow> n = seen) \<and> (\<forall>n. exemplifies n) \<and> (\<forall>k. \<exists>n. k < n \<and> exemplifies n \<and> \<not> sensed n)"
proof -
  have more: "\<forall>k. \<exists>n. k < n \<and> n \<noteq> seen"
  proof
    fix k :: nat
    have lo: "k < Suc (max k seen)" by simp
    have hi: "seen < Suc (max k seen)" by simp
    have ne: "Suc (max k seen) \<noteq> seen" using hi by auto
    from lo ne show "\<exists>n. k < n \<and> n \<noteq> seen" by blast
  qed
  show ?thesis by (rule exI[of _ "\<lambda>n. n = seen"], rule exI[of _ "\<lambda>_. True"], use more in auto)
qed

end
