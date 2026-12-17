theory The_Subject_Of_Suffering_And_The_Power_Of_Fruition
  imports Passions_In_Christ Aquinas_VitalPowers The_Scope_Of_Suffering_And_The_Measure_Of_Sorrow
begin

lemma a_power_without_an_organ_excludes_an_unrestricted_distribution_of_suffering_through_organs:
  fixes intellect :: "'f"
    and hasOrgan suffersThroughOwnOrgan :: "'f \<Rightarrow> bool"
  assumes "\<not> hasOrgan intellect"
    "\<forall> f. suffersThroughOwnOrgan f \<longrightarrow> hasOrgan f"
  shows "\<not> (\<forall> f. suffersThroughOwnOrgan f)"
  using assms by blast

lemma the_intellect_can_be_affected_through_its_root_although_it_has_no_bodily_organ_of_its_own:
  fixes soul composite :: "'s"
    and intellect :: "'f"
    and bearer :: "'f \<Rightarrow> 's"
    and rooted :: "'f \<Rightarrow> 's \<Rightarrow> bool"
    and through :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and affected :: "'s \<Rightarrow> bool"
    and affectedThroughRoot hasOwnOrgan :: "'f \<Rightarrow> bool"
  assumes "\<forall> p. bearer p = soul \<or> bearer p = composite"
    "through soul soul"
    "through composite soul"
    "\<forall> p x. through (bearer p) x \<longrightarrow> rooted p x"
    "affected soul"
    "\<forall> p s. rooted p s \<longrightarrow> affected s \<longrightarrow> affectedThroughRoot p"
    "\<not> hasOwnOrgan intellect"
  shows "(rooted intellect soul \<and> affectedThroughRoot intellect) \<and> \<not> hasOwnOrgan intellect"
proof -
  have roots: "\<forall> p. rooted p soul" by (rule the_essence_of_the_soul_is_the_root_of_both_kinds_of_power[where soul=soul and bodySoul=composite and bearer=bearer and rootedIn=rooted and actualThrough=through, OF assms(1-4)])
  with assms(5-7) show ?thesis by blast
qed

lemma an_object_free_from_opposition_cannot_cause_sorrow_in_the_power_contemplating_it_under_that_aspect:
  fixes higher :: "'f"
    and divine :: "'obj"
    and opposes causesProperSorrow :: "'f \<Rightarrow> 'obj \<Rightarrow> bool"
  assumes "\<not> opposes higher divine"
    "\<forall> f obj. causesProperSorrow f obj \<longrightarrow> opposes f obj"
  shows "\<not> causesProperSorrow higher divine"
  using assms by blast

lemma absence_of_sorrow_from_higher_reasons_proper_object_leaves_suffering_through_the_shared_subject:
  fixes higher lower :: "'f"
    and inSubject inObject :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. inSubject f"
    "\<not> inObject higher"
    "inObject lower"
  shows "(inSubject higher \<and> \<not> inObject higher) \<and> \<not> (\<forall> f. inSubject f \<longrightarrow> inObject f)"
proof -
  have modes: "inSubject higher \<and> \<not> inObject higher \<and> inObject lower" by (rule suffering_through_a_common_subject_does_not_imply_each_powers_object_is_painful[where higher=higher and lower=lower and affectedInSubject=inSubject and affectedInOwnObject=inObject, OF assms(1-3)])
  then show ?thesis by blast
qed

lemma when_complete_passion_is_defined_by_displacement_of_reason_its_absence_excludes_displacement:
  fixes movement :: "'a"
    and complete displacesReason :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. complete a \<longrightarrow> displacesReason a"
    "\<not> displacesReason movement"
  shows "\<not> complete movement"
  using assms by blast

lemma a_real_sensory_movement_can_leave_reason_free_to_judge_it:
  fixes sensitive licit directed dominates :: "'m \<Rightarrow> bool"
  assumes "\<exists> m. sensitive m"
    "\<forall> m. sensitive m \<longrightarrow> licit m"
    "\<forall> m. sensitive m \<longrightarrow> directed m"
    "\<forall> m. directed m \<longrightarrow> \<not> dominates m"
  shows "(\<exists> m. sensitive m \<and> directed m \<and> \<not> dominates m) \<and> \<not> (\<forall> m. sensitive m \<longrightarrow> dominates m)"
proof -
  have first: "\<exists> m. sensitive m \<and> licit m \<and> directed m \<and> \<not> dominates m"
    apply (rule a_real_passion_can_remain_subject_to_judgment[where sensitive=sensitive and licit=licit and directed=directed and dominates=dominates])
    using assms by blast+
  then show ?thesis by blast
qed

lemma the_objects_which_give_speculative_contemplation_its_pleasure_do_not_thereby_supply_a_contrary_sorrow:
  fixes opposedToTruth producesSpeculativeGrief :: "'obj \<Rightarrow> bool"
  assumes "\<forall> obj. \<not> opposedToTruth obj"
    "\<forall> obj. producesSpeculativeGrief obj \<longrightarrow> opposedToTruth obj"
  shows "\<not> (\<exists> obj. producesSpeculativeGrief obj)"
  using assms by blast

lemma what_perfects_the_intellect_as_true_can_be_apprehended_by_the_same_subject_as_an_occasion_of_grief:
  fixes event :: "'obj"
    and knownTrue perfectsIntellect painfulAsTrue distressesSubject :: "'obj \<Rightarrow> bool"
  assumes "knownTrue event"
    "\<forall> obj. knownTrue obj \<longrightarrow> perfectsIntellect obj"
    "\<forall> obj. perfectsIntellect obj \<longrightarrow> \<not> painfulAsTrue obj"
    "distressesSubject event"
  shows "(perfectsIntellect event \<and> \<not> painfulAsTrue event) \<and> distressesSubject event"
  using assms by blast

lemma the_gloss_on_the_afflicted_soul_allows_sorrow_of_compassion_without_ascribing_a_vice:
  fixes sorrow :: "'a"
    and borne sufferedEvil vice :: "'a \<Rightarrow> bool"
    and apparentOnly :: "bool"
  assumes "borne sorrow"
    "sufferedEvil sorrow"
    "\<not> vice sorrow"
    "apparentOnly \<longrightarrow> (\<forall> s. sufferedEvil s \<longrightarrow> \<not> borne s)"
  shows "(\<exists> s. borne s \<and> sufferedEvil s \<and> \<not> vice s) \<and> \<not> (\<forall> s. sufferedEvil s \<longrightarrow> vice s)"
proof -
  have master: "(\<exists> s. borne s \<and> sufferedEvil s \<and> \<not> vice s) \<and> \<not> apparentOnly \<and> \<not> (\<forall> s. sufferedEvil s \<longrightarrow> vice s)" by (rule the_psalms_evils_include_human_sorrows_without_entailing_moral_vices[where sorrow=sorrow and borne=borne and sufferedEvil=sufferedEvil and vice=vice and apparentOnly=apparentOnly, OF assms(1-4)])
  then show ?thesis by blast
qed

lemma opposed_affects_cannot_belong_to_the_same_power_in_the_same_respect:
  fixes respect :: "'r"
    and pain joy :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "\<forall> p. pain p respect"
    "\<forall> p r. pain p r \<longrightarrow> \<not> joy p r"
  shows "\<not> (\<exists> p. joy p respect)"
  using assms by blast

lemma joy_and_pain_ascribed_to_one_power_under_incompatible_predicates_require_distinct_respects:
  fixes higher :: "'p"
    and object root :: "'r"
    and rejoices suffers :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "rejoices higher object"
    "suffers higher root"
    "\<forall> p r. rejoices p r \<longrightarrow> \<not> suffers p r"
  shows "object \<noteq> root \<and> (\<exists> p. rejoices p object \<and> suffers p root)"
  using assms by blast

lemma a_rule_transferring_the_effect_of_every_intense_sorrow_to_every_pleasure_would_exclude_simultaneous_fruition:
  fixes lower higher :: "'f"
    and intenseSorrow fruition :: "'f \<Rightarrow> bool"
  assumes "intenseSorrow lower"
    "\<forall> p q. intenseSorrow p \<longrightarrow> \<not> fruition q"
  shows "\<not> fruition higher"
  using assms by blast

lemma an_ordinary_interference_rule_conditioned_on_overflow_does_not_apply_in_its_absence:
  fixes lower higher :: "'f"
    and overflow interferesByOverflow :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and painful :: "'f \<Rightarrow> bool"
  assumes "painful lower"
    "\<not> overflow lower higher"
    "\<forall> f g. interferesByOverflow f g \<longrightarrow> overflow f g"
  shows "(painful lower \<and> \<not> interferesByOverflow lower higher) \<and> \<not> (\<forall> f. painful f \<longrightarrow> interferesByOverflow f higher)"
  using assms by blast

lemma one_power_incapable_of_the_cognitive_or_loving_act_excludes_fruition_distributed_over_all_powers:
  fixes lower :: "'f"
    and reachesGod enjoys :: "'f \<Rightarrow> bool"
  assumes "\<not> reachesGod lower"
    "\<forall> p. enjoys p \<longrightarrow> reachesGod p"
  shows "\<not> (\<forall> p. enjoys p)"
  using assms by blast

lemma the_subject_can_be_called_blessed_through_a_higher_power_without_every_power_eliciting_fruition:
  fixes soul :: "'s"
    and higher lower :: "'p"
    and ofSoul :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and enjoys :: "'p \<Rightarrow> bool"
    and calledBlessed :: "'s \<Rightarrow> bool"
  assumes "ofSoul higher soul"
    "enjoys higher"
    "\<forall> p s. ofSoul p s \<longrightarrow> enjoys p \<longrightarrow> calledBlessed s"
    "ofSoul lower soul"
    "\<not> enjoys lower"
  shows "calledBlessed soul \<and> \<not> (\<forall> p. ofSoul p soul \<longrightarrow> enjoys p)"
  using assms by blast

lemma allowing_each_constituent_its_proper_operation_gives_a_reason_for_fruition_during_the_passion:
  fixes higher :: "'p"
    and fruition :: "'a"
    and proper allowed exercised :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "proper higher fruition"
    "\<forall> p a. proper p a \<longrightarrow> allowed p a"
    "\<forall> p a. proper p a \<longrightarrow> allowed p a \<longrightarrow> exercised p a"
  shows "allowed higher fruition \<and> exercised higher fruition"
  using assms by blast

end
