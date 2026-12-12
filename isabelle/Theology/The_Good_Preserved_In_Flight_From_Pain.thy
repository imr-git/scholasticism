theory The_Good_Preserved_In_Flight_From_Pain
  imports Moral_Sorrow Aquinas_Evil The_Beloved_Present_And_Absent
begin

lemma a_loss_can_leave_a_real_good_in_its_subject_while_a_fitting_good_can_agree_in_every_respect:
  fixes lacks retains :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes whole: "\<And>f. retains intact f" and damage: "privation injured"
    and opposite: "\<forall>x. privation x \<longrightarrow> lacks x due" and subject: "\<forall>x. privation x \<longrightarrow> retains x root"
    and exclusion: "\<forall>x f. lacks x f \<longrightarrow> \<not> retains x f"
  shows "(\<exists>x. \<forall>f. retains x f) \<and> (\<not> retains injured due \<and> retains injured root) \<and>
    \<not> (\<exists>x. privation x \<and> (\<forall>f. \<not> retains x f))"
  using the_underlying_good_persists_while_privation_remains[where lacks=lacks and retains=retains and due=due and root=root and privation=privation, OF opposite subject exclusion] whole damage by blast

lemma avoidance_for_the_sake_of_a_good_yields_a_priority_inclination_only_with_the_comparative_premise:
  fixes forSakeOf prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and natural :: "'a \<Rightarrow> nat"
  assumes aim: "forSakeOf flight pursuit" and order: "\<forall>x y. forSakeOf x y \<longrightarrow> prior y x"
    and asymmetry: "\<forall>x y. prior x y \<longrightarrow> \<not> prior y x" and comparison: "\<And>x y. prior x y \<Longrightarrow> natural y < natural x"
  shows "natural flight < natural pursuit \<and> \<not> prior flight pursuit"
  using pursuit_of_good_prior_to_avoidance[where forSakeOf=forSakeOf and primaryTo=prior and flight=flight and pursuit=pursuit, OF aim order asymmetry] comparison by blast

lemma even_universal_flight_from_threats_to_life_does_not_establish_an_unqualified_ranking:
  "\<exists>(observed::bool \<Rightarrow> bool \<Rightarrow> nat) (intrinsic::bool \<Rightarrow> nat).
    (\<forall>animal. observed animal False < observed animal True) \<and> intrinsic True < intrinsic False \<and>
    \<not> (\<forall>x y. (\<forall>animal. observed animal x < observed animal y) \<longrightarrow> intrinsic x < intrinsic y)"
  by (rule exI[of _ "\<lambda>_ flight. if flight then 2 else 1"], rule exI[of _ "\<lambda>flight. if flight then 1 else 2"]) (simp add: all_bool_eq)

lemma need_can_make_love_more_manifest_without_making_lack_the_origin_of_love:
  "\<exists>(recognized::bool \<Rightarrow> nat) (originates::bool \<Rightarrow> nat) (loves::bool \<Rightarrow> bool) manifest.
    (\<forall>s. loves s) \<and> (\<forall>s. manifest s \<longleftrightarrow> recognized s \<le> recognized True) \<and>
    manifest True \<and> \<not> manifest False \<and> originates False < originates True"
proof -
  obtain seen begins :: "bool \<Rightarrow> nat" where early: "seen True < seen False" and origin: "begins False < begins True"
    using a_faculty_can_be_named_from_the_more_obvious_effect_of_love by blast
  have late: "\<not> seen False \<le> seen True" using early by simp
  show ?thesis
    by (rule exI[of _ seen], rule exI[of _ begins], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>s. seen s \<le> seen True"]) (simp add: late origin)
qed

lemma a_threat_to_life_can_outweigh_food_without_making_every_hurt_worse_than_every_pleasure:
  fixes rank :: "'g \<Rightarrow> nat" and forgo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes mostLoved: "rank meal < rank life" and small: "rank lesser < rank meal"
    and choice: "\<And>threat offered. forgo threat offered \<longleftrightarrow> rank offered < rank threat"
  shows "forgo life meal \<and> \<not> forgo lesser meal \<and> \<not> (\<forall>threat. forgo threat meal)"
proof -
  have giveUp: "forgo life meal" using choice[of life meal] mostLoved by simp
  have keep: "\<not> forgo lesser meal" using choice[of lesser meal] small by auto
  from giveUp keep show ?thesis by blast
qed

lemma one_grief_can_hinder_more_than_the_single_delight_weighed_against_it:
  assumes two: "joy first \<and> joy second" and different: "first \<noteq> second" and refusal: "flight s"
    and rest: "\<And>a. joy a \<Longrightarrow> accepts a" and subject: "\<And>a b. flight a \<Longrightarrow> accepts b \<Longrightarrow> impedes a b"
  shows "(\<forall>a. joy a \<longrightarrow> impedes s a) \<and> (impedes s first \<and> impedes s second) \<and>
    \<not> (\<forall>a. impedes s a \<longrightarrow> a = first)"
  using assms by blast

lemma intensification_at_the_goal_and_intensification_at_the_start_are_different_profiles:
  fixes intrinsic imposed :: "bool \<Rightarrow> nat"
  assumes towardEnd: "intrinsic False < intrinsic True" and resistance: "imposed True < imposed False"
  shows "intrinsic \<noteq> imposed \<and> \<not> (\<forall>f::bool \<Rightarrow> nat. imposed True < imposed False \<longrightarrow> f True < f False)"
proof -
  have different: "intrinsic \<noteq> imposed" using towardEnd resistance by auto
  have fails: "\<not> (intrinsic True < intrinsic False)" using towardEnd by simp
  from different fails resistance show ?thesis by blast
qed

lemma praise_for_facing_death_and_praise_within_temperance_answer_different_comparisons:
  fixes praise :: "'a \<Rightarrow> nat"
  assumes honor: "praise resistsTouch < praise standsAtDeath" and temperance: "praise enduresDiscomfort < praise resistsTouch"
  shows "praise enduresDiscomfort < praise standsAtDeath \<and>
    \<not> (\<forall>a. (a = standsAtDeath \<or> a = enduresDiscomfort) \<longrightarrow> praise resistsTouch < praise a)"
proof -
  have ranked: "praise enduresDiscomfort < praise standsAtDeath" using honor temperance by arith
  have reverse: "\<not> praise resistsTouch < praise enduresDiscomfort" using temperance by simp
  from ranked reverse show ?thesis by blast
qed

lemma complete_accord_on_the_side_of_good_can_ground_the_first_comparison_of_inclinations:
  fixes lacks retains :: "'e \<Rightarrow> 'f \<Rightarrow> bool" and flight pursuit :: nat
  assumes whole: "\<And>f. retains intact f" and damage: "privation injured"
    and opposite: "\<forall>x. privation x \<longrightarrow> lacks x due" and subject: "\<forall>x. privation x \<longrightarrow> retains x root"
    and exclusion: "\<forall>x f. lacks x f \<longrightarrow> \<not> retains x f"
    and comparison: "(\<exists>x. \<forall>f. retains x f) \<Longrightarrow> \<not> (\<exists>x. privation x \<and> (\<forall>f. \<not> retains x f)) \<Longrightarrow> flight < pursuit"
  shows "flight < pursuit"
  using a_loss_can_leave_a_real_good_in_its_subject_while_a_fitting_good_can_agree_in_every_respect[where lacks=lacks and retains=retains and intact=intact and injured=injured and privation=privation and root=root and due=due, OF whole damage opposite subject exclusion] comparison by blast

lemma sharper_sensation_of_a_hurt_is_consistent_with_intrinsically_stronger_pursuit_of_a_good:
  fixes sensible inclination :: "'g \<Rightarrow> nat"
  assumes felt: "sensible good < sensible hurt" and aim: "inclination hurt < inclination good"
  shows "(sensible good < sensible hurt \<and> inclination hurt < inclination good) \<and>
    \<not> (\<forall>x y. sensible x < sensible y \<longrightarrow> inclination x < inclination y)"
proof -
  have contrary: "\<not> inclination good < inclination hurt" using aim by simp
  from felt aim contrary show ?thesis by blast
qed


end
