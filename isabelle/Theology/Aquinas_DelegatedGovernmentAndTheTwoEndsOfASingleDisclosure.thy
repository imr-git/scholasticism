theory Aquinas_DelegatedGovernmentAndTheTwoEndsOfASingleDisclosure
  imports Aquinas_TheTruthOfAnUtteranceAndItsDirectionToGod Knowing_That_God_Is
begin

lemma a_jurisdiction_that_includes_restraining_an_act_need_not_enlighten_the_subject_in_every_exercise:
  fixes restraint :: "'act"
    and limits governs enlightens :: "'act \<Rightarrow> bool"
  assumes "limits restraint"
    "\<forall> x. limits x \<longrightarrow> governs x"
    "\<not> enlightens restraint"
  shows "(governs restraint \<and> \<not> enlightens restraint) \<and> \<not> (\<forall> x. governs x \<longrightarrow> enlightens x)"
  using assms by blast

lemma the_subjects_bad_act_implies_the_superiors_negligence_only_with_a_duty_to_prevent_that_act:
  fixes permitted :: "'act"
    and wrongful underAuthority mustPrevent negligent :: "'act \<Rightarrow> bool"
  assumes "wrongful permitted \<and> underAuthority permitted"
    "\<not> mustPrevent permitted"
    "\<forall> x. negligent x \<longrightarrow> mustPrevent x"
  shows "(wrongful permitted \<and> underAuthority permitted \<and> \<not> negligent permitted) \<and> \<not> (\<forall> x. wrongful x \<longrightarrow> underAuthority x \<longrightarrow> negligent x)"
  using assms by blast

lemma a_higher_natural_grade_in_one_of_the_fallen_refutes_a_universal_natural_ranking_only:
  fixes faithful fallen :: "'spirit"
    and holy rebellious :: "'spirit \<Rightarrow> bool"
    and rank :: "'spirit \<Rightarrow> nat"
  assumes "holy faithful \<and> rebellious fallen"
    "rank faithful < rank fallen"
  shows "(\<exists> x y. holy x \<and> rebellious y \<and> rank x < rank y) \<and> \<not> (\<forall> x y. holy x \<longrightarrow> rebellious y \<longrightarrow> rank y \<le> rank x)"
  using assms by (meson not_le)

lemma the_government_of_a_fallen_rational_spirit_through_a_just_rational_spirit_remains_under_the_creator_in_augustines_series:
  fixes god holy fallen :: "'being"
    and governs :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and rational just :: "'being \<Rightarrow> bool"
  assumes "rational holy \<and> rational fallen"
    "just holy \<and> \<not> just fallen"
    "governs god holy"
    "\<forall> a b. rational a \<longrightarrow> rational b \<longrightarrow> just a \<longrightarrow> \<not> just b \<longrightarrow> governs a b"
    "\<forall> a b c. governs a b \<longrightarrow> governs b c \<longrightarrow> governs a c"
  shows "(governs holy fallen \<and> governs god holy \<and> governs god fallen) \<and> holy \<noteq> fallen"
  using assms by metis

lemma gregorys_restraining_office_prevents_the_full_extent_of_a_hostile_aim_without_requiring_the_cessation_of_all_trials:
  fixes trial :: "'trial"
    and desired actual :: "'trial \<Rightarrow> nat"
  assumes "0 < actual trial"
    "actual trial < desired trial"
  shows "(0 < actual trial \<and> actual trial < desired trial) \<and> \<not> (\<forall> x. actual x < desired x \<longrightarrow> actual x = 0)"
  using assms by auto

lemma participation_in_the_divine_end_can_ground_authority_over_a_subject_who_has_more_natural_power:
  fixes holy fallen :: "'spirit"
    and enjoys :: "'spirit \<Rightarrow> bool"
    and exceeds governs :: "'spirit \<Rightarrow> 'spirit \<Rightarrow> bool"
    and power :: "'spirit \<Rightarrow> nat"
  assumes "enjoys holy"
    "\<not> enjoys fallen"
    "\<forall> a b. enjoys a \<longrightarrow> \<not> enjoys b \<longrightarrow> exceeds a b"
    "\<forall> a b. exceeds a b \<longrightarrow> governs a b"
    "power holy < power fallen"
  shows "(governs holy fallen \<and> power holy < power fallen) \<and> \<not> (\<forall> a b. governs a b \<longrightarrow> power b \<le> power a)"
  using angelic_governance_follows_participation_in_the_divine_end[where holy=holy and fallen=fallen and enjoysGod=enjoys and exceedsInPerfection=exceeds and governs=governs, OF assms(1-4)] assms(5) by (meson not_le)

lemma the_same_sentence_can_be_illuminating_in_the_revealers_direction_and_received_for_a_contrary_end:
  fixes revealer hearer :: "'role"
    and order :: "'message"
    and received directs illumes :: "'role \<Rightarrow> 'message \<Rightarrow> bool"
  assumes "received revealer order \<and> received hearer order"
    "directs revealer order \<and> \<not> directs hearer order"
    "\<forall> a m. illumes a m \<longleftrightarrow> received a m \<and> directs a m"
  shows "(illumes revealer order \<and> \<not> illumes hearer order) \<and> revealer \<noteq> hearer \<and> \<not> (\<forall> a b m. received a m \<longrightarrow> received b m \<longrightarrow> illumes a m \<longrightarrow> illumes b m)"
  using assms by metis

lemma permission_of_a_particular_evil_for_a_further_good_excludes_a_universal_duty_of_ministers_to_prevent_every_harm:
  fixes evil permitted blocks :: "'event \<Rightarrow> bool"
    and good :: "'good \<Rightarrow> bool"
    and canDraw :: "'event \<Rightarrow> 'good \<Rightarrow> bool"
  assumes "\<exists> e. evil e \<and> permitted e"
    "\<forall> e. permitted e \<longrightarrow> evil e \<longrightarrow> (\<exists> g. good g \<and> canDraw e g)"
    "\<forall> e. permitted e \<longrightarrow> \<not> blocks e"
  shows "(\<exists> e g. evil e \<and> good g \<and> canDraw e g \<and> \<not> blocks e) \<and> \<not> (\<forall> e. evil e \<longrightarrow> blocks e)"
  proof -
  have p: "\<And>e. permitted e \<Longrightarrow> evil e \<Longrightarrow> \<exists>g. good g \<and> canDraw e g" using assms(2) by blast
  note h = permission_of_an_evil_can_satisfy_the_condition_of_good_providence[where evil=evil and permitted=permitted and good=good and can_draw=canDraw, OF assms(1) p]
  from h assms(3) show ?thesis by blast
qed

lemma the_authority_of_divine_justice_can_reverse_the_comparison_of_natural_power_without_reversing_the_natural_ranks:
  fixes holy fallen :: "'spirit"
    and natural delegated :: "'spirit \<Rightarrow> nat"
    and judges :: "'spirit \<Rightarrow> 'spirit \<Rightarrow> bool"
  assumes "natural holy < natural fallen"
    "natural fallen < delegated holy"
    "\<forall> a b. natural b < delegated a \<longrightarrow> judges a b"
  shows "(natural holy < delegated holy \<and> judges holy fallen) \<and> \<not> (\<forall> a b. judges a b \<longrightarrow> natural b \<le> natural a)"
  using assms by (meson less_trans not_le)

lemma judging_every_salvific_question_correctly_leaves_open_a_different_subject_outside_the_scope_of_the_pauline_commentary:
  fixes act spiritual outside :: "'matter"
    and ethical salvific judges defaultOpen :: "'matter \<Rightarrow> bool"
  assumes "ethical act \<and> salvific spiritual"
    "\<not> ethical outside \<and> \<not> salvific outside"
    "\<forall> x. ethical x \<longrightarrow> judges x"
    "\<forall> x. salvific x \<longrightarrow> judges x"
    "defaultOpen outside \<and> \<not> judges outside"
  shows "(judges act \<and> judges spiritual \<and> defaultOpen outside) \<and> \<not> (\<forall> x. judges x) \<and> \<not> (\<forall> x. ethical x \<or> salvific x)"
  using assms by blast

end
