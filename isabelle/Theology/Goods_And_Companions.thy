theory Goods_And_Companions
  imports Embodiment_And_Happiness Scriptural_Senses
begin

lemma the_table_treasure_and_kingdom_can_promise_three_spiritual_goods:
  fixes table treasure kingdom :: "'w" and joy sufficiency union :: "'g" and promised :: "'w \<Rightarrow> bool"
    and signifies :: "'w \<Rightarrow> 'g \<Rightarrow> bool" and given :: "'g \<Rightarrow> bool"
  assumes "promised table \<and> promised treasure \<and> promised kingdom"
    "signifies table joy \<and> signifies treasure sufficiency \<and> signifies kingdom union"
    "\<And>w g. promised w \<Longrightarrow> signifies w g \<Longrightarrow> given g"
  shows "given joy \<and> given sufficiency \<and> given union" using assms by blast

lemma the_instruction_of_desire_can_proceed_through_a_familiar_sensible_likeness:
  fixes g :: "'t" and spiritual :: "'t \<Rightarrow> bool" and sensible :: "'i \<Rightarrow> bool" and represents apt teaches directsDesire :: "'i \<Rightarrow> 't \<Rightarrow> bool"
  assumes images: "\<forall>t. spiritual t \<longrightarrow> (\<exists>i. sensible i \<and> represents i t)"
    and learning: "\<forall>i t. sensible i \<longrightarrow> represents i t \<longrightarrow> apt i t" and accessible: "\<And>i t. apt i t \<Longrightarrow> teaches i t"
    and gregory: "\<And>i t. teaches i t \<Longrightarrow> directsDesire i t" and goal: "spiritual g"
  shows "\<exists>i. represents i g \<and> directsDesire i g"
proof -
  have images_for: "\<forall>t. spiritual t \<longrightarrow> (\<exists>i. represents i t \<and> teaches i t)"
    by (rule a_beginner_can_be_taught_through_an_apt_image[where sensible=sensible and apt=apt]; use images learning accessible in auto)
  show ?thesis using images_for goal gregory by blast
qed

lemma a_perfection_possessed_in_its_source_need_not_be_possessed_in_every_created_bearer:
  fixes g :: "'g" and particular inSource separately needed :: "'g \<Rightarrow> bool"
  assumes gathered: "\<And>a. particular a \<Longrightarrow> inSource a" and finite: "particular g" and absent: "\<not> separately g" and necessity: "\<And>a. needed a \<Longrightarrow> separately a"
  shows "inSource g \<and> \<not> needed g \<and> \<not> (\<forall>a. particular a \<longrightarrow> separately a)"
  using sufficiency_through_a_common_source_does_not_require_possessing_each_good[where particular=particular and supported=inSource and possessed=separately and
    needed=needed and missing=g, OF gathered finite absent necessity] finite by blast

lemma fitting_presence_in_a_place_does_not_by_itself_establish_necessity:
  shows "\<exists>happy inPlace fitting :: bool \<Rightarrow> bool. happy True \<and> inPlace True \<and> fitting True \<and> \<not> (\<forall>s. happy s \<longrightarrow> inPlace s)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id], auto)

lemma the_psalmists_unique_ultimate_good_excludes_an_additional_exterior_last_object:
  fixes god :: "'g" and desiredAsLast external :: "'g \<Rightarrow> bool"
  assumes "desiredAsLast god" "\<And>g. desiredAsLast g \<Longrightarrow> g = god" "\<And>g. external g \<Longrightarrow> g \<noteq> god"
  shows "desiredAsLast god \<and> \<not> (\<exists>g. external g \<and> desiredAsLast g)" using assms by blast

lemma an_instrument_for_present_virtue_can_be_unneeded_in_final_vision:
  fixes wayfarer saint :: "'p" and g :: "'g" and blessed separated spiritual animalLife :: "'p \<Rightarrow> bool" and needs :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and external :: "'g \<Rightarrow> bool"
  assumes now: "needs wayfarer g" and states: "\<forall>x. blessed x \<longrightarrow> separated x \<or> spiritual x" and apart: "\<forall>x. separated x \<longrightarrow> \<not> animalLife x" and raised: "\<forall>x. spiritual x \<longrightarrow> \<not> animalLife x"
    and instrument: "\<forall>x y. external y \<longrightarrow> needs x y \<longrightarrow> animalLife x" and h: "blessed saint" and ext: "external g"
  shows "needs wayfarer g \<and> \<not> needs saint g \<and> wayfarer \<noteq> saint"
  using animal_instruments_and_final_vision[where blessed=blessed and separated=separated and spiritual=spiritual and animalLife=animalLife and needs=needs and external=external and p=saint and g=g,
    OF states apart raised instrument h ext] now by blast

lemma active_virtue_can_require_more_external_instruments_than_contemplation:
  fixes both additional :: "'g" and contemplative active :: "'g \<Rightarrow> bool"
  assumes "contemplative both" "\<And>g. contemplative g \<Longrightarrow> active g" "active additional" "\<not> contemplative additional"
  shows "active both \<and> (\<exists>g. active g \<and> \<not> contemplative g) \<and> \<not> (\<forall>g. active g \<longrightarrow> contemplative g)" using assms by blast

lemma glory_before_god_can_be_present_without_fame_among_many_people:
  fixes p :: "'p" and knownToGod widelyKnown glory :: "'p \<Rightarrow> bool"
  assumes "knownToGod p" "\<not> widelyKnown p" "\<And>x. knownToGod x \<Longrightarrow> glory x"
  shows "glory p \<and> \<not> (\<forall>x. glory x \<longrightarrow> widelyKnown x)" using assms by blast

lemma the_maxim_about_unshared_goods_needs_its_restriction_to_insufficiency:
  fixes god :: "'g" and full shared enjoyed :: "'g \<Rightarrow> bool"
  assumes "full god" "\<not> shared god" "enjoyed god" "\<And>g. \<not> full g \<Longrightarrow> \<not> shared g \<Longrightarrow> \<not> enjoyed g"
  shows "(\<forall>g. \<not> full g \<longrightarrow> enjoyed g \<longrightarrow> \<not> \<not> shared g) \<and> \<not> (\<forall>g. \<not> shared g \<longrightarrow> \<not> enjoyed g) \<and> full god" using assms by blast

lemma one_blessed_soul_can_love_god_and_satisfy_the_condition_to_love_every_neighbor:
  shows "\<exists>blessed lovesGod :: unit \<Rightarrow> bool. \<exists>neighbor loves :: unit \<Rightarrow> unit \<Rightarrow> bool.
    blessed () \<and> lovesGod () \<and> (\<forall>x y. lovesGod x \<longrightarrow> neighbor x y \<longrightarrow> loves x y) \<and> \<not> (\<exists>x. neighbor () x)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>x y. x \<noteq> y"], rule exI[of _ "\<lambda>_ _. True"], simp)

lemma wisdoms_communicating_every_needed_good_rules_out_a_remaining_deficiency:
  fixes p :: "'p" and contemplates wisdom :: "'p \<Rightarrow> bool" and needed possesses :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "contemplates p" "\<And>x. contemplates x \<Longrightarrow> wisdom x" "\<And>x g. wisdom x \<Longrightarrow> needed x g \<Longrightarrow> possesses x g"
  shows "\<not> (\<exists>g. needed p g \<and> \<not> possesses p g)" using assms by blast

lemma friends_can_be_the_beneficiaries_examples_and_helpers_of_good_action:
  fixes p f :: "'p" and friend benefits observes helpedBy :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and goodWorker rejoices :: "'p \<Rightarrow> bool"
  assumes "friend p f" "goodWorker f" "\<And>x y. friend x y \<Longrightarrow> benefits x y" "\<And>x y. friend x y \<Longrightarrow> goodWorker y \<Longrightarrow> observes x y"
    "\<And>x y. observes x y \<Longrightarrow> goodWorker y \<Longrightarrow> rejoices x" "\<And>x y. friend x y \<Longrightarrow> helpedBy x y"
  shows "benefits p f \<and> rejoices p \<and> helpedBy p f" using assms by blast

lemma the_company_of_a_friend_can_add_joy_without_supplying_a_missing_good:
  fixes p f :: "'p" and happy full lacks needsFriends :: "'p \<Rightarrow> bool" and friend jointJoy :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes divine: "\<forall>x. happy x \<longrightarrow> full x" and perfection: "\<forall>x. full x \<longrightarrow> \<not> lacks x" and need: "\<forall>x. needsFriends x \<longrightarrow> lacks x"
    and blessed: "happy p" and company: "friend p f" and sharing: "\<And>x y. happy x \<Longrightarrow> friend x y \<Longrightarrow> jointJoy x y"
  shows "jointJoy p f \<and> \<not> needsFriends p"
  using fullness_suffices_without_companions[where happy=happy and full=full and lacksGood=lacks and dependsOnFriends=needsFriends and p=p,
    OF divine perfection need blessed] sharing blessed company by blast

end
