theory The_Splendor_Of_Truth_And_The_Martyrs_Testimony
  imports The_Toothache_And_The_Study_Of_Scripture Contemplation_And_Its_Limits Moral_Sorrow_Remedies
begin

context Moral_Sorrow_Remedies.account
begin

lemma greater_love_of_wisdom_can_strengthen_the_relief_given_by_contemplation:
  fixes love delight relief :: "'occasion \<Rightarrow> nat"
  assumes acts: "contemplates first \<and> contemplates second" and lovers: "loves first \<and> loves second"
    and wisdom: "\<forall>t. contemplates t \<longrightarrow> loves t \<longrightarrow> pleasant t"
    and growth: "love first < love second"
    and affinity: "\<And>a b. contemplates a \<Longrightarrow> contemplates b \<Longrightarrow> love a < love b \<Longrightarrow> delight a < delight b"
    and efficacy: "\<And>a b. delight a < delight b \<Longrightarrow> relief a < relief b"
  shows "(relieves_sorrow first \<and> relieves_sorrow second) \<and> relief first < relief second"
proof -
  have a: "relieves_sorrow first" using contemplation_supports_joy[of contemplates first loves] acts lovers wisdom by blast
  have b: "relieves_sorrow second" using contemplation_supports_joy[of contemplates second loves] acts lovers wisdom by blast
  have "delight first < delight second" using acts affinity growth by blast
  with efficacy a b show ?thesis by blast
qed

end

lemma the_difficulty_of_inquiry_and_an_unwelcome_truth_supply_different_reasons_for_sorrow:
  fixes frustrated knows unwelcome grieves delights :: "'t \<Rightarrow> bool"
  assumes "frustrated search \<and> \<not> knows search" "knows discovery \<and> unwelcome discovery"
    "\<And>t. frustrated t \<Longrightarrow> grieves t" "\<And>t. knows t \<Longrightarrow> unwelcome t \<Longrightarrow> grieves t" "\<And>t. knows t \<Longrightarrow> delights t"
  shows "(grieves search \<and> \<not> knows search) \<and> (grieves discovery \<and> delights discovery) \<and> \<not> (\<forall>t. grieves t \<longrightarrow> \<not> delights t)"
  using assms by blast

lemma contemplating_a_triangle_can_please_without_its_object_commanding_any_action:
  fixes directs possesses perfects movesAppetite :: "'t \<Rightarrow> bool"
  assumes command: "directs counsel" and expected: "\<not> possesses counsel" and known: "possesses triangle"
    and speculative: "\<not> directs triangle" and truth: "\<And>t. possesses t \<Longrightarrow> perfects t"
    and goodOfAct: "\<And>t. perfects t \<Longrightarrow> movesAppetite t"
  shows "(movesAppetite triangle \<and> \<not> directs triangle) \<and> \<not> (\<forall>t. directs t \<longrightarrow> possesses t)"
  using directing_to_a_good_and_possessing_truth_in_act_have_different_conditions[where counsel=counsel and vision=triangle and directs=directs and possesses=possesses and perfected=perfects, OF command expected known truth] speculative goodOfAct by blast

lemma bearing_a_toothache_lightly_is_a_distinct_outcome_in_augustines_conditional:
  "\<exists>illuminated feels bearsLightly :: bool \<Rightarrow> bool.
    (\<forall>t. illuminated t \<longrightarrow> \<not> feels t \<or> bearsLightly t) \<and>
    (illuminated True \<and> feels True \<and> bearsLightly True) \<and>
    (\<not> illuminated False \<and> feels False \<and> \<not> bearsLightly False)"
  by (rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. True"], rule exI[of _ "\<lambda>t. t"], simp)

lemma hope_of_the_fruit_of_trial_can_sustain_joy_while_bodily_affliction_persists:
  fixes painful hopes enjoys attends aided absorbed :: "'t \<Rightarrow> bool"
  assumes torment: "painful trial" and promised: "hopes trial" and joy: "\<And>t. hopes t \<Longrightarrow> enjoys t"
    and retains: "\<forall>t. enjoys t \<longrightarrow> attends t" and helps: "\<forall>t. attends t \<longrightarrow> aided t"
    and exclusive: "\<And>t. absorbed t \<Longrightarrow> \<not> attends t"
  shows "(painful trial \<and> enjoys trial \<and> aided trial) \<and> \<not> absorbed trial"
proof -
  have delight: "enjoys trial" using joy promised by blast
  from love_of_study_can_keep_attention_from_being_wholly_absorbed_by_pain[where painful=painful and enjoys=enjoys and attends=attends and helped=aided and whollyAbsorbed=absorbed, OF torment delight retains helps exclusive] delight show ?thesis by blast
qed

lemma an_upward_overflow_alone_does_not_carry_contemplative_joy_to_sense:
  "(\<exists>flows :: bool \<Rightarrow> bool \<Rightarrow> bool. flows False True \<and> \<not> flows True False) \<and>
   (\<forall>flows :: bool \<Rightarrow> bool \<Rightarrow> bool. flows False True \<longrightarrow> (\<forall>a b. flows a b \<longrightarrow> flows b a) \<longrightarrow> flows True False)"
proof
  show "\<exists>flows :: bool \<Rightarrow> bool \<Rightarrow> bool. flows False True \<and> \<not> flows True False"
    by (rule exI[of _ "\<lambda>a b. \<not> a \<and> b"], simp)
qed blast

end
