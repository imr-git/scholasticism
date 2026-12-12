theory Execution_Consequences_And_Moral_Unity
  imports Moral_Exterior
begin

lemma inability_alone_can_hide_a_complete_will_without_diminishing_its_reward_or_penalty:
  fixes a :: "'case"
    and ready blocked omitted involuntary losesReward losesPenalty :: "'case \<Rightarrow> bool"
  assumes complete: "ready a"
    and impediment: "blocked a"
    and precludes: "(\<forall> x. blocked x \<longrightarrow> omitted x)"
    and simple: "(\<forall> x. ready x \<longrightarrow> blocked x \<longrightarrow> involuntary x)"
    and noLoss: "(\<forall> x. involuntary x \<longrightarrow> \<not> losesReward x \<and> \<not> losesPenalty x)"
  shows "(omitted a \<and> ready a) \<and> (\<not> losesReward a \<and> \<not> losesPenalty a) \<and> \<not> ((\<forall> x. omitted x \<longrightarrow> \<not> ready x))"
proof -
 have guard: "\<not> losesReward a" by (rule involuntary_failure_to_execute[where ready=ready and prevented=blocked and involuntaryLoss=involuntary and a=a, OF complete impediment simple], use noLoss in blast)
 show ?thesis using guard complete impediment simple noLoss precludes by blast
qed

datatype volition_record =
  RecordVolition (volitional_occasions: nat) (volitional_duration: nat) (volitional_intensity: nat)

lemma number_duration_and_intensity_can_each_vary_with_the_other_two_fixed:
  "\<exists>b r p i :: volition_record. (volitional_occasions r > volitional_occasions b \<and> volitional_duration r = volitional_duration b \<and> volitional_intensity r = volitional_intensity b)
  \<and> (volitional_occasions p = volitional_occasions b \<and> volitional_duration p > volitional_duration b \<and> volitional_intensity p = volitional_intensity b)
  \<and> (volitional_occasions i = volitional_occasions b \<and> volitional_duration i = volitional_duration b \<and> volitional_intensity i > volitional_intensity b)"
  apply (rule exI[where x="RecordVolition 1 1 1"])
  apply (rule exI[where x="RecordVolition 2 1 1"])
  apply (rule exI[where x="RecordVolition 1 2 1"])
  apply (rule exI[where x="RecordVolition 1 1 2"])
  by simp

lemma the_opportunity_to_execute_tests_readiness_and_actual_execution_attains_the_chosen_terminus:
  fixes able idle :: "'case"
    and ready occasion executes reaches :: "'case \<Rightarrow> bool"
  assumes settled: "ready able"
    and canAct: "occasion able \<and> occasion idle"
    and idleOmission: "\<not> executes idle"
    and readiness: "(\<forall> x. ready x \<longrightarrow> occasion x \<longrightarrow> executes x)"
    and fulfilment: "(\<forall> x. executes x \<longrightarrow> reaches x)"
  shows "(executes able \<and> reaches able) \<and> \<not> ready idle"
using assms by blast

lemma derivation_from_the_end_leaves_room_for_the_distinct_good_of_the_chosen_matter:
  fixes choice deed :: "'act"
    and aim matter :: "'ground"
    and under :: "'act \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes distinct: "aim \<noteq> matter"
    and endChoice: "under choice aim"
    and derives: "under choice aim \<longrightarrow> under deed aim"
    and fit: "under deed matter"
    and objectChosen: "under deed matter \<longrightarrow> under choice matter"
  shows "(under choice aim \<and> under deed aim) \<and> (under choice matter \<and> under deed matter) \<and> \<not> ((\<forall> g. under deed g \<longrightarrow> g = aim))"
using assms by metis

lemma foreseeing_a_consequence_and_its_flowing_from_the_kind_of_deed_suffice_in_different_cases:
  fixes anticipated customary unusual :: "'event"
    and foreseen ordinary incidental counts :: "'event \<Rightarrow> bool"
  assumes anticipation: "foreseen anticipated"
    and normal: "\<not> foreseen customary \<and> ordinary customary"
    and rare: "\<not> foreseen unusual \<and> incidental unusual"
    and kinds: "(\<forall> x. incidental x \<longrightarrow> \<not> ordinary x)"
    and fromChoice: "(\<forall> x. foreseen x \<longrightarrow> counts x)"
    and fromKind: "(\<forall> x. ordinary x \<longrightarrow> counts x)"
    and necessary: "(\<forall> x. counts x \<longrightarrow> foreseen x \<or> ordinary x)"
  shows "(counts anticipated \<and> counts customary \<and> \<not> counts unusual) \<and> \<not> ((\<forall> x. counts x \<longrightarrow> foreseen x))"
proof -
 have unseen: "\<not> foreseen unusual" and byChance: "incidental unusual" using rare by blast+
 have chance: "\<not> counts unusual" by (rule foreseen_regular_and_accidental_outcomes[where affects=counts and foreseen=foreseen and regular=ordinary and accidental=incidental and e=unusual, OF necessary kinds unseen byChance])
 show ?thesis using chance anticipation normal fromChoice fromKind by blast
qed

lemma foreseeing_possible_evils_and_still_choosing_their_cause_exhibits_a_graver_disorder:
  fixes person :: "'agent"
    and harm :: "'event"
    and foresees :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
    and continues graver :: "'agent \<Rightarrow> bool"
    and occurs :: "'event \<Rightarrow> bool"
  assumes warning: "foresees person harm"
    and persists: "continues person"
    and possibleOnly: "\<not> occurs harm"
    and disorder: "(\<forall> a e. foresees a e \<longrightarrow> continues a \<longrightarrow> graver a)"
  shows "graver person \<and> \<not> ((\<forall> a e. graver a \<longrightarrow> foresees a e \<longrightarrow> occurs e))"
using assms by blast

lemma the_preachers_fruit_can_count_without_an_express_aim_and_intention_gives_a_second_ground:
  fixes aimed other :: "'fruit"
    and proper intended credited directed :: "'fruit \<Rightarrow> bool"
  assumes effects: "proper aimed \<and> proper other"
    and intents: "intended aimed \<and> \<not> intended other"
    and ordinaryFruit: "(\<forall> x. proper x \<longrightarrow> credited x)"
    and endOfWork: "(\<forall> x. intended x \<longrightarrow> directed x)"
  shows "(credited aimed \<and> directed aimed \<and> credited other) \<and> \<not> ((\<forall> x. credited x \<longrightarrow> intended x))"
using assms by blast

lemma the_warning_about_the_ox_and_its_known_habit_supply_two_grounds_of_imputation:
  fixes warned unconfined habitual death :: "bool"
    and foreseen ordinary imputable :: "bool"
  assumes facts: "warned \<and> unconfined \<and> habitual \<and> death"
    and notice: "warned \<longrightarrow> habitual \<longrightarrow> foreseen"
    and danger: "habitual \<longrightarrow> unconfined \<longrightarrow> ordinary"
    and reckoning: "foreseen \<longrightarrow> ordinary \<longrightarrow> death \<longrightarrow> imputable"
  shows "(foreseen \<and> ordinary) \<and> imputable"
using assms by blast

lemma a_sacramental_impediment_can_vary_with_the_event_while_the_fault_is_held_fixed:
  fixes fatal spared :: "'case"
    and death impeded :: "'case \<Rightarrow> bool"
    and fault :: "'case \<Rightarrow> 'grade"
  assumes outcomes: "death fatal \<and> \<not> death spared"
    and obstacle: "(\<forall> c. impeded c \<longleftrightarrow> death c)"
    and same: "fault fatal = fault spared"
  shows "(impeded fatal \<and> \<not> impeded spared) \<and> \<not> ((\<forall> x y. fault x = fault y \<longrightarrow> (impeded x \<longleftrightarrow> impeded y)))"
using assms by blast

lemma misused_alms_and_patient_endurance_preserve_the_original_agents_opposite_moral_descriptions:
  fixes gift misuse injury patience :: "'deed"
    and good :: "'deed \<Rightarrow> bool"
    and follows :: "'deed \<Rightarrow> 'deed \<Rightarrow> bool"
  assumes alms: "good gift \<and> \<not> good misuse \<and> follows misuse gift"
    and wrong: "\<not> good injury \<and> good patience \<and> follows patience injury"
  shows "\<not> ((\<forall> x y. follows y x \<longrightarrow> good y \<longrightarrow> good x)) \<and> \<not> ((\<forall> x y. follows y x \<longrightarrow> \<not> good y \<longrightarrow> \<not> good x))"
using assms by blast

lemma changing_from_vainglory_to_worship_on_the_same_walk_changes_its_moral_description:
  fixes early late :: "'stage"
    and walk :: "'motion"
    and vain worship :: "'aim"
    and motion :: "'stage \<Rightarrow> 'motion"
    and aim :: "'stage \<Rightarrow> 'aim"
  assumes continuous: "motion early = walk \<and> motion late = walk"
    and turn: "aim early = vain \<and> aim late = worship"
    and opposed: "vain \<noteq> worship"
  shows "(motion early = motion late \<and> aim early \<noteq> aim late) \<and> \<not> ((\<exists>f. (\<forall> s. aim s = f (motion s))))"
proof -
 have split: "motion early = motion late \<and> aim early \<noteq> aim late" by (rule natural_and_moral_unity[where physical=motion and kind=aim and early=early and late=late and walk=walk and good=vain and bad=worship, OF continuous turn opposed])
 show ?thesis using split by metis
qed

lemma opposites_exclude_each_other_at_one_moral_act_while_one_event_can_involve_two_wills:
  fixes suffering infliction :: "'act"
    and eventOf :: "'act \<Rightarrow> 'event"
    and good evil :: "'act \<Rightarrow> bool"
  assumes oneEvent: "eventOf suffering = eventOf infliction"
    and volitions: "good suffering \<and> evil infliction"
    and contrary: "(\<forall> a. good a \<longrightarrow> \<not> evil a)"
  shows "(suffering \<noteq> infliction \<and> eventOf suffering = eventOf infliction) \<and> \<not> ((\<exists> a. good a \<and> evil a))"
using assms by blast

lemma a_good_command_and_an_ill_willed_execution_can_share_the_same_work:
  fixes order execution :: "'contribution"
    and work :: "'contribution \<Rightarrow> 'work"
    and upright illWilled :: "'contribution \<Rightarrow> bool"
  assumes same: "work order = work execution"
    and wills: "upright order \<and> illWilled execution"
    and exclusive: "(\<forall> c. upright c \<longrightarrow> \<not> illWilled c)"
  shows "(illWilled execution \<and> \<not> illWilled order) \<and> \<not> ((\<forall> x y. work x = work y \<longrightarrow> illWilled y \<longrightarrow> illWilled x))"
using assms by blast

end
