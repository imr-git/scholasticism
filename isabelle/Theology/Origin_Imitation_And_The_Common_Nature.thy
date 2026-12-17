theory Origin_Imitation_And_The_Common_Nature
  imports Moral_Original_Transmission Lombard_Ancestral_Disorder_Arguments
begin

lemma the_argument_from_adam_and_the_devil_requires_the_two_readings_to_exhaust_the_alternatives:
  fixes adam devil :: "'person"
    and namedSource :: "'person \<Rightarrow> bool"
    and byImitation byOrigin :: "bool"
  assumes paul: "namedSource adam"
    and exemplar: "byImitation \<longrightarrow> namedSource devil"
    and uniqueness: "(\<forall> x y. namedSource x \<longrightarrow> namedSource y \<longrightarrow> x = y)"
    and distinct: "adam \<noteq> devil"
    and alternatives: "byImitation \<or> byOrigin"
  shows "\<not> byImitation \<and> byOrigin"
proof -
  have excluded: "\<not> byImitation" by (rule pauls_choice_of_adam_conflicts_with_the_prince_augustine_expects_on_an_imitation_only_reading[where adam=adam and devil=devil and namedPrince=namedSource and imitationOnly=byImitation, OF paul exemplar uniqueness distinct])
  show ?thesis using excluded alternatives by blast
qed

lemma being_born_with_a_condition_supplies_no_personal_volition_of_that_condition:
  fixes child :: "'person"
    and bornWith personallyWilled personallyBlamed :: "'person \<Rightarrow> bool"
  assumes birth: "bornWith child"
    and involuntary: "\<not> personallyWilled child"
    and blameRequiresWill: "(\<forall> p. personallyBlamed p \<longrightarrow> personallyWilled p)"
  shows "(bornWith child \<and> \<not> personallyBlamed child) \<and> \<not> ((\<forall> p. bornWith p \<longrightarrow> personallyBlamed p))"
using assms by blast

lemma the_inherited_disorder_and_participation_in_a_head_do_not_make_the_child_the_author_of_the_act:
  fixes first child :: "'person"
    and nature :: "'nature"
    and receives :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and deprived :: "'nature \<Rightarrow> bool"
    and inherited personalAct headAct :: "'person \<Rightarrow> bool"
    and memberOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and throughHead :: "'person \<Rightarrow> bool"
  assumes generation: "receives child nature"
    and firstLoss: "deprived nature"
    and propagation: "(\<forall> p n. receives p n \<longrightarrow> deprived n \<longrightarrow> inherited p)"
    and headWilled: "headAct first"
    and membership: "memberOf child first"
    and headship: "(\<forall> p h. memberOf p h \<longrightarrow> headAct h \<longrightarrow> inherited p \<longrightarrow> throughHead p)"
    and noPersonalAct: "\<not> personalAct child"
  shows "inherited child \<and> throughHead child \<and> \<not> personalAct child"
proof -
  have received: "inherited child" by (rule the_disorder_of_shared_nature_reaches_its_recipients[where p=child and humanNature=nature and receives=receives and deprived=deprived and inheritsDefect=inherited, OF generation firstLoss propagation])
  show ?thesis using received headship membership headWilled noPersonalAct by blast
qed

lemma ezekiels_exclusion_of_punishment_for_anothers_fault_leaves_the_case_of_actual_participation_open:
  fixes justSon participant :: "'person"
    and shares punishedForFathersFault :: "'person \<Rightarrow> bool"
  assumes prophet: "(\<forall> p. \<not> shares p \<longrightarrow> \<not> punishedForFathersFault p)"
    and justCase: "\<not> shares justSon"
    and shared: "shares participant"
  shows "\<not> punishedForFathersFault justSon \<and> \<not> ((\<forall> p. \<not> shares p))"
using assms by blast

lemma a_moving_cause_can_dispose_toward_a_rational_soul_without_producing_that_soul:
  fixes origin :: "'cause"
    and child :: "'person"
    and generates prepares directlyCausesSoul :: "'cause \<Rightarrow> 'person \<Rightarrow> bool"
    and receivesHumanNature :: "'person \<Rightarrow> bool"
  assumes generation: "generates origin child"
    and disposition: "(\<forall> c p. generates c p \<longrightarrow> prepares c p)"
    and creation: "\<not> directlyCausesSoul origin child"
    and communication: "(\<forall> c p. generates c p \<longrightarrow> prepares c p \<longrightarrow> receivesHumannature p)"
  shows "receivesHumannature child \<and> prepares origin child \<and> \<not> ((\<forall> c p. prepares c p \<longrightarrow> directlyCausesSoul c p))"
using assms by blast

lemma what_communicates_a_nature_need_not_itself_be_a_subject_of_moral_fault:
  fixes source :: "'source"
    and child :: "'person"
    and communicates :: "'source \<Rightarrow> 'person \<Rightarrow> bool"
    and activeRational bearsFault :: "'source \<Rightarrow> bool"
    and inheritsCondition :: "'person \<Rightarrow> bool"
  assumes origin: "communicates source child"
    and notRational: "\<not> activeRational source"
    and faculty: "(\<forall> x. bearsFault x \<longrightarrow> activeRational x)"
    and transmission: "(\<forall> s p. communicates s p \<longrightarrow> inheritsCondition p)"
  shows "inheritsCondition child \<and> \<not> bearsFault source \<and> \<not> ((\<forall> s p. communicates s p \<longrightarrow> bearsFault s))"
using assms by blast

lemma power_in_generation_and_maturity_in_the_individual_can_have_different_orders:
  fixes mature generative :: "'stage"
    and moreMature :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
    and principleOfPropagation :: "'stage \<Rightarrow> bool"
  assumes maturity: "moreMature mature generative"
    and propagates: "principleOfboolagation generative"
    and fixedToPerson: "\<not> principleOfboolagation mature"
  shows "\<not> ((\<forall> x y. moreMature x y \<longrightarrow> principleOfboolagation y \<longrightarrow> principleOfboolagation x))"
using assms by blast

lemma a_members_deed_is_voluntary_under_the_will_moving_the_whole:
  fixes member :: "'member"
    and agent :: "'person"
    and belongs moves :: "'person \<Rightarrow> 'member \<Rightarrow> bool"
    and wills :: "'person \<Rightarrow> bool"
    and memberWills imputedAsMember :: "'member \<Rightarrow> bool"
  assumes part: "belongs agent member"
    and motion: "moves agent member"
    and choice: "wills agent"
    and noSeparateWill: "\<not> memberWills member"
    and attribution: "(\<forall> p m. belongs p m \<longrightarrow> moves p m \<longrightarrow> wills p \<longrightarrow> imputedAsMember m)"
  shows "imputedAsMember member \<and> \<not> ((\<forall> m. imputedAsMember m \<longrightarrow> memberWills m))"
using assms by blast

end
