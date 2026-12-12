theory Why_The_Word_Restores
  imports Lombard_Assumption_And_Complete_Humanity_Arguments Assuming_Person Adoption_And_The_Natural_Son
begin

lemma removing_one_occasion_of_error_does_not_remove_every_possible_misreading:
  fixes actual alternative :: "'order"
    and inferiority incapacity :: "'error"
    and mayMisread :: "'order \<Rightarrow> 'error \<Rightarrow> bool"
  assumes arian: "mayMisread actual inferiority"
    and granted: "\<not> mayMisread alternative inferiority"
    and other: "mayMisread alternative incapacity"
  shows "inferiority \<noteq> incapacity \<and> ((\<exists> e. mayMisread actual e)) \<and> ((\<exists> e. mayMisread alternative e)) \<and> \<not> ((\<not> mayMisread alternative inferiority) \<longrightarrow> (\<forall> e. \<not> mayMisread alternative e))"
using assms by blast

lemma giving_victory_to_the_previously_defeated_preserves_the_subject_of_restoration:
  fixes vanquished substitute :: "'bearer"
    and before after :: "'stage"
    and defeated victorious :: "'stage \<Rightarrow> 'bearer \<Rightarrow> bool"
  assumes loss: "defeated before vanquished"
    and reversal: "victorious after vanquished"
    and distinct: "substitute \<noteq> vanquished"
  shows "((\<exists> x. defeated before x \<and> victorious after x)) \<and> \<not> ((\<forall> x. victorious after x \<longrightarrow> x = substitute))"
using assms by blast

lemma the_recovered_image_bearer_and_the_artisans_exemplar_preserve_two_relations_in_repair:
  fixes word :: "'agent"
    and human :: "'creature"
    and createsThrough recovers :: "'agent \<Rightarrow> 'creature \<Rightarrow> bool"
    and carriesLamp :: "'agent \<Rightarrow> bool"
    and lost marked :: "'creature \<Rightarrow> bool"
    and repairNorm :: "'creature \<Rightarrow> 'agent \<Rightarrow> bool"
    and restoresByExemplar :: "'agent \<Rightarrow> 'creature \<Rightarrow> bool"
  assumes creation: "createsThrough word human"
    and image: "marked human"
    and loss: "lost human"
    and lamp: "(\<forall> p. carriesLamp p \<longrightarrow> p = word)"
    and finding: "(\<exists> p. carriesLamp p \<and> recovers p human)"
    and exemplar: "(\<forall> w c. createsThrough c w \<longrightarrow> repairNorm w c)"
    and craft: "(\<forall> c w. repairNorm w c \<longrightarrow> lost w \<longrightarrow> restoresByExemplar c w)"
  shows "((\<exists> p. carriesLamp p \<and> createsThrough p human \<and> recovers p human)) \<and> marked human \<and> repairNorm human word \<and> restoresByExemplar word human"
proof -
  have found: "(\<exists> p. carriesLamp p \<and> createsThrough p human \<and> recovers p human)"
    using the_wisdom_through_whom_the_lost_image_bearer_was_made_is_the_one_who_recovers_it[where wisdom=word and human=human and createsThrough=createsThrough and marked=marked and lost=lost and carriesLamp=carriesLamp and recovers=recovers, OF creation image loss lamp finding] by blast
  have norm: "repairNorm human word \<and> restoresByExemplar word human"
    by (rule the_form_of_making_can_guide_restoration[where made_by="\<lambda>w c. createsThrough c w" and work=human and word=word and damaged=lost and norm_for_repair=repairNorm and repairs=restoresByExemplar, OF creation loss exemplar[rule_format] craft[rule_format]])
  show ?thesis using found image norm by blast
qed

lemma participation_in_the_teachers_word_does_not_by_itself_establish_personal_union:
  fixes learner :: "'person"
    and word :: "'word"
    and receives participates personallyUnited :: "'person \<Rightarrow> 'word \<Rightarrow> bool"
    and growsInWisdom :: "'person \<Rightarrow> bool"
  assumes lesson: "receives learner word"
    and participation: "(\<forall> x w. receives x w \<longrightarrow> participates x w)"
    and instruction: "(\<forall> x. participates x word \<longrightarrow> growsInWisdom x)"
    and ordinaryLearner: "\<not> personallyUnited learner word"
  shows "growsInWisdom learner \<and> \<not> ((\<forall> x. participates x word \<longrightarrow> personallyUnited x word))"
using assms by blast

lemma conformity_orders_an_adoptive_heir_to_the_natural_son_while_distinguishing_their_filiation:
  fixes son child :: "'person"
    and ordained conformed adopted heir natural :: "'person \<Rightarrow> bool"
    and likeSon :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes decree: "ordained child"
    and pattern: "(\<forall> c. ordained c \<longrightarrow> conformed c)"
    and adoption: "(\<forall> c. conformed c \<longrightarrow> adopted c)"
    and inheritance: "(\<forall> c. adopted c \<longrightarrow> heir c)"
    and byNature: "natural son"
    and likeness: "(\<forall> x. adopted x \<longrightarrow> likeSon x son)"
    and participation: "(\<forall> x. adopted x \<longrightarrow> \<not> natural x)"
  shows "heir child \<and> likeSon child son \<and> son \<noteq> child"
proof -
  have route: "\<forall> c. ordained c \<longrightarrow> adopted c \<and> heir c"
    by (rule filiation_as_the_pattern_for_adoption[where ordained=ordained and conformed=conformed and adopted=adopted and heir=heir, OF pattern[rule_format] adoption[rule_format] inheritance[rule_format]])
  have gift: "adopted child" and estate: "heir child" using route decree by blast+
  from communication_of_a_perfection_does_not_require_a_deficiency_in_the_giver[where son=son and recipient=child and adopted=adopted and natural=natural and likeSon=likeSon, OF byNature gift likeness participation] estate show ?thesis by blast
qed

lemma the_disordered_pursuit_of_knowledge_and_a_return_through_wisdom_can_concern_the_same_knower:
  fixes temptation instruction :: "'pursuit"
    and human :: "'person"
    and seeks :: "'person \<Rightarrow> 'pursuit \<Rightarrow> bool"
    and disordered wise :: "'pursuit \<Rightarrow> bool"
    and turnsAway ledBack :: "'person \<Rightarrow> 'pursuit \<Rightarrow> bool"
  assumes fall: "seeks human temptation"
    and disorder: "disordered temptation"
    and lesson: "seeks human instruction"
    and wisdom: "wise instruction"
    and rightOrder: "(\<forall> p. wise p \<longrightarrow> \<not> disordered p)"
    and alienation: "(\<forall> x p. seeks x p \<longrightarrow> disordered p \<longrightarrow> turnsAway x p)"
    and remedy: "(\<forall> x p. seeks x p \<longrightarrow> wise p \<longrightarrow> ledBack x p)"
  shows "turnsAway human temptation \<and> ledBack human instruction \<and> temptation \<noteq> instruction \<and> \<not> ((\<forall> p. seeks human p \<longrightarrow> disordered p))"
using assms by blast

lemma recreation_can_repeat_the_order_of_creation_from_the_father_through_the_word:
  fixes first newCreation :: "'work"
    and father word :: "'person"
    and fromPower throughWord :: "'work \<Rightarrow> 'person \<Rightarrow> bool"
    and isPattern :: "'work \<Rightarrow> 'work \<Rightarrow> bool"
  assumes original: "fromPower first father"
    and through: "throughWord first word"
    and different: "first \<noteq> newCreation"
    and analogy: "isPattern first newCreation"
    and order: "(\<forall> a b. isPattern a b \<longrightarrow> fromPower a father \<longrightarrow> throughWord a word \<longrightarrow> fromPower b father \<and> throughWord b word)"
  shows "((\<exists> a. (\<exists> b. a \<noteq> b \<and> fromPower a father \<and> throughWord a word \<and> fromPower b father \<and> throughWord b word))) \<and> \<not> (fromPower newCreation father \<longrightarrow> \<not> throughWord newCreation word)"
using assms by blast

lemma remission_through_the_spirit_as_gift_is_compatible_with_the_incarnation_of_the_giver:
  fixes father son spirit :: "'person"
    and sinner :: "'recipient"
    and giftOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and forgivenThrough :: "'recipient \<Rightarrow> 'person \<Rightarrow> bool"
    and incarnate :: "'person \<Rightarrow> bool"
  assumes fromFather: "giftOf spirit father"
    and fromSon: "giftOf spirit son"
    and remission: "forgivenThrough sinner spirit"
    and giver: "incarnate son"
    and personal: "(\<forall> p. incarnate p \<longrightarrow> p = son)"
    and distinct: "spirit \<noteq> son"
  shows "((\<exists> g. giftOf g father \<and> giftOf g son \<and> forgivenThrough sinner g)) \<and> incarnate son \<and> \<not> (forgivenThrough sinner spirit \<longrightarrow> incarnate spirit)"
using assms by blast

lemma an_exemplary_likeness_received_mutably_can_be_ordered_to_stable_perfection_through_personal_union:
  fixes human other :: "'creature"
    and word :: "'word"
    and participates personallyUnited :: "'creature \<Rightarrow> 'word \<Rightarrow> bool"
    and mutable orderedToStability :: "'creature \<Rightarrow> bool"
  assumes made: "participates human word"
    and common: "participates other word"
    and originalMode: "(\<forall> x. participates x word \<longrightarrow> mutable x)"
    and unionWithHumanity: "personallyUnited human word"
    and endOfUnion: "(\<forall> x. personallyUnited x word \<longrightarrow> orderedToStability x)"
    and ordinaryCase: "\<not> personallyUnited other word"
  shows "mutable human \<and> orderedToStability human \<and> \<not> ((\<forall> x. participates x word \<longrightarrow> personallyUnited x word))"
using assms by blast

end
