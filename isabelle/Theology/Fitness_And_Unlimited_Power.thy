theory Fitness_And_Unlimited_Power
  imports Assumable_Nature Aquinas_ImageAndInnocence Why_The_Word_Restores
begin

lemma the_full_range_of_divine_power_is_compatible_with_one_kind_meeting_both_grounds_of_fitness:
  fixes reaches needsRepair withinPower :: "created_kind \<Rightarrow> bool"
  assumes image: "reaches Human" and wound: "needsRepair Human"
    and traceOnly: "\<not> reaches Irrational" and noRemedialNeed: "\<not> needsRepair Angelic"
    and power: "\<forall>k. withinPower k"
  shows "(\<forall>k. (reaches k \<and> needsRepair k) = (k = Human)) \<and> (\<exists>k. withinPower k \<and> \<not> (reaches k \<and> needsRepair k))"
proof -
  have test: "\<forall>k. (reaches k \<and> needsRepair k) = (k = Human)"
    by (rule only_human_nature_meets_both_conditions[where reaches=reaches and needs_repair=needsRepair, OF image wound traceOnly noRemedialNeed])
  show ?thesis using test power traceOnly by blast
qed

lemma incurable_by_the_subjects_own_principles_can_be_true_even_when_a_higher_cause_can_heal:
  fixes illness :: "'condition"
    and higher :: "'cause"
    and proper :: "'cause \<Rightarrow> 'condition \<Rightarrow> bool"
    and canHeal :: "'cause \<Rightarrow> 'condition \<Rightarrow> bool"
  assumes incurable: "(\<forall> c. proper c illness \<longrightarrow> \<not> canHeal c illness)"
    and divinePower: "canHeal higher illness"
  shows "\<not> proper higher illness \<and> \<not> ((\<exists> c. proper c illness \<and> canHeal c illness)) \<and> ((\<exists> c. canHeal c illness))"
using assms by blast

lemma a_trace_of_the_creator_supplies_no_operation_of_knowing_and_loving_the_word:
  fixes body mind :: "'creature"
    and ordered signOfArt image intellectual reaches fitsPersonal :: "'creature \<Rightarrow> bool"
  assumes order: "ordered body"
    and traceRule: "(\<forall> x. ordered x \<longrightarrow> signOfArt x)"
    and limited: "\<not> intellectual body"
    and proper: "(\<forall> x. image x \<longrightarrow> intellectual x)"
    and mental: "image mind"
    and operation: "(\<forall> x. reaches x \<longrightarrow> intellectual x)"
    and higher: "(\<forall> x. fitsPersonal x \<longrightarrow> reaches x)"
  shows "(signOfArt body \<and> \<not> image body \<and> image mind) \<and> \<not> reaches body \<and> \<not> fitsPersonal body"
proof -
  have witness: "signOfArt body \<and> \<not> image body \<and> image mind"
    by (rule a_trace_of_divine_art_can_fall_short_of_the_image[where body=body and mind=mind and ordered=ordered and signOfArt=signOfArt and image=image and intellectual=intellectual, OF order traceRule limited proper mental])
  show ?thesis using witness limited operation higher by blast
qed

lemma a_higher_intellectual_likeness_in_a_fallen_angel_does_not_supply_the_missing_reparability:
  fixes angel human :: "'creature"
    and first later :: "'time"
    and bad healed :: "'creature \<Rightarrow> 'time \<Rightarrow> bool"
    and subsequent :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and closerInImage :: "'creature \<Rightarrow> 'creature \<Rightarrow> bool"
  assumes dignity: "closerInImage angel human"
    and choice: "bad angel first"
    and time: "subsequent first later"
    and fixed: "(\<forall> x t u. bad x t \<longrightarrow> subsequent t u \<longrightarrow> bad x u)"
    and remedy: "(\<forall> x t. healed x t \<longrightarrow> \<not> bad x t)"
  shows "closerInImage angel human \<and> \<not> healed angel later \<and> \<not> ((\<forall> x. bad x first \<longrightarrow> healed x later))"
proof -
  have noCure: "\<not> healed angel later"
    by (rule the_angelic_objection_depends_on_the_fixed_end[where a=angel and first=first and later=later and bad=bad and healed=healed and subsequent=subsequent, OF choice time fixed remedy[rule_format]])
  show ?thesis using dignity noCure choice by blast
qed

lemma creating_an_angelic_nature_in_union_from_its_beginning_removes_the_proposed_destruction:
  fixes canBeCreatedInUnion previouslyPersonal destroysPrior :: "'case \<Rightarrow> bool"
  assumes fresh: "(\<exists> c. canBeCreatedInUnion c \<and> \<not> previouslyPersonal c)"
    and destruction: "(\<forall> c. destroysPrior c \<longrightarrow> previouslyPersonal c)"
  shows "((\<exists> c. canBeCreatedInUnion c \<and> \<not> destroysPrior c)) \<and> \<not> ((\<forall> c. canBeCreatedInUnion c \<longrightarrow> destroysPrior c))"
using assms by blast

lemma a_universe_unified_by_order_need_not_be_one_person_who_can_assume_or_be_assumed:
  fixes world human :: "'whole"
    and irrationalPart :: "'part"
    and morePerfect :: "'whole \<Rightarrow> 'whole \<Rightarrow> bool"
    and oneByOrder oneSupposit fitsAsWhole :: "'whole \<Rightarrow> bool"
    and partOf :: "'part \<Rightarrow> 'whole \<Rightarrow> bool"
    and fitPart :: "'part \<Rightarrow> bool"
  assumes rank: "morePerfect world human"
    and system: "oneByOrder world"
    and plural: "\<not> oneSupposit world"
    and constituent: "partOf irrationalPart world"
    and lack: "\<not> fitPart irrationalPart"
    and inclusive: "(\<forall> w. fitsAsWhole w \<longrightarrow> (\<forall> a. partOf a w \<longrightarrow> fitPart a))"
  shows "(morePerfect world human \<and> oneByOrder world \<and> \<not> oneSupposit world) \<and> \<not> fitsAsWhole world \<and> \<not> ((\<forall> w. morePerfect w human \<longrightarrow> fitsAsWhole w))"
using assms by blast

lemma wisdoms_delight_among_human_beings_supplies_a_congruity_under_the_christological_reading:
  fixes speaker son :: "'person"
    and human :: "'kind"
    and delights fitting :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes voice: "speaker = son"
    and saying: "delights speaker human"
    and congruity: "(\<forall> p k. delights p k \<longrightarrow> fitting p k)"
  shows "delights son human \<and> fitting son human"
using assms by blast

lemma a_natures_aptitude_for_union_does_not_put_personal_union_within_its_natural_power:
  fixes human :: "'kind"
    and union :: "'effect"
    and naturallyReceives fitting :: "'kind \<Rightarrow> 'effect \<Rightarrow> bool"
    and withinNature :: "'effect \<Rightarrow> bool"
  assumes limit: "(\<forall> k e. naturallyReceives k e \<longrightarrow> withinnature e)"
    and above: "\<not> withinnature union"
    and congruent: "fitting human union"
  shows "fitting human union \<and> \<not> naturallyReceives human union \<and> \<not> ((\<forall> k e. fitting k e \<longrightarrow> naturallyReceives k e))"
using assms by blast

lemma a_likeness_obtained_by_learning_cannot_make_every_likeness_a_personal_union:
  fixes learner :: "'person"
    and word :: "'word"
    and receives participates personallyUnited resembles :: "'person \<Rightarrow> 'word \<Rightarrow> bool"
    and growsInWisdom :: "'person \<Rightarrow> bool"
  assumes lesson: "receives learner word"
    and participation: "(\<forall> x w. receives x w \<longrightarrow> participates x w)"
    and instruction: "(\<forall> x. participates x word \<longrightarrow> growsInWisdom x)"
    and ordinaryLearner: "\<not> personallyUnited learner word"
    and likeness: "(\<forall> x w. participates x w \<longrightarrow> resembles x w)"
  shows "growsInWisdom learner \<and> ((\<exists> x. resembles x word \<and> \<not> personallyUnited x word)) \<and> \<not> ((\<forall> x. resembles x word \<longrightarrow> personallyUnited x word))"
proof -
  have lessonCase: "growsInWisdom learner \<and> \<not> (\<forall> x. participates x word \<longrightarrow> personallyUnited x word)"
    by (rule participation_in_the_teachers_word_does_not_by_itself_establish_personal_union[where learner=learner and word=word and receives=receives and participates=participates and personallyUnited=personallyUnited and growsInWisdom=growsInWisdom, OF lesson participation instruction ordinaryLearner])
  show ?thesis using lessonCase lesson participation ordinaryLearner likeness by blast
qed

end
