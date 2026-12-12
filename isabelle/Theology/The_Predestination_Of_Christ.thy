theory The_Predestination_Of_Christ
  imports Fittingness_Of_Incarnation Adoption_And_Predestination
begin

lemma the_predestination_of_a_natural_son_refutes_the_unrestricted_adoption_reading:
  fixes word man disciple :: "'person"
    and natural participated adopted predestined :: "'person \<Rightarrow> bool"
  assumes same: "word = man"
    and sonship: "natural word"
    and proper: "(\<forall> x. natural x \<longrightarrow> \<not> participated x)"
    and likeness: "(\<forall> x. adopted x \<longrightarrow> participated x)"
    and romans: "predestined man"
    and ephesians: "adopted disciple"
  shows "natural man \<and> man \<noteq> disciple \<and> \<not> ((\<forall> x. predestined x \<longrightarrow> adopted x))"
proof -
  have "natural man \<and> \<not> adopted man" by (rule one_natural_son_cannot_be_adopted_under_another_designation[where word=word and man=man and natural=natural and participated=participated and adopted=adopted]; use same sonship proper likeness in blast)
  with romans ephesians show ?thesis by blast
qed

lemma the_recipient_of_union_and_the_person_directed_to_an_end_have_different_logical_roles:
  fixes nature person :: "'subject"
    and united directed naturalSon belongsToPerson :: "'subject \<Rightarrow> bool"
  assumes recipient: "united nature"
    and nonpersonal: "\<not> belongsToPerson nature"
    and agent: "directed person"
    and identity: "naturalSon person"
    and directedAgents: "(\<forall> x. directed x \<longrightarrow> belongsToPerson x)"
    and filiation: "(\<forall> x. naturalSon x \<longrightarrow> belongsToPerson x)"
  shows "naturalSon person \<and> nature \<noteq> person \<and> (united nature \<and> \<not> directed nature \<and> \<not> naturalSon nature) \<and> \<not> ((\<forall> x. united x \<longrightarrow> directed x))"
using assms by blast

lemma the_temporal_union_can_be_ordained_without_giving_the_sons_person_a_beginning:
  fixes union :: "'effect"
    and ordered :: "bool \<Rightarrow> 'effect \<Rightarrow> bool"
    and gracious predestined :: "'effect \<Rightarrow> bool"
    and sonAt humanAt :: "bool \<Rightarrow> bool"
  assumes presentOrder: "ordered True union"
    and immutable: "(\<forall> e. ordered True e \<longrightarrow> ordered False e)"
    and gift: "gracious union"
    and definitionOf: "(\<forall> e. ordered False e \<longrightarrow> gracious e \<longrightarrow> predestined e)"
    and eternalSon: "(\<forall> t. sonAt t)"
    and earlier: "\<not> humanAt False"
    and later: "humanAt True"
  shows "predestined union \<and> ordered False union \<and> (\<not> (sonAt False \<and> humanAt False) \<and> (sonAt True \<and> humanAt True)) \<and> \<not> (\<not> sonAt False \<and> sonAt True)"
proof -
  have "ordered False union \<and> predestined union" by (rule the_temporal_grace_of_union_falls_under_prior_ordination[where union=union and ordered=ordered and gracious=gracious and predestined=predestined]; use presentOrder gift immutable definitionOf in blast)
  with eternalSon earlier later show ?thesis by blast
qed

lemma a_change_in_human_recognition_need_not_be_a_change_in_christs_beatitude:
  fixes earlier later :: "'occasion"
    and recognized blessed :: "'occasion \<Rightarrow> bool"
  assumes hidden: "\<not> recognized earlier"
    and manifest: "recognized later"
    and independent: "(\<forall> t. blessed t)"
  shows "earlier \<noteq> later \<and> blessed earlier \<and> blessed later \<and> \<not> ((\<forall> t. blessed t \<longleftrightarrow> recognized t))"
using assms by blast

lemma restricting_the_reason_for_ordination_differs_from_restricting_the_predicated_filiation:
  fixes human divine :: "'respect"
    and giftBegins sonBy :: "'respect \<Rightarrow> bool"
    and ordains :: "('respect \<Rightarrow> bool) \<Rightarrow> bool"
  assumes humanGift: "giftBegins human"
    and noDivineGift: "\<not> giftBegins divine"
    and byNature: "sonBy divine"
    and notByHumanity: "\<not> sonBy human"
    and reliable: "(\<forall> P. ordains P \<longrightarrow> P human)"
  shows "human \<noteq> divine \<and> (giftBegins human \<and> sonBy divine) \<and> \<not> ordains sonBy \<and> \<not> ((\<forall> r. giftBegins r \<longrightarrow> sonBy r))"
using assms by blast

lemma one_human_nature_can_receive_a_gift_which_the_species_does_not_confer:
  fixes christ socrates :: "'person"
    and human canLaugh receptive hasUnion :: "'person \<Rightarrow> bool"
  assumes one: "human christ"
    and other: "human socrates"
    and specific: "(\<forall> p. human p \<longrightarrow> canLaugh p)"
    and capable: "receptive christ"
    and given: "hasUnion christ"
    and without: "\<not> hasUnion socrates"
  shows "christ \<noteq> socrates \<and> (canLaugh christ \<and> canLaugh socrates) \<and> (receptive christ \<and> hasUnion christ) \<and> \<not> ((\<forall> p. human p \<longrightarrow> hasUnion p))"
using assms by blast

lemma one_assumption_grounds_two_concrete_titles_and_has_one_recipient_of_exaltation:
  fixes sonOfGod sonOfMan :: "'person"
    and human divine :: "'nature"
    and subsistsIn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and elevated :: "'nature \<Rightarrow> bool"
  assumes same: "sonOfGod = sonOfMan"
    and assumed: "subsistsIn sonOfMan human"
    and eternally: "subsistsIn sonOfGod divine"
    and gift: "elevated human"
    and immutable: "\<not> elevated divine"
  shows "subsistsIn sonOfGod human \<and> subsistsIn sonOfMan divine \<and> human \<noteq> divine \<and> \<not> ((\<forall> n. subsistsIn sonOfGod n \<longrightarrow> elevated n))"
using assms by blast

lemma an_exemplar_among_effects_implies_no_prior_decree_or_acquisition_of_divine_knowledge:
  fixes christ ours :: "'effect"
    and decree :: "'effect \<Rightarrow> 'decree"
    and images :: "'effect \<Rightarrow> 'effect \<Rightarrow> bool"
    and gracious :: "'effect \<Rightarrow> bool"
    and precedes instructs :: "'decree \<Rightarrow> 'decree \<Rightarrow> bool"
  assumes one: "decree christ = decree ours"
    and pattern: "images ours christ"
    and proper: "(\<forall> x. \<not> images x x)"
    and union: "gracious christ"
    and adoption: "gracious ours"
    and noPrior: "(\<forall> d. \<not> precedes d d)"
    and noLearning: "(\<forall> d. \<not> instructs d d)"
  shows "christ \<noteq> ours \<and> (gracious christ \<and> gracious ours) \<and> \<not> precedes (decree christ) (decree ours) \<and> \<not> instructs (decree christ) (decree ours)"
proof -
  have h: "decree christ = decree ours \<and> christ \<noteq> ours \<and> images ours christ \<and> gracious christ \<and> gracious ours"
    by (rule one_divine_act_can_order_distinct_exemplar_and_image[where decree=decree and christ=christ and ours=ours and images=images and gracious=gracious]; use one pattern proper union adoption in blast)
  from h noPrior noLearning show ?thesis by metis
qed

lemma participated_filiation_can_imitate_natural_sonship_without_reproducing_every_feature:
  fixes son child :: "'person"
    and filial gracious adoption priorMerit :: "'person \<Rightarrow> bool"
    and resembles :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sonship: "filial son"
    and heir: "adoption child"
    and share: "(\<forall> p. adoption p \<longrightarrow> filial p \<and> resembles p son)"
    and natural: "\<not> adoption son"
    and giftUnion: "gracious son"
    and giftAdoption: "gracious child"
    and unmerited: "\<not> priorMerit son"
  shows "resembles child son \<and> (filial child \<and> filial son) \<and> (gracious son \<and> gracious child) \<and> \<not> priorMerit son \<and> \<not> ((\<forall> P. P child \<longleftrightarrow> P son))"
proof -
  from heir share have both: "filial child \<and> resembles child son" by blast
  have "\<not> (\<forall>P. P child \<longleftrightarrow> P son)" proof
    assume h: "\<forall>P. P child \<longleftrightarrow> P son"
    from h have "adoption child \<longleftrightarrow> adoption son" by (rule spec)
    with heir natural show False by simp
  qed
  with both sonship giftUnion giftAdoption unmerited show ?thesis by blast
qed

lemma a_cause_in_execution_does_not_divide_the_one_divine_decision_into_two_ordered_acts:
  fixes incarnation salvation :: "'effect"
    and decree :: "'effect \<Rightarrow> 'decree"
    and causes :: "'effect \<Rightarrow> 'effect \<Rightarrow> bool"
    and grounds :: "'decree \<Rightarrow> 'decree \<Rightarrow> bool"
  assumes actual: "causes incarnation salvation"
    and one: "decree incarnation = decree salvation"
    and nonCircular: "(\<forall> d. \<not> grounds d d)"
    and orderedEffects: "(\<forall> e. \<not> causes e e)"
  shows "incarnation \<noteq> salvation \<and> causes incarnation salvation \<and> \<not> ((\<forall> a b. causes a b \<longrightarrow> grounds (decree a) (decree b)))"
proof -
  have h: "causes incarnation salvation \<and> \<not> grounds (decree incarnation) (decree salvation)"
    by (rule temporal_means_can_cause_an_effect_under_one_decree[where causes=causes and incarnation=incarnation and salvation=salvation and decree=decree and grounds=grounds]; use actual one nonCircular in blast)
  with orderedEffects show ?thesis by metis
qed

lemma alternative_possible_means_do_not_cancel_the_actual_causality_of_the_incarnation:
  fixes actual alternative :: "'order"
    and incarnation another :: "'means"
    and appointed :: "'order \<Rightarrow> 'means \<Rightarrow> bool"
    and saved :: "'order \<Rightarrow> bool"
    and byMeans :: "'order \<Rightarrow> 'means \<Rightarrow> bool"
  assumes chosen: "appointed actual incarnation"
    and other: "appointed alternative another"
    and absent: "\<not> appointed alternative incarnation"
    and execution: "(\<forall> w m. appointed w m \<longrightarrow> byMeans w m)"
    and effective: "(\<forall> w m. byMeans w m \<longrightarrow> saved w)"
  shows "actual \<noteq> alternative \<and> incarnation \<noteq> another \<and> byMeans actual incarnation \<and> (saved actual \<and> saved alternative) \<and> \<not> ((\<forall> w. saved w \<longrightarrow> appointed w incarnation))"
using assms by blast

lemma the_fittest_restorative_means_can_be_appointed_without_exhausting_the_divine_power_to_save:
  fixes incarnation other :: "'way"
    and restores appointed actualCause :: "'way \<Rightarrow> bool"
    and atLeast :: "'way \<Rightarrow> 'way \<Rightarrow> bool"
  assumes efficacious: "restores incarnation"
    and alsoWorks: "restores other"
    and distinct: "other \<noteq> incarnation"
    and fitting: "(\<forall> w. restores w \<longrightarrow> atLeast incarnation w)"
    and chosen: "appointed incarnation"
    and actual: "(\<forall> w. appointed w \<longrightarrow> restores w \<longrightarrow> actualCause w)"
    and uniqueAppointment: "(\<forall> w. appointed w \<longrightarrow> w = incarnation)"
  shows "actualCause incarnation \<and> ((\<forall> w. restores w \<longrightarrow> atLeast incarnation w)) \<and> \<not> ((\<forall> w. restores w \<longrightarrow> appointed w))"
proof -
  have earlier: "(restores incarnation \<and> (\<forall>w. restores w \<longrightarrow> atLeast incarnation w)) \<and> \<not> (\<forall>w. restores w \<longrightarrow> w = incarnation)"
    by (rule best_remedy_can_have_an_alternative[where inc=incarnation and other=other and restores=restores and at_least=atLeast]; use efficacious alsoWorks distinct fitting in blast)
  from earlier chosen actual uniqueAppointment show ?thesis by blast
qed

lemma identical_destination_is_compatible_with_different_claims_of_temporal_antecedence:
  fixes sonship union :: "'object"
    and designated newlyRealized :: "'object \<Rightarrow> bool"
  assumes eternal: "designated sonship"
    and temporal: "designated union"
    and unchanged: "\<not> newlyRealized sonship"
    and begins: "newlyRealized union"
  shows "sonship \<noteq> union \<and> \<not> ((\<forall> x. designated x \<longrightarrow> newlyRealized x)) \<and> \<not> ((\<exists> f. (\<forall> x. newlyRealized x \<longleftrightarrow> f (designated x))))"
proof -
  have eq: "designated sonship = designated union" using eternal temporal by simp
  have noMap: "\<not> (\<exists>f. \<forall>x. newlyRealized x \<longleftrightarrow> f (designated x))"
  proof
    assume "\<exists>f. \<forall>x. newlyRealized x \<longleftrightarrow> f (designated x)"
    then obtain f where h: "\<forall>x. newlyRealized x \<longleftrightarrow> f (designated x)" by blast
    have a: "f (designated union)" using h begins by blast
    have b: "\<not> f (designated sonship)" using h unchanged by blast
    from a b eq show False by simp
  qed
  with eternal unchanged begins show ?thesis by blast
qed

end
