theory Lombard_Sanctification_And_Divine_Agency_Arguments
  imports Lombard_Assumption_And_Complete_Humanity_Arguments
begin

lemma both_accounts_of_the_fomes_exclude_a_subsequent_occasion_of_sin:
  fixes mary :: "'person"
    and removed weakened occasion persists :: "'person \<Rightarrow> bool"
  assumes schools: "removed mary \<or> weakened mary"
    and first: "\<forall>p. removed p \<longrightarrow> \<not> occasion p"
    and second: "\<forall>p. weakened p \<longrightarrow> \<not> occasion p"
    and residue: "\<forall>p. weakened p \<longrightarrow> persists p"
  shows "\<not> occasion mary \<and> (weakened mary \<longrightarrow> persists mary \<and> \<not> occasion mary)"
  using assms by metis

lemma levi_and_christ_share_lineage_without_sharing_the_levitical_tithe:
  fixes levi christ :: "'person"
    and lineage seminal tithed :: "'person \<Rightarrow> bool"
  assumes common: "lineage levi \<and> lineage christ"
    and levite: "seminal levi"
    and exception: "\<not> seminal christ"
    and necessary: "\<forall>p. tithed p \<longrightarrow> seminal p"
    and attribution: "\<forall>p. lineage p \<longrightarrow> seminal p \<longrightarrow> tithed p"
  shows "(tithed levi \<and> \<not> tithed christ) \<and> \<not> (\<forall>p. lineage p \<longrightarrow> tithed p)"
proof -
  have ex: "lineage christ \<and> \<not> tithed christ"
    by (rule material_descent_does_not_make_christ_tithed_in_abraham[where christ=christ and lineage=lineage and seminallyIncluded=seminal and tithed=tithed, OF conjunct2[OF common] exception necessary])
  show ?thesis using ex common levite attribution by blast
qed

lemma later_visibility_of_members_does_not_postpone_their_assumption:
  fixes beginning later :: "'time"
    and united visible :: "'time \<Rightarrow> bool"
    and before :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes onset: "united beginning"
    and small: "\<not> visible beginning"
    and developed: "visible later"
    and sequence: "before beginning later"
  shows "(before beginning later \<and> visible later) \<and> \<not> (\<forall>t. united t \<longrightarrow> visible t)"
  using assms by metis

lemma attribution_to_the_spirit_is_compatible_with_the_fathers_agency_in_the_same_union:
  fixes father son spirit :: "'person"
    and effectsUnion :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and named :: "'person \<Rightarrow> bool"
  assumes agents: "\<forall>p. effectsUnion p son"
    and oneRecipient: "\<forall>p q. effectsUnion p q \<longrightarrow> q = son"
    and persons: "father \<noteq> son"
    and textNames: "named spirit"
    and designation: "\<not> named father"
  shows "(named spirit \<and> effectsUnion spirit son) \<and> (effectsUnion father son \<and> \<not> named father)"
proof -
  have shared: "(effectsUnion father son \<and> effectsUnion spirit son) \<and> \<not> (\<forall>p q. effectsUnion p q \<longrightarrow> effectsUnion p p)"
    by (rule all_three_can_effect_an_assumption_with_one_personal_recipient[where father=father and son=son and spirit=spirit and effectsUnion=effectsUnion, OF agents oneRecipient persons])
  show ?thesis using shared textNames designation by blast
qed

lemma substantial_origin_is_excluded_where_it_would_convert_the_spirit_into_flesh:
  fixes fromSubstance fromPower conversion fatherhood :: "bool"
  assumes alternatives: "fromSubstance \<or> fromPower"
    and material: "fromSubstance \<longrightarrow> conversion"
    and unchanged: "\<not> conversion"
    and paternity: "fatherhood \<longrightarrow> fromSubstance"
  shows "fromPower \<and> \<not> fatherhood"
  using assms by metis

lemma davidic_material_descent_is_compatible_with_absence_of_a_human_father_at_conception:
  fixes mary child :: "'person"
    and davidic fromMaleSeed :: "'person \<Rightarrow> bool"
    and takesFlesh :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes maternal: "davidic mary"
    and flesh: "takesFlesh child mary"
    and transmission: "\<forall>x y. takesFlesh x y \<longrightarrow> davidic y \<longrightarrow> davidic x"
    and virginal: "\<not> fromMaleSeed child"
  shows "davidic child \<and> \<not> (\<forall>p. davidic p \<longrightarrow> fromMaleSeed p)"
  using assms by metis

lemma likeness_in_passibility_does_not_transmit_the_guilt_of_sinful_flesh:
  fixes christs ours :: "'flesh"
    and passible liable :: "'flesh \<Rightarrow> bool"
  assumes suffering: "passible christs \<and> passible ours"
    and difference: "\<not> liable christs \<and> liable ours"
  shows "(\<exists>x y. passible x \<and> passible y \<and> liable y \<and> \<not> liable x) \<and> christs \<noteq> ours"
  using assms by metis

lemma bodily_circumscription_and_divine_presence_can_belong_to_the_same_word:
  fixes word :: "'person"
    and womb elsewhere :: "'place"
    and bodily divinePresence :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
  assumes incarnate: "bodily word womb"
    and circumscription: "\<not> bodily word elsewhere"
    and uncircumscribed: "\<forall>p. divinePresence word p"
  shows "divinePresence word womb \<and> (\<exists>p. divinePresence word p \<and> \<not> bodily word p) \<and> womb \<noteq> elsewhere"
  using assms by metis

lemma birth_from_and_being_called_a_child_fail_to_imply_each_other:
  fixes baptized water adopted adopter :: "'being"
    and bornFrom calledChildOf :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes washing: "bornFrom baptized water"
    and designation: "\<not> calledChildOf baptized water"
    and adoption: "calledChildOf adopted adopter"
    and birth: "\<not> bornFrom adopted adopter"
  shows "\<not> (\<forall>x y. bornFrom x y \<longrightarrow> calledChildOf x y) \<and> \<not> (\<forall>x y. calledChildOf x y \<longrightarrow> bornFrom x y)"
  using assms by metis

lemma simultaneous_animation_and_assumption_exclude_an_intervening_unassumed_stage:
  fixes conception :: "'stage"
    and humanFlesh animated assumed :: "'stage \<Rightarrow> bool"
  assumes existsAt: "humanFlesh conception"
    and animation: "\<forall>t. humanFlesh t \<longrightarrow> animated t"
    and union: "\<forall>t. humanFlesh t \<longrightarrow> assumed t"
  shows "(animated conception \<and> assumed conception) \<and> \<not> (\<exists>t. humanFlesh t \<and> animated t \<and> \<not> assumed t)"
  using assms by metis

lemma the_presence_of_union_throughout_the_assumed_human_life_excludes_antecedent_merit_for_the_union:
  fixes humanExists united earnsUnion :: "'time \<Rightarrow> bool"
  assumes fromFirst: "\<forall>t. humanExists t \<longrightarrow> united t"
    and priorMerit: "\<forall>t. earnsUnion t \<longrightarrow> humanExists t \<and> \<not> united t"
  shows "\<not> (\<exists>t. earnsUnion t)"
  using assms by metis

lemma grace_accompanies_every_stage_of_the_assumed_human_life_and_excludes_sin_without_antecedent_merit:
  fixes human united earnsUnion graced canSin :: "'stage \<Rightarrow> bool"
  assumes fromFirst: "\<forall>t. human t \<longrightarrow> united t"
    and priorMerit: "\<forall>t. earnsUnion t \<longrightarrow> human t \<and> \<not> united t"
    and gift: "\<forall>t. united t \<longrightarrow> graced t"
    and security: "\<forall>t. graced t \<longrightarrow> \<not> canSin t"
  shows "(\<forall>t. human t \<longrightarrow> graced t \<and> \<not> canSin t) \<and> \<not> (\<exists>t. earnsUnion t)"
proof -
  have unpaid: "\<not> (\<exists>t. earnsUnion t)"
    by (rule the_presence_of_union_throughout_the_assumed_human_life_excludes_antecedent_merit_for_the_union[where humanExists=human and united=united and earnsUnion=earnsUnion, OF fromFirst priorMerit])
  show ?thesis using unpaid fromFirst gift security by blast
qed

lemma simultaneous_assumption_and_virginal_conception_leave_christs_flesh_of_the_same_nature_as_ours:
  fixes beginning accession :: "'time"
    and flesh ordinary :: "'flesh"
    and nature :: "'flesh \<Rightarrow> 'nature"
    and human celestial aerial :: "'nature"
    and conceived united :: "'time \<Rightarrow> bool"
    and atOrAfter :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and virginal withoutSin :: "'flesh \<Rightarrow> bool"
  assumes orderOfConception: "\<forall>t. conceived t \<longrightarrow> atOrAfter t beginning"
    and same: "beginning = accession"
    and unionLaw: "\<forall>t. atOrAfter t accession \<longrightarrow> united t"
    and commonStock: "nature flesh = nature ordinary"
    and ours: "nature ordinary = human"
    and heavenlyDifferent: "human \<noteq> celestial"
    and aerialDifferent: "human \<noteq> aerial"
    and mode: "virginal flesh"
    and purity: "withoutSin flesh"
  shows "(\<not> (\<exists>t. conceived t \<and> \<not> united t)) \<and> (virginal flesh \<and> withoutSin flesh) \<and> (nature flesh = human \<and> nature flesh \<noteq> celestial \<and> nature flesh \<noteq> aerial)"
proof -
 have time: "\<not> (\<exists>t. conceived t \<and> \<not> united t)"
   by (rule conception_leaves_no_unassumed_flesh_interval[where conceived=conceived and united=united and conception=beginning and union=accession and atOrAfter=atOrAfter, OF orderOfConception same unionLaw])
 show ?thesis using time commonStock ours heavenlyDifferent aerialDifferent mode purity by metis
qed

lemma the_question_about_the_measure_of_grace_and_the_affirmative_marian_reading_share_the_exception_but_differ_about_the_inference:
  fixes openQuestion affirmative :: "'reading"
    and reserves raisesQuestion infersAdditionalGift :: "'reading \<Rightarrow> bool"
  assumes common: "reserves openQuestion \<and> reserves affirmative"
    and interrogative: "raisesQuestion openQuestion"
    and force: "\<forall>r. raisesQuestion r \<longrightarrow> \<not> infersAdditionalGift r"
    and scholastic: "infersAdditionalGift affirmative"
  shows "(reserves openQuestion \<and> reserves affirmative \<and> openQuestion \<noteq> affirmative) \<and> \<not> (\<forall>r. reserves r \<longrightarrow> infersAdditionalGift r) \<and> \<not> (\<forall>r. reserves r \<longrightarrow> \<not> infersAdditionalGift r) \<and> \<not> raisesQuestion affirmative"
  using assms by metis

lemma whether_the_other_saints_confess_their_faults_truthfully_or_falsely_their_confession_cannot_establish_their_sinlessness:
  fixes mary example :: "'person"
    and interrogated confesses isTrue hasFault :: "'person \<Rightarrow> bool"
  assumes group: "interrogated example"
    and exception: "\<not> interrogated mary"
    and john: "\<forall>p. interrogated p \<longrightarrow> confesses p"
    and truthful: "\<forall>p. confesses p \<longrightarrow> isTrue p \<longrightarrow> hasFault p"
    and lying: "\<forall>p. confesses p \<longrightarrow> \<not> isTrue p \<longrightarrow> hasFault p"
  shows "(\<forall>p. interrogated p \<longrightarrow> hasFault p) \<and> (example \<noteq> mary \<and> hasFault example) \<and> \<not> (\<forall>p. interrogated p \<longrightarrow> \<not> hasFault p)"
  using assms by metis

lemma the_lord_whom_the_virgin_bears_precedes_his_human_birth_and_his_descent_from_adam_need_not_convey_adams_fault:
  fixes child mother :: "'person"
    and earlier birth :: "nat"
    and lord bornAt :: "'person \<Rightarrow> nat \<Rightarrow> bool"
    and fromAdam inheritedCrime conceivedByDesire :: "'person \<Rightarrow> bool"
  assumes order: "earlier < birth"
    and reign: "lord child earlier"
    and nativity: "bornAt child birth"
    and stock: "fromAdam mother \<and> fromAdam child"
    and virginal: "\<not> conceivedByDesire child"
    and transmission: "\<forall>p. inheritedCrime p \<longrightarrow> conceivedByDesire p"
  shows "(bornAt child birth \<and> (\<exists>t. t < birth \<and> lord child t)) \<and> (fromAdam mother \<and> fromAdam child \<and> \<not> inheritedCrime child) \<and> \<not> (\<forall>p. fromAdam p \<longrightarrow> inheritedCrime p)"
  using assms by metis

lemma the_different_modes_of_descent_in_mary_and_her_son_explain_why_only_levi_is_named_under_abrahams_tithe:
  fixes mary levi child :: "'person"
    and lineage seminal tithed :: "'person \<Rightarrow> bool"
    and motherOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes stock: "lineage levi \<and> lineage child"
    and levite: "seminal levi"
    and virgin: "seminal mary \<and> \<not> seminal child"
    and birth: "motherOf mary child"
    and necessary: "\<forall>p. tithed p \<longrightarrow> seminal p"
    and attribution: "\<forall>p. lineage p \<longrightarrow> seminal p \<longrightarrow> tithed p"
  shows "(tithed levi \<and> \<not> tithed child) \<and> \<not> (\<forall>p q. motherOf p q \<longrightarrow> seminal p \<longrightarrow> seminal q) \<and> \<not> (\<forall>p. lineage p \<longrightarrow> tithed p)"
proof -
 note outcome = levi_and_christ_share_lineage_without_sharing_the_levitical_tithe[where levi=levi and christ=child and lineage=lineage and seminal=seminal and tithed=tithed, OF stock levite conjunct2[OF virgin] necessary attribution]
 show ?thesis using outcome virgin birth by blast
qed

end
