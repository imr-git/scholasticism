theory Lombard_Personal_Power_Arguments
  imports Lombard_Voluntary_Generation_Arguments
begin

lemma the_test_of_omnipotence_would_exclude_every_terminal_descendant:
  fixes omnipotent terminal :: "'person \<Rightarrow> bool"
    and begets later :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes maximinus: "\<forall>p. omnipotent p \<longrightarrow> (\<exists>q. begets p q)"
    and descends: "\<forall>p q. begets p q \<longrightarrow> later q p"
    and last: "\<forall>p. terminal p \<longrightarrow> (\<forall>q. \<not> later q p)"
  shows "\<forall>p. omnipotent p \<longrightarrow> \<not> terminal p"
  using assms by metis

lemma the_same_generation_can_be_willed_by_both_persons:
  fixes father son :: "'person"
    and birth :: "'event"
    and wills :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
    and begetter begotten :: "'event \<Rightarrow> 'person"
  assumes oneWill: "wills father birth \<and> wills son birth"
    and originator: "begetter birth = father"
    and recipient: "begotten birth = son"
    and distinct: "father \<noteq> son"
  shows "(\<exists>e. wills father e \<and> wills son e) \<and> begetter birth \<noteq> begotten birth"
  using assms by metis

primrec prospective_generation :: "('p \<Rightarrow> 'p) \<Rightarrow> 'p \<Rightarrow> nat \<Rightarrow> 'p" where
  "prospective_generation successor root 0 = root"
| "prospective_generation successor root (Suc n) = successor (prospective_generation successor root n)"

lemma maximinuss_test_forces_a_strictly_later_descendant_at_every_finite_distance:
  fixes root :: "'p" and successor :: "'p \<Rightarrow> 'p"
    and omnipotent terminal :: "'p \<Rightarrow> bool"
    and begets later :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes first: "omnipotent root"
    and demand: "\<forall>p. omnipotent p \<longrightarrow> begets p (successor p) \<and> omnipotent (successor p)"
    and descends: "\<forall>p q. begets p q \<longrightarrow> later q p"
    and ancestry: "\<forall>a b c. later a b \<longrightarrow> later b c \<longrightarrow> later a c"
    and ends: "\<forall>p. terminal p \<longrightarrow> (\<forall>q. \<not> later q p)"
  shows "(\<forall>n. omnipotent (prospective_generation successor root n) \<and> \<not> terminal (prospective_generation successor root n)) \<and>
    (\<forall>m k. later (prospective_generation successor root (m + k + 1)) (prospective_generation successor root m))"
proof -
  have power: "omnipotent (prospective_generation successor root n)" for n
    by (induction n) (use first demand in auto)
  have generation: "\<forall>p. omnipotent p \<longrightarrow> (\<exists>q. begets p q)" using demand by blast
  have neverLast: "\<forall>p. omnipotent p \<longrightarrow> \<not> terminal p"
    by (rule the_test_of_omnipotence_would_exclude_every_terminal_descendant
      [where omnipotent=omnipotent and terminal=terminal and begets=begets and later=later, OF generation descends ends])
  have step: "later (prospective_generation successor root (Suc n)) (prospective_generation successor root n)" for n
    using demand descends power[of n] by auto
  have allLater: "later (prospective_generation successor root (m + k + 1)) (prospective_generation successor root m)" for m k
  proof (induction k)
    case 0
    show ?case using step[of m] by simp
  next
    case (Suc k)
    with step[of "m + k + 1"] ancestry show ?case by auto
  qed
  show ?thesis using power neverLast allLater by blast
qed

lemma the_spirits_immutable_personal_origin_completes_the_objection_to_a_possible_offspring_of_the_son:
  fixes father son spirit :: "'person"
    and mightBeget :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and couldBeSon isSon mutable :: "'person \<Rightarrow> bool"
    and fitting :: "bool"
  assumes scope: "\<forall>p. mightBeget son p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
    and unbegottenFather: "\<forall>p. \<not> mightBeget p father"
    and noSelf: "\<forall>p. \<not> mightBeget p p"
    and generation: "\<forall>p q. mightBeget p q \<longrightarrow> couldBeSon q"
    and distinctOrigin: "\<not> isSon spirit"
    and changeOfOrigin: "\<forall>q. \<not> isSon q \<longrightarrow> couldBeSon q \<longrightarrow> mutable q"
    and immutable: "\<not> mutable spirit"
  shows "(\<not> (\<exists>p. mightBeget son p) \<and> \<not> ((\<exists>p. mightBeget son p) \<and> \<not> fitting))"
proof -
  have notBorn: "\<forall>p. \<not> mightBeget p spirit"
    using generation distinctOrigin changeOfOrigin immutable by blast
  have exclusion: "\<not> (\<exists>p. mightBeget son p)"
    by (rule son_has_no_possible_offspring_in_the_trinity[where father=father and son=son and spirit=spirit and mightBeget=mightBeget, OF scope unbegottenFather noSelf notBorn])
  show ?thesis using exclusion by blast
qed

lemma the_same_natural_power_can_ground_distinct_personal_roles_without_an_exchange_of_fatherhood_and_sonship:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and power :: "'nature \<Rightarrow> 'power"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and canBeFather canBeSon :: "'person \<Rightarrow> bool"
  assumes birth: "begets father son"
    and naturalBirth: "\<forall>p q. begets p q \<longrightarrow> nature p = nature q"
    and noSelf: "\<forall>p. \<not> begets p p"
    and paternity: "\<forall>p. canBeFather p \<longleftrightarrow> p = father"
    and filiation: "\<forall>p. canBeSon p \<longleftrightarrow> p = son"
  shows "power (nature father) = power (nature son) \<and> (canBeFather father \<and> \<not> canBeFather son) \<and> (canBeSon son \<and> \<not> canBeSon father) \<and> \<not> (\<forall>x y. power (nature x) = power (nature y) \<longrightarrow> canBeFather x \<longrightarrow> canBeFather y)"
proof -
  have basis: "power (nature father) = power (nature son) \<and> father \<noteq> son"
    by (rule same_power_with_distinct_personal_roles[where father=father and son=son and nature=nature and power=power and begets=begets, OF birth naturalBirth noSelf])
  show ?thesis using basis paternity filiation by metis
qed

lemma denying_a_privation_of_power_and_denying_a_negation_of_possible_generation_have_different_truth_conditions:
  fixes father son spirit :: "'person"
    and mightBeget :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and couldBeSon isSon mutable due deprived :: "'person \<Rightarrow> bool"
    and fitting :: "bool"
  assumes scope: "\<forall>p. mightBeget son p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
    and unbegottenFather: "\<forall>p. \<not> mightBeget p father"
    and noSelf: "\<forall>p. \<not> mightBeget p p"
    and generation: "\<forall>p q. mightBeget p q \<longrightarrow> couldBeSon q"
    and distinctOrigin: "\<not> isSon spirit"
    and changeOfOrigin: "\<forall>q. \<not> isSon q \<longrightarrow> couldBeSon q \<longrightarrow> mutable q"
    and immutable: "\<not> mutable spirit"
    and privative: "\<forall>p. deprived p \<longleftrightarrow> (due p \<and> \<not> (\<exists>q. mightBeget p q))"
    and filial: "\<not> due son"
  shows "(\<not> deprived son \<and> \<not> (\<exists>q. mightBeget son q)) \<and> \<not> (\<not> deprived son \<longleftrightarrow> \<not> \<not> (\<exists>q. mightBeget son q)) \<and> \<not> (\<forall>p. (\<not> (\<exists>q. mightBeget p q)) \<longrightarrow> deprived p)"
proof -
 note exclusive = the_spirits_immutable_personal_origin_completes_the_objection_to_a_possible_offspring_of_the_son[where father=father and son=son and spirit=spirit and mightBeget=mightBeget and couldBeSon=couldBeSon and isSon=isSon and mutable=mutable and fitting=fitting, OF scope unbegottenFather noSelf generation distinctOrigin changeOfOrigin immutable]
 have sound: "\<not> deprived son" using privative filial by blast
 show ?thesis using sound exclusive by blast
qed

lemma the_sons_sharing_every_work_of_the_father_does_not_put_his_own_generation_among_the_things_made:
  fixes father son :: "'person"
    and makes begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes works: "\<forall>x. makes father x \<longrightarrow> makes son x"
    and unmadeBySelf: "\<forall>p. \<not> makes p p"
    and birth: "begets father son"
  shows "(begets father son \<and> \<not> makes father son) \<and> \<not> (\<forall>x. begets father x \<longrightarrow> makes father x) \<and> \<not> (\<forall>x. begets father x \<longrightarrow> makes son x)"
  using assms by metis

lemma a_difference_with_respect_to_personal_generation_supplies_no_counterexample_among_the_common_objects_of_power_and_will:
  fixes father son :: "'person"
    and generation :: "'description"
    and subject :: "'description \<Rightarrow> bool"
    and can wills :: "'person \<Rightarrow> 'description \<Rightarrow> bool"
  assumes personal: "can father generation \<and> wills father generation"
    and filial: "\<not> can son generation \<and> \<not> wills son generation"
    and common: "\<forall>x. subject x \<longrightarrow> (can father x \<longleftrightarrow> can son x) \<and> (wills father x \<longleftrightarrow> wills son x)"
  shows "(\<exists>x. can father x \<and> \<not> can son x \<and> wills father x \<and> \<not> wills son x) \<and> \<not> subject generation \<and> \<not> (\<exists>x. subject x \<and> ((can father x \<and> \<not> can son x) \<or> (wills father x \<and> \<not> wills son x)))"
  using assms by metis

lemma eternal_generation_excludes_an_earlier_stage_of_existing_willing_or_having_power_before_the_son_is_begotten:
  fixes existsFather generates wills hasPower :: "'time \<Rightarrow> bool"
    and workBegan :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. existsFather t \<and> generates t"
    and living: "\<forall>t. (wills t \<or> hasPower t) \<longrightarrow> existsFather t"
    and beforeWorks: "\<exists>t. \<not> workBegan t"
  shows "(\<not> (\<exists>t. existsFather t \<and> \<not> generates t) \<and> \<not> (\<exists>t. (wills t \<or> hasPower t) \<and> \<not> generates t)) \<and> (\<exists>t. existsFather t \<and> generates t \<and> \<not> workBegan t)"
  using assms by metis

lemma the_two_personal_descriptions_differ_although_they_answer_the_same_question_about_what_the_persons_are:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and isFather :: "'person \<Rightarrow> bool"
  assumes birth: "begets father son"
    and naturalBirth: "\<forall>p q. begets p q \<longrightarrow> nature p = nature q"
    and noSelf: "\<forall>p. \<not> begets p p"
    and designation: "\<forall>p. isFather p \<longleftrightarrow> p = father"
  shows "(isFather father \<and> \<not> isFather son \<and> nature father = nature son) \<and> \<not> (\<exists>propertyOfNature::'nature \<Rightarrow> bool. \<forall>p. isFather p \<longleftrightarrow> propertyOfNature (nature p))"
proof -
 have shared: "nature father = nature son" and distinct: "father \<noteq> son"
   using same_power_with_distinct_personal_roles[where father=father and son=son and nature=nature and power=id and begets=begets, OF birth naturalBirth noSelf] by auto
 show ?thesis using shared distinct designation by metis
qed

lemma the_requirement_of_eternal_existence_excludes_a_fourth_candidate_before_the_three_personal_objections_are_applied:
  fixes father son spirit :: "'person"
    and mightBeget :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and eternal couldBeSon isSon mutable :: "'person \<Rightarrow> bool"
    and fitting :: "bool"
  assumes divineBirth: "\<forall>p q. mightBeget p q \<longrightarrow> eternal q"
    and noFourth: "\<forall>p. eternal p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
    and unborn: "\<forall>p. \<not> mightBeget p father"
    and noSelf: "\<forall>p. \<not> mightBeget p p"
    and generation: "\<forall>p q. mightBeget p q \<longrightarrow> couldBeSon q"
    and origin: "\<not> isSon spirit"
    and change: "\<forall>p. \<not> isSon p \<longrightarrow> couldBeSon p \<longrightarrow> mutable p"
    and stable: "\<not> mutable spirit"
  shows "(\<forall>q. q \<noteq> father \<longrightarrow> q \<noteq> son \<longrightarrow> q \<noteq> spirit \<longrightarrow> \<not> mightBeget son q) \<and> \<not> (\<exists>q. mightBeget son q) \<and> \<not> ((\<exists>q. mightBeget son q) \<and> \<not> fitting)"
proof -
 have inside: "\<And>p. mightBeget son p \<Longrightarrow> p = father \<or> p = son \<or> p = spirit" using divineBirth noFourth by blast
 note excluded = the_spirits_immutable_personal_origin_completes_the_objection_to_a_possible_offspring_of_the_son[where father=father and son=son and spirit=spirit and mightBeget=mightBeget and couldBeSon=couldBeSon and isSon=isSon and mutable=mutable and fitting=fitting, OF _ unborn noSelf generation origin change stable]
 show ?thesis using excluded inside by blast
qed

lemma when_power_is_the_divine_essence_every_intrinsic_power_of_either_person_is_possessed_by_the_other:
  fixes father son :: "'person"
    and essence :: "'person \<Rightarrow> 'ground"
    and hasPower :: "'person \<Rightarrow> 'ground \<Rightarrow> bool"
    and canGenerate canBeBorn :: "'person \<Rightarrow> bool"
  assumes simplicity: "\<forall>p x. hasPower p x \<longleftrightarrow> x = essence p"
    and oneNature: "essence father = essence son"
    and active: "canGenerate father \<and> \<not> canGenerate son"
    and filialRole: "canBeBorn son \<and> \<not> canBeBorn father"
  shows "(\<forall>x. hasPower father x \<longleftrightarrow> hasPower son x) \<and> (\<not> (\<exists>x. hasPower father x \<and> \<not> hasPower son x) \<and> \<not> (\<exists>x. hasPower son x \<and> \<not> hasPower father x)) \<and> ((canGenerate father \<and> \<not> canGenerate son) \<and> (canBeBorn son \<and> \<not> canBeBorn father))"
  using assms by metis

lemma the_two_persons_will_both_sides_of_the_generation_although_the_self_description_of_each_is_different:
  fixes father son :: "'person"
    and birth :: "'event"
    and wills :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
    and begetter begotten :: "'event \<Rightarrow> 'person"
    and willsAsFather willsAsSon :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes oneWill: "wills father birth \<and> wills son birth"
    and active: "begetter birth = father"
    and filialRole: "begotten birth = son"
    and distinct: "father \<noteq> son"
    and paternal: "\<forall>p q. willsAsFather p q \<longleftrightarrow> wills p birth \<and> begetter birth = q"
    and filial: "\<forall>p q. willsAsSon p q \<longleftrightarrow> wills p birth \<and> begotten birth = q"
  shows "(\<exists>e. wills father e \<and> wills son e) \<and> (willsAsFather father father \<and> willsAsSon father son \<and> \<not> willsAsSon father father) \<and> (willsAsSon son son \<and> willsAsFather son father \<and> \<not> willsAsFather son son)"
proof -
 note event = the_same_generation_can_be_willed_by_both_persons[where father=father and son=son and birth=birth and wills=wills and begetter=begetter and begotten=begotten, OF oneWill active filialRole distinct]
 show ?thesis using event oneWill active filialRole distinct paternal filial by auto
qed

lemma sharing_all_the_fathers_creative_works_transmits_the_test_for_omnipotence_without_making_the_son_his_own_creator:
  fixes father son :: "'person"
    and makes canMake begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and eligibleWork :: "'person \<Rightarrow> bool"
    and omnipotent :: "'person \<Rightarrow> bool"
  assumes worksInCommon: "\<forall>x. makes father x \<longrightarrow> makes son x"
    and self: "\<forall>p. \<not> makes p p"
    and birth: "begets father son"
    and commonAbility: "\<forall>x. canMake father x \<longrightarrow> canMake son x"
    and cannotMakeSelf: "\<forall>p. \<not> canMake p p"
    and complete: "\<forall>x. eligibleWork x \<longrightarrow> canMake father x"
    and test: "\<forall>p. (\<forall>x. eligibleWork x \<longrightarrow> canMake p x) \<longrightarrow> omnipotent p"
  shows "(omnipotent father \<and> omnipotent son) \<and> (begets father son \<and> \<not> makes father son) \<and> \<not> eligibleWork son"
proof -
 note unmade = the_sons_sharing_every_work_of_the_father_does_not_put_his_own_generation_among_the_things_made[where father=father and son=son and makes=makes and begets=begets, OF worksInCommon self birth]
 show ?thesis using unmade commonAbility cannotMakeSelf complete test by blast
qed

end
