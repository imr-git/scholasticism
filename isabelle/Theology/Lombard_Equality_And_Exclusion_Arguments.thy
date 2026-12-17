theory Lombard_Equality_And_Exclusion_Arguments
  imports Lombard_Eternal_Gift_Arguments
begin

lemma divine_nature_does_not_count_persons_as_individual_natures:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes persons: "father \<noteq> son"
    and one: "nature father = nature son"
  shows "\<not> (\<forall>a b. nature a = nature b \<longrightarrow> a = b)"
  using assms by metis

lemma the_gold_statue_model_requires_an_increase_absent_from_divine_greatness:
  fixes one pair :: "nat"
    and materialPartition :: "bool"
  assumes whole: "pair = one"
    and statues: "materialPartition \<longrightarrow> one + 1 \<le> pair"
  shows "\<not> materialPartition"
  using assms by linarith

lemma an_increase_in_divine_greatness_would_require_more_truth_of_being:
  fixes greaterInGreatness greaterInTruth tripleComposition :: "bool"
  assumes identity: "greaterInGreatness \<longrightarrow> greaterInTruth"
    and truth: "\<not> greaterInTruth"
    and triple: "tripleComposition \<longrightarrow> greaterInGreatness"
  shows "\<not> greaterInGreatness \<and> \<not> tripleComposition"
  using assms by metis

lemma asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin:
  fixes father son :: "'person"
    and receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> 'power"
  assumes origin: "receivesFrom son father"
    and underived: "\<not> receivesFrom father son"
    and measure: "degree son = degree father"
  shows "(\<exists>a b. receivesFrom a b \<and> \<not> receivesFrom b a) \<and> \<not> (\<forall>a b. receivesFrom a b \<longrightarrow> degree a \<noteq> degree b)"
  using assms by metis

lemma the_trinity_can_be_the_only_god_while_accompanied_by_a_saint:
  fixes trinity saint :: "'being"
    and divine :: "'being \<Rightarrow> bool"
    and withBeing :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes onlyGod: "\<forall>x. divine x \<longrightarrow> x = trinity"
    and companion: "withBeing saint trinity"
    and distinct: "saint \<noteq> trinity"
  shows "\<exists>x. withBeing x trinity \<and> \<not> divine x"
  using assms by metis

lemma enumerable_personal_distinction_need_not_be_a_difference_of_individual_divine_natures:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes distinguished: "father \<noteq> son"
    and oneReality: "nature father = nature son"
  shows "\<not> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
  using assms by metis

lemma partition_would_leave_both_the_giver_and_the_receiver_without_fullness:
  fixes communicated retained donorAfter recipientHas :: "'perfection \<Rightarrow> bool"
    and gift remainder :: "'perfection"
  assumes given: "communicated gift"
    and kept: "retained remainder"
    and division: "\<forall>p. communicated p \<longrightarrow> \<not> donorAfter p"
    and partOnly: "\<forall>p. retained p \<longrightarrow> \<not> recipientHas p"
  shows "\<not> (\<forall>p. donorAfter p) \<and> \<not> (\<forall>p. recipientHas p)"
  using assms by metis

lemma an_unmentioned_person_can_be_understood_in_the_unity_named_by_john:
  fixes father son spirit :: "'person"
    and named understood :: "'person \<Rightarrow> bool"
    and bondOf :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "named father"
    and second: "named son"
    and silence: "\<not> named spirit"
    and peace: "bondOf spirit father son"
    and reading: "\<forall>p x y. named x \<longrightarrow> named y \<longrightarrow> bondOf p x y \<longrightarrow> understood p"
  shows "understood spirit \<and> \<not> (\<forall>p. understood p \<longrightarrow> named p)"
  using assms by metis

lemma the_shared_truth_of_persons_considered_together_gives_the_greatness_of_each:
  fixes single :: "'person"
    and divineTruth groupTruth :: "'truth"
    and among :: "'person \<Rightarrow> bool"
    and truthOf :: "'person \<Rightarrow> 'truth"
    and greatness :: "'truth \<Rightarrow> 'magnitude"
  assumes present: "\<exists>p. among p"
    and one: "\<forall>p. truthOf p = divineTruth"
    and common: "\<forall>p. among p \<longrightarrow> truthOf p = groupTruth"
  shows "groupTruth = truthOf single \<and> greatness groupTruth = greatness (truthOf single) \<and> (\<forall>t. (\<forall>p. among p \<longrightarrow> truthOf p = t) \<longrightarrow> t = groupTruth)"
  using assms by metis

lemma equal_greatness_of_the_father_alone_and_the_three_together_is_compatible_with_perpetual_company:
  fixes father son :: "'person"
    and divineTruth groupTruth :: "'truth"
    and among paternal :: "'person \<Rightarrow> bool"
    and truthOf :: "'person \<Rightarrow> 'truth"
    and greatness :: "'truth \<Rightarrow> 'magnitude"
    and togetherAt :: "'person \<Rightarrow> 'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes included: "among father"
    and one: "\<forall>p. truthOf p = divineTruth"
    and common: "\<forall>p. among p \<longrightarrow> truthOf p = groupTruth"
    and fatherhood: "paternal father"
    and uniqueFather: "\<forall>p. paternal p \<longrightarrow> p = father"
    and distinct: "son \<noteq> father"
    and inseparable: "\<forall>t. togetherAt father son t"
  shows "greatness (truthOf father) = greatness groupTruth \<and> (\<forall>p. paternal p \<longleftrightarrow> p = father) \<and> \<not> (\<exists>t. \<forall>p. togetherAt father p t \<longrightarrow> p = father)"
proof -
 have magnitude: "groupTruth = truthOf father \<and> greatness groupTruth = greatness (truthOf father) \<and> (\<forall>t. (\<forall>p. among p \<longrightarrow> truthOf p = t) \<longrightarrow> t = groupTruth)"
   by (rule the_shared_truth_of_persons_considered_together_gives_the_greatness_of_each[where single=father and divineTruth=divineTruth and groupTruth=groupTruth and among=among and truthOf=truthOf and greatness=greatness, OF _ one common]; use included in blast)
 show ?thesis using magnitude fatherhood uniqueFather distinct inseparable by metis
qed

lemma the_exclusives_about_the_sons_name_and_knowledge_of_the_father_preserve_common_divine_knowledge:
  fixes father son spirit :: "'person"
    and name fatherAsKnown :: "'object"
    and nature :: "'person \<Rightarrow> 'nature"
    and knows :: "'nature \<Rightarrow> 'object \<Rightarrow> bool"
  assumes first: "nature father = nature son"
    and third: "nature spirit = nature son"
    and persons: "father \<noteq> son"
    and apocalypse: "knows (nature son) name"
    and gospel: "knows (nature son) fatherAsKnown"
  shows "(knows (nature father) name \<and> knows (nature spirit) name) \<and> (knows (nature father) fatherAsKnown \<and> knows (nature spirit) fatherAsKnown) \<and> \<not> (\<forall>p. knows (nature p) name \<longrightarrow> p = son)"
  using assms by metis

lemma identity_of_divine_will_and_power_excludes_the_deficit_required_for_compulsion:
  fixes will power god :: "'reality"
    and outranks :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and forcedAgainstWill :: "'event \<Rightarrow> bool"
  assumes volition: "will = god"
    and ability: "power = god"
    and strict: "\<forall>x. \<not> outranks x x"
    and deficit: "\<forall>x. forcedAgainstWill x \<longrightarrow> outranks will power"
  shows "will = power \<and> \<not> outranks will power \<and> (\<forall>x. \<not> forcedAgainstWill x)"
  using assms by metis

lemma the_psalmists_divine_years_are_present_with_the_saints_without_passing_like_temporal_years:
  fixes years eternity essence temporalYear :: "'reality"
    and saints :: "'community"
    and passes :: "'reality \<Rightarrow> bool"
    and presentIn :: "'reality \<Rightarrow> 'community \<Rightarrow> bool"
  assumes psalm: "presentIn years saints"
    and yearsEternal: "years = eternity"
    and simplicity: "eternity = essence"
    and immutable: "\<not> passes essence"
    and succession: "passes temporalYear"
  shows "years = essence \<and> presentIn essence saints \<and> \<not> passes years \<and> temporalYear \<noteq> years"
  using assms by metis

lemma predicating_one_kind_of_several_subjects_does_not_decide_whether_the_essence_of_those_subjects_is_numerically_one:
  fixes father son peter paul :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and human divine :: "'person \<Rightarrow> bool"
  assumes persons: "father \<noteq> son"
    and one: "nature father = nature son"
    and deity: "divine father \<and> divine son"
    and men: "human peter \<and> human paul"
    and individuals: "peter \<noteq> paul"
  shows "(\<exists>x y. x \<noteq> y \<and> human x \<and> human y) \<and> (\<exists>x y. x \<noteq> y \<and> divine x \<and> divine y \<and> nature x = nature y) \<and> \<not> (\<forall>x y. nature x = nature y \<longrightarrow> x = y)"
proof -
 note counted = divine_nature_does_not_count_persons_as_individual_natures[where father=father and son=son and nature=nature, OF persons one]
 show ?thesis using counted persons one deity men individuals by blast
qed

lemma particularity_of_the_hypostasis_can_coexist_with_the_whole_nature_and_an_act_proper_to_that_one_person:
  fixes father word :: "'person"
    and properShare assumesHumanity :: "'person \<Rightarrow> bool"
    and intrinsic :: "'perfection \<Rightarrow> bool"
    and possesses :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes whole: "\<forall>p a. intrinsic a \<longrightarrow> possesses p a"
    and missingPerfection: "\<forall>p. properShare p \<longrightarrow> (\<exists>a. intrinsic a \<and> \<not> possesses p a)"
    and distinct: "father \<noteq> word"
    and incarnation: "assumesHumanity word"
    and proper: "\<forall>p. assumesHumanity p \<longrightarrow> p = word"
  shows "(\<not> properShare father \<and> \<not> properShare word) \<and> (assumesHumanity word \<and> \<not> assumesHumanity father) \<and> \<not> (\<forall>p q. (\<forall>a. intrinsic a \<longrightarrow> possesses p a \<and> possesses q a) \<longrightarrow> assumesHumanity p \<longrightarrow> assumesHumanity q)"
proof -
 have complete: "\<forall>p. \<not> properShare p" using no_person_possesses_only_a_part[where properShare=properShare and intrinsic=intrinsic and possesses=possesses, OF whole missingPerfection] .
 have unique: "\<not> assumesHumanity father" using distinct proper by blast
 have shared: "\<forall>a. intrinsic a \<longrightarrow> possesses word a \<and> possesses father a" using whole by blast
 show ?thesis using complete unique incarnation shared by blast
qed

lemma god_applies_to_the_three_together_and_to_each_while_father_cannot_be_predicated_under_both_scopes:
  fixes father son :: "'person"
    and each :: "'person \<Rightarrow> 'scope"
    and together :: "'scope"
    and included :: "'scope \<Rightarrow> 'person \<Rightarrow> bool"
    and divine :: "'person \<Rightarrow> bool"
    and saysGod saysFather :: "'scope \<Rightarrow> bool"
  assumes single: "\<forall>p q. included (each p) q \<longleftrightarrow> q = p"
    and members: "included together father \<and> included together son"
    and distinct: "father \<noteq> son"
    and allDivine: "\<forall>p. included together p \<longrightarrow> divine p"
    and godRule: "\<forall>s. saysGod s \<longleftrightarrow> (\<forall>p. included s p \<longrightarrow> divine p)"
    and fatherRule: "\<forall>s. saysFather s \<longleftrightarrow> (\<forall>p. included s p \<longrightarrow> p = father)"
  shows "(saysGod together \<and> saysGod (each father) \<and> saysGod (each son)) \<and> (saysFather (each father) \<and> \<not> saysFather (each son) \<and> \<not> saysFather together)"
proof -
 have membersGod: "divine father" "divine son" using members allDivine by blast+
 have singly: "\<And>p. divine p \<Longrightarrow> saysGod (each p)" using single godRule by metis
 have personal: "saysFather (each father)" "\<not> saysFather (each son)" "\<not> saysFather together"
   using single fatherRule distinct members by metis+
 show ?thesis using allDivine godRule membersGod singly personal by blast
qed

lemma the_ground_of_indwelling_in_the_whole_common_nature_covers_the_sons_two_directions_as_well_as_those_of_father_and_spirit:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and entireIn :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
    and indwells :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes persons: "father \<noteq> son"
    and sonNature: "nature father = nature son"
    and spiritNature: "nature father = nature spirit"
    and whole: "\<forall>p. entireIn (nature p) p"
    and meaning: "\<forall>x y. entireIn (nature x) y \<longrightarrow> indwells x y"
  shows "(indwells father son \<and> indwells father spirit) \<and> (indwells son father \<and> indwells son spirit) \<and> (indwells spirit father \<and> indwells spirit son) \<and> \<not> (\<forall>x y. nature x = nature y \<longrightarrow> x = y)"
proof -
 note separate = divine_nature_does_not_count_persons_as_individual_natures[where father=father and son=son and nature=nature, OF persons sonNature]
 have present: "\<And>x y. nature x = nature y \<Longrightarrow> indwells x y" using meaning whole by metis
 show ?thesis using present sonNature spiritNature separate by metis
qed

lemma hilarys_reciprocal_indwelling_cannot_mean_that_each_of_two_distinct_persons_is_spatially_enclosed_by_the_other:
  fixes father son :: "'person"
    and indwells enclosedBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes persons: "father \<noteq> son"
    and both: "indwells father son \<and> indwells son father"
    and containers: "\<forall>x y. enclosedBy x y \<longrightarrow> enclosedBy y x \<longrightarrow> x = y"
  shows "\<not> (enclosedBy father son \<and> enclosedBy son father) \<and> \<not> (\<forall>x y. indwells x y \<longrightarrow> enclosedBy x y) \<and> \<not> (\<forall>x y. indwells x y \<longrightarrow> x = y)"
  using assms by metis

lemma a_prophets_representation_and_the_natural_sons_revelation_of_the_father_are_different_ways_of_god_working_through_one_sent:
  fixes father son prophet :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and sentBy worksThrough :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and revealsNatureOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sonsMission: "sentBy son father"
    and propheticMission: "sentBy prophet father"
    and voice: "\<forall>x. sentBy x father \<longrightarrow> worksThrough father x"
    and sonship: "nature son = nature father"
    and servant: "nature prophet \<noteq> nature father"
    and image: "\<forall>x. sentBy x father \<longrightarrow> nature x = nature father \<longrightarrow> revealsNatureOf x father"
  shows "(worksThrough father son \<and> worksThrough father prophet) \<and> (revealsNatureOf son father \<and> nature prophet \<noteq> nature father) \<and> son \<noteq> prophet \<and> \<not> (\<forall>x. worksThrough father x \<longrightarrow> nature x = nature father)"
  using assms by metis

lemma seeing_the_father_in_the_son_as_his_image_preserves_the_distinction_of_the_persons_in_the_words_to_philip:
  fixes father son :: "'person"
    and philip :: "'observer"
    and nature :: "'person \<Rightarrow> 'nature"
    and sees knowsThroughImage :: "'observer \<Rightarrow> 'person \<Rightarrow> bool"
    and imageOf begottenOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sight: "sees philip son"
    and likeness: "imageOf son father"
    and birth: "begottenOf son father"
    and irreflexive: "\<forall>p. \<not> begottenOf p p"
    and common: "nature son = nature father"
    and vision: "\<forall>v x y. sees v x \<longrightarrow> imageOf x y \<longrightarrow> nature x = nature y \<longrightarrow> knowsThroughImage v y"
  shows "(sees philip son \<and> knowsThroughImage philip father) \<and> son \<noteq> father \<and> (\<exists>p q. nature p = nature q \<and> p \<noteq> q) \<and> \<not> (\<forall>v p q. sees v p \<longrightarrow> knowsThroughImage v q \<longrightarrow> p = q)"
  using assms by metis

lemma the_company_named_in_the_objection_excludes_the_solitude_of_each_person_at_every_time:
  fixes father son spirit :: "'person"
    and together :: "'person \<Rightarrow> 'person \<Rightarrow> 'time \<Rightarrow> bool"
    and solitary :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes distinct: "father \<noteq> son"
    and third: "spirit \<noteq> father"
    and firstTwo: "\<forall>t. together father son t \<and> together son father t"
    and both: "\<forall>t. together spirit father t \<and> together spirit son t"
    and solitude: "\<forall>p t q. solitary p t \<longrightarrow> together p q t \<longrightarrow> p = q"
  shows "(\<forall>t. \<not> solitary father t \<and> \<not> solitary son t \<and> \<not> solitary spirit t) \<and> (\<forall>t. together spirit father t \<and> together spirit son t)"
  using assms by metis

lemma each_of_the_three_personal_titles_can_be_proper_to_one_bearer_without_the_bearers_ever_being_solitary:
  fixes father son spirit :: "'person"
    and paternity filiation procession :: "'title"
    and bearer :: "'title \<Rightarrow> 'person"
    and hasTitle :: "'person \<Rightarrow> 'title \<Rightarrow> bool"
    and together :: "'person \<Rightarrow> 'person \<Rightarrow> 'time \<Rightarrow> bool"
    and solitary :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes distinct: "father \<noteq> son"
    and third: "spirit \<noteq> father"
    and other: "son \<noteq> spirit"
    and firstTwo: "\<forall>t. together father son t \<and> together son father t"
    and both: "\<forall>t. together spirit father t \<and> together spirit son t"
    and solitude: "\<forall>p t q. solitary p t \<longrightarrow> together p q t \<longrightarrow> p = q"
    and proper: "\<forall>p n. hasTitle p n \<longleftrightarrow> p = bearer n"
    and names: "bearer paternity = father \<and> bearer filiation = son \<and> bearer procession = spirit"
  shows "(\<forall>t. \<not> solitary father t \<and> \<not> solitary son t \<and> \<not> solitary spirit t) \<and> (hasTitle father paternity \<and> hasTitle son filiation \<and> hasTitle spirit procession) \<and> (\<not> hasTitle son paternity \<and> \<not> hasTitle spirit paternity) \<and> (\<not> hasTitle father filiation \<and> \<not> hasTitle spirit filiation) \<and> (\<not> hasTitle father procession \<and> \<not> hasTitle son procession)"
proof -
 note company = the_company_named_in_the_objection_excludes_the_solitude_of_each_person_at_every_time[where father=father and son=son and spirit=spirit and together=together and solitary=solitary, OF distinct third firstTwo both solitude]
 show ?thesis using company proper names distinct third other by metis
qed

lemma reading_the_one_true_god_of_both_named_persons_excludes_the_arian_inference_while_leaving_room_for_the_unnamed_spirit:
  fixes father son spirit :: "'person"
    and named understood trueGod :: "'person \<Rightarrow> bool"
    and bondOf :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes names: "named father \<and> named son"
    and silence: "\<not> named spirit"
    and peace: "bondOf spirit father son"
    and meaning: "\<forall>p x y. named x \<longrightarrow> named y \<longrightarrow> bondOf p x y \<longrightarrow> understood p"
    and commonReading: "\<forall>p. named p \<longrightarrow> trueGod p"
    and persons: "father \<noteq> son"
  shows "(trueGod father \<and> trueGod son) \<and> \<not> (\<forall>p. trueGod p \<longrightarrow> p = father) \<and> (understood spirit \<and> \<not> named spirit) \<and> \<not> (\<forall>p. understood p \<longrightarrow> named p)"
proof -
 note bond = an_unmentioned_person_can_be_understood_in_the_unity_named_by_john[where father=father and son=son and spirit=spirit and named=named and understood=understood and bondOf=bondOf, OF conjunct1[OF names] conjunct2[OF names] silence peace meaning]
 show ?thesis using bond commonReading names persons silence by blast
qed

lemma maximinus_cannot_infer_proper_parts_from_plural_predications_without_dividing_his_own_simple_power:
  fixes father :: "'power"
    and goodness wisdom mercy might :: "'name"
    and applies properPart :: "'name \<Rightarrow> 'power \<Rightarrow> bool"
    and composed :: "'power \<Rightarrow> bool"
  assumes names: "applies goodness father \<and> applies wisdom father \<and> applies mercy father \<and> applies might father"
    and distinct: "goodness \<noteq> wisdom"
    and simple: "\<not> composed father"
    and composition: "\<forall>n p. properPart n p \<longrightarrow> composed p"
  shows "(applies goodness father \<and> applies wisdom father \<and> applies mercy father \<and> applies might father) \<and> (\<forall>n. \<not> properPart n father) \<and> (\<exists>n m. n \<noteq> m \<and> applies n father \<and> applies m father \<and> \<not> properPart n father \<and> \<not> properPart m father) \<and> \<not> (\<forall>n p. applies n p \<longrightarrow> properPart n p)"
  using assms by metis

lemma the_counterexample_from_the_fathers_names_and_the_positive_premise_of_each_persons_fullness_do_distinct_work:
  fixes father :: "'person"
    and goodness wisdom mercy might :: "'name"
    and names partOf :: "'name \<Rightarrow> 'person \<Rightarrow> bool"
    and composed :: "'person \<Rightarrow> bool"
    and share :: "'person \<Rightarrow> bool"
    and intrinsic :: "'perfection \<Rightarrow> bool"
    and has :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes predicateNames: "names goodness father \<and> names wisdom father \<and> names mercy father \<and> names might father"
    and different: "goodness \<noteq> wisdom"
    and simple: "\<not> composed father"
    and composition: "\<forall>n x. partOf n x \<longrightarrow> composed x"
    and full: "\<forall>x f. intrinsic f \<longrightarrow> has x f"
    and onlyPart: "\<forall>x. share x \<longrightarrow> (\<exists>f. intrinsic f \<and> \<not> has x f)"
  shows "(\<not> (\<forall>n x. names n x \<longrightarrow> partOf n x)) \<and> (\<forall>x. \<not> share x)"
proof -
 note example = maximinus_cannot_infer_proper_parts_from_plural_predications_without_dividing_his_own_simple_power[where father=father and goodness=goodness and wisdom=wisdom and mercy=mercy and might=might and applies=names and properPart=partOf and composed=composed, OF predicateNames different simple composition]
 note entire = no_person_possesses_only_a_part[where properShare=share and intrinsic=intrinsic and possesses=has, OF full onlyPart]
 show ?thesis using example entire by blast
qed

lemma augustines_two_tests_for_supreme_unity_distinguish_the_community_of_nature_from_agreement_of_wills:
  fixes sameNature consent oneByNature supreme :: "'case \<Rightarrow> bool"
  assumes natural: "\<forall>c. oneByNature c \<longleftrightarrow> sameNature c"
    and highest: "\<forall>c. supreme c \<longleftrightarrow> (oneByNature c \<and> consent c)"
  shows "(\<forall>c. sameNature c \<longrightarrow> \<not> consent c \<longrightarrow> oneByNature c \<and> \<not> supreme c) \<and> (\<forall>c. \<not> sameNature c \<longrightarrow> \<not> oneByNature c \<and> \<not> supreme c) \<and> (\<forall>c. sameNature c \<longrightarrow> consent c \<longrightarrow> supreme c)"
  using assms by metis

lemma the_exhortation_to_believe_and_seek_understanding_does_not_make_faith_sufficient_for_present_comprehension:
  fixes hearer :: "'person"
    and believes grasps seeks shouldPray :: "'person \<Rightarrow> bool"
  assumes lit: "believes hearer"
    and difficulty: "\<not> grasps hearer"
    and isaiah: "\<forall>p. \<not> believes p \<longrightarrow> \<not> grasps p"
    and invitation: "\<forall>p. believes p \<longrightarrow> \<not> grasps p \<longrightarrow> seeks p \<and> shouldPray p"
  shows "(believes hearer \<and> \<not> grasps hearer \<and> seeks hearer \<and> shouldPray hearer) \<and> (\<forall>p. grasps p \<longrightarrow> \<not> \<not> believes p) \<and> \<not> (\<forall>p. believes p \<longrightarrow> grasps p)"
  using assms by metis

lemma one_common_divinity_excludes_a_person_earlier_in_duration_greater_in_magnitude_or_higher_in_power:
  fixes nature :: "'person \<Rightarrow> 'nature"
    and earlier greater stronger :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes one: "\<forall>p q. nature p = nature q"
    and timeOrder: "\<forall>p q. earlier p q \<longrightarrow> nature p \<noteq> nature q"
    and magnitude: "\<forall>p q. greater p q \<longrightarrow> nature p \<noteq> nature q"
    and power: "\<forall>p q. stronger p q \<longrightarrow> nature p \<noteq> nature q"
  shows "\<forall>p q. \<not> earlier p q \<and> \<not> greater p q \<and> \<not> stronger p q"
using assms by auto

lemma distinguishing_the_words_eternity_power_and_greatness_does_not_introduce_three_realities_in_the_divine_essence:
  fixes eternity greatness power :: "'word"
    and essence :: "'being"
    and denotes :: "'word \<Rightarrow> 'being"
  assumes names: "eternity \<noteq> greatness \<and> greatness \<noteq> power \<and> eternity \<noteq> power"
    and eternal: "denotes eternity = essence"
    and great: "denotes greatness = essence"
    and mighty: "denotes power = essence"
  shows "(denotes eternity = denotes greatness \<and> denotes greatness = denotes power) \<and> (eternity \<noteq> power \<and> greatness \<noteq> power) \<and> \<not> (\<forall>x y. denotes x = denotes y \<longrightarrow> x = y)"
using assms by auto

lemma the_divine_greatness_of_father_and_son_together_is_their_one_essence_under_another_description:
  fixes father son both :: "'subject"
    and essence greatness :: "'subject \<Rightarrow> 'value"
  assumes identify: "\<forall>p. greatness p = essence p"
    and shared: "essence father = essence son \<and> essence both = essence father"
  shows "greatness father = greatness son \<and> greatness both = greatness father \<and> greatness both = greatness son"
using assms by auto

lemma a_whole_nature_in_each_hypostasis_allows_one_person_to_assume_humanity_without_the_other_two_doing_so:
  fixes father son :: "'person"
    and properShare assumesHumanity :: "'person \<Rightarrow> bool"
    and intrinsic :: "'perfection \<Rightarrow> bool"
    and possesses :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes full: "\<forall>p x. intrinsic x \<longrightarrow> possesses p x"
    and partCondition: "\<forall>p. properShare p \<longrightarrow> (\<exists>x. intrinsic x \<and> \<not> possesses p x)"
    and incarnation: "assumesHumanity son \<and> \<not> assumesHumanity father"
  shows "(\<forall>p. \<not> properShare p) \<and> son \<noteq> father \<and> \<not> (\<forall>p q. \<not> properShare p \<longrightarrow> \<not> properShare q \<longrightarrow> (assumesHumanity p \<longleftrightarrow> assumesHumanity q))"
proof -
 note entire = no_person_possesses_only_a_part[where properShare=properShare and intrinsic=intrinsic and possesses=possesses, OF full partCondition]
 show ?thesis using entire incarnation by blast
qed

lemma failure_to_supply_a_bodily_example_of_reciprocal_indwelling_cannot_exclude_the_revealed_nonbodily_case:
  fixes indwelling :: "'case"
    and bodilyExample revealed possible :: "'case \<Rightarrow> bool"
  assumes noExample: "\<not> bodilyExample indwelling"
    and john: "revealed indwelling"
    and warrant: "\<forall>c. revealed c \<longrightarrow> possible c"
  shows "possible indwelling \<and> \<not> (\<forall>c. possible c \<longrightarrow> bodilyExample c) \<and> \<not> (\<forall>c. \<not> bodilyExample c \<longrightarrow> \<not> possible c)"
using assms by auto

lemma the_absence_of_room_for_growth_excludes_an_increase_when_other_perfect_persons_are_counted:
  fixes single :: "'person"
    and group :: "'group"
    and intrinsic :: "'perfection \<Rightarrow> bool"
    and has :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
    and greater :: "'group \<Rightarrow> 'person \<Rightarrow> bool"
  assumes complete: "\<forall>p x. intrinsic x \<longrightarrow> has p x"
    and increase: "\<forall>g p. greater g p \<longrightarrow> (\<exists>x. intrinsic x \<and> \<not> has p x)"
  shows "\<not> greater group single \<and> (\<forall>g p. \<not> greater g p)"
using complete increase by blast

lemma the_three_horses_test_turns_the_generic_and_specific_names_into_the_same_number_of_counted_individuals:
  fixes horses divine :: "'case"
    and speciesCount genusCount :: "'case \<Rightarrow> nat"
    and underGenus :: "'case \<Rightarrow> bool"
  assumes horsesCase: "underGenus horses \<and> speciesCount horses = 3"
    and countRule: "\<forall>c. underGenus c \<longrightarrow> genusCount c = speciesCount c"
    and confession: "speciesCount divine = 3 \<and> genusCount divine = 1"
  shows "genusCount horses = 3 \<and> \<not> underGenus divine"
using assms by auto

lemma the_patriarchs_test_distinguishes_three_individual_humans_from_three_persons_sharing_one_divine_existence:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and threeIndividuals :: "bool"
  assumes distinction: "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
    and one: "nature father = nature son \<and> nature son = nature spirit"
    and analogy: "threeIndividuals \<longrightarrow> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
  shows "(father \<noteq> spirit \<and> nature father = nature spirit) \<and> \<not> threeIndividuals"
proof -
 note cannot = enumerable_personal_distinction_need_not_be_a_difference_of_individual_divine_natures[where father=father and son=son and nature=nature, OF distinction[THEN conjunct1] one[THEN conjunct1]]
 show ?thesis using cannot distinction one analogy by auto
qed

lemma the_single_numerical_essence_cannot_be_a_genus_partitioned_into_the_three_persons_as_its_species:
  fixes oneEssence animal :: "'subject"
    and fatherKind sonKind :: "'species"
    and numericalOne :: "'subject \<Rightarrow> bool"
    and hasSpecies :: "'subject \<Rightarrow> 'species \<Rightarrow> bool"
    and proposed :: "bool"
  assumes singular: "numericalOne oneEssence \<and> numericalOne animal"
    and instanceRule: "\<forall>x a b. numericalOne x \<longrightarrow> hasSpecies x a \<longrightarrow> hasSpecies x b \<longrightarrow> a = b"
    and different: "fatherKind \<noteq> sonKind"
    and hypothesis: "proposed \<longrightarrow> hasSpecies oneEssence fatherKind \<and> hasSpecies oneEssence sonKind"
  shows "\<not> proposed \<and> \<not> (hasSpecies animal fatherKind \<and> hasSpecies animal sonKind)"
using assms by auto

lemma the_equality_of_bodily_constitution_and_disposition_does_not_make_three_humans_equal_in_magnitude_to_one:
  fixes human divine :: "'case"
    and one pair :: "'case \<Rightarrow> nat"
    and sharedConstitution :: "'case \<Rightarrow> bool"
  assumes exemplars: "sharedConstitution human \<and> one human + 1 \<le> pair human"
    and divineEquality: "pair divine = one divine"
    and applied: "sharedConstitution divine \<longrightarrow> one divine + 1 \<le> pair divine"
  shows "sharedConstitution human \<and> \<not> sharedConstitution divine \<and> human \<noteq> divine"
proof -
 note noModel = the_gold_statue_model_requires_an_increase_absent_from_divine_greatness[where one="one divine" and pair="pair divine" and materialPartition="sharedConstitution divine", OF divineEquality applied]
 show ?thesis using exemplars noModel by auto
qed

lemma the_four_excluded_analogies_fail_for_distinct_reasons_of_counting_or_addition:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and material likeness genus species :: "bool"
    and larger :: "bool"
  assumes unity: "nature father = nature son"
    and distinct: "father \<noteq> son"
    and magnitude: "\<not> larger"
    and adding: "(material \<or> likeness) \<longrightarrow> larger"
    and counting: "(genus \<or> species) \<longrightarrow> (\<forall>x y. nature x = nature y \<longrightarrow> x = y)"
  shows "\<not> (material \<or> likeness) \<and> \<not> (genus \<or> species) \<and> \<not> (material \<or> likeness \<or> genus \<or> species)"
proof -
 note counts = divine_nature_does_not_count_persons_as_individual_natures[where father=father and son=son and nature=nature, OF distinct unity]
 show ?thesis using counts magnitude adding counting by blast
qed

lemma agreement_about_who_is_named_god_leaves_open_the_question_whether_the_persons_are_separate_instances:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and calledGod :: "'person \<Rightarrow> bool"
  assumes commonName: "calledGod father \<and> calledGod son"
    and persons: "father \<noteq> son"
    and one: "nature father = nature son"
  shows "(calledGod father \<and> calledGod son) \<and> \<not> (\<forall>p q. calledGod p \<longrightarrow> calledGod q \<longrightarrow> p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
using assms by auto

lemma the_three_can_be_distinguished_in_a_count_without_contributing_three_distinct_natures_to_it:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes distinction: "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
    and unity: "nature father = nature son \<and> nature son = nature spirit"
  shows "(son \<noteq> father \<and> \<not> (spirit = father \<or> spirit = son)) \<and> (nature father = nature son \<and> nature father = nature spirit) \<and> \<not> (\<forall>a b. a \<noteq> b \<longrightarrow> nature a \<noteq> nature b)"
proof -
 note counted = enumerable_personal_distinction_need_not_be_a_difference_of_individual_divine_natures[where father=father and son=son and nature=nature, OF distinction[THEN conjunct1] unity[THEN conjunct1]]
 show ?thesis using counted distinction unity by auto
qed

lemma an_equal_truth_of_being_across_all_the_counted_persons_gives_both_directions_of_equality_in_greatness:
  fixes group single :: "'subject"
    and greater truer :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and truthOf :: "'subject \<Rightarrow> 'subject"
  assumes byTruth: "\<forall>x y. greater x y \<longrightarrow> truer x y"
    and strict: "\<forall>x y. truer x y \<longrightarrow> truthOf x \<noteq> truthOf y"
    and oneTruth: "truthOf group = truthOf single"
  shows "\<not> greater group single \<and> \<not> greater single group"
proof -
 show ?thesis using divine_greatness_does_not_add_across_persons[where together=group and singly=single and greater=greater and truer=truer and truthOf=truthOf, OF byTruth strict oneTruth] divine_greatness_does_not_add_across_persons[where together=single and singly=group and greater=greater and truer=truer and truthOf=truthOf, OF byTruth strict oneTruth[symmetric]] by blast
qed

lemma the_numeric_qualification_trine_is_compatible_with_equal_greatness_while_triple_as_an_additive_description_is_not:
  fixes father son spirit :: "'person"
    and triple larger truer :: "bool"
  assumes three: "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
    and measure: "larger \<longrightarrow> truer"
    and one: "\<not> truer"
    and additive: "triple \<longrightarrow> larger"
  shows "(father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit) \<and> \<not> triple \<and> \<not> ((father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit) \<longrightarrow> triple)"
proof -
 note ruledOut = an_increase_in_divine_greatness_would_require_more_truth_of_being[where greaterInGreatness=larger and greaterInTruth=truer and tripleComposition=triple, OF measure one additive]
 show ?thesis using ruledOut three by blast
qed

lemma complete_mutual_indwelling_has_no_spatial_boundary_which_would_limit_a_person_to_only_one_of_the_others:
  fixes nature :: "'person \<Rightarrow> 'nature"
    and inPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes whole: "\<forall>x y. nature x = nature y"
    and presence: "\<forall>x y. nature x = nature y \<longrightarrow> inPerson x y"
  shows "(\<forall>x y. inPerson x y \<and> inPerson y x) \<and> (\<forall>x. (\<forall>y. inPerson y x) \<and> (\<forall>y. inPerson x y))"
using assms by auto

lemma every_work_possible_for_father_and_son_together_is_within_the_power_received_by_the_spirit:
  fixes father son spirit pair three :: "'work \<Rightarrow> bool"
  assumes proceeds: "\<forall>w. father w \<longrightarrow> spirit w"
    and born: "\<forall>w. father w \<longrightarrow> son w"
    and almighty: "\<forall>w. father w"
  shows "\<not> (\<exists>w. pair w \<and> \<not> spirit w) \<and> \<not> (\<exists>w. three w \<and> (\<not> father w \<or> \<not> son w \<or> \<not> spirit w))"
using assms by auto

lemma a_recipient_who_receives_all_the_donors_natural_perfections_is_unlike_a_needy_recipient_who_still_lacks_one:
  fixes possessed shared needed essential :: "'good \<Rightarrow> bool"
    and item :: "'good"
  assumes intrinsic: "\<forall>g. possessed g \<longrightarrow> essential g"
    and allThings: "\<forall>g. essential g \<longrightarrow> possessed g \<longrightarrow> shared g"
    and given: "possessed item"
    and want: "\<not> needed item"
  shows "\<not> (\<exists>g. possessed g \<and> \<not> shared g) \<and> (\<exists>g. shared g \<and> \<not> needed g)"
using assms the_son_lacks_no_essential_power[OF intrinsic allThings] by blast

lemma the_two_scriptural_tests_of_a_supposed_surplus_in_the_fathers_power_use_distinct_middle_terms:
  fixes fatherHas sonHas essential :: "'good \<Rightarrow> bool"
    and fatherDoes sonDoes sonCan :: "'work \<Rightarrow> bool"
  assumes intrinsic: "\<forall>g. fatherHas g \<longrightarrow> essential g"
    and allThings: "\<forall>g. essential g \<longrightarrow> fatherHas g \<longrightarrow> sonHas g"
    and sameWorks: "\<forall>w. fatherDoes w \<longrightarrow> sonDoes w"
    and ability: "\<forall>w. sonDoes w \<longrightarrow> sonCan w"
  shows "\<not> (\<exists>g. fatherHas g \<and> \<not> sonHas g) \<and> \<not> (\<exists>w. fatherDoes w \<and> \<not> sonCan w)"
using assms the_son_lacks_no_essential_power[OF intrinsic allThings] by blast

lemma being_begotten_and_communicating_the_whole_substance_explain_why_the_son_receives_what_the_father_has_from_no_one:
  fixes father son :: "'person"
    and power :: "'good"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and belongs :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and gives :: "'person \<Rightarrow> 'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes birth: "begets father son"
    and underived: "\<forall>p. \<not> begets p father"
    and property: "belongs father power"
    and transfer: "\<forall>p q g. begets p q \<longrightarrow> belongs p g \<longrightarrow> gives p q g"
    and byBirth: "\<forall>p. gives p father power \<longrightarrow> begets p father"
  shows "gives father son power \<and> \<not> (\<exists>p. gives p father power)"
using assms by auto

lemma the_dilemma_about_equal_or_lesser_power_is_decided_by_omnipotence_among_the_fathers_possessions:
  fixes omnipotence :: "'good"
    and fatherHas sonHas essential :: "'good \<Rightarrow> bool"
    and equal lesser :: "bool"
  assumes intrinsic: "\<forall>g. fatherHas g \<longrightarrow> essential g"
    and allThings: "\<forall>g. essential g \<longrightarrow> fatherHas g \<longrightarrow> sonHas g"
    and full: "fatherHas omnipotence"
    and alternatives: "equal \<or> lesser"
    and loss: "lesser \<longrightarrow> \<not> sonHas omnipotence"
  shows "sonHas omnipotence \<and> equal \<and> \<not> lesser"
using assms by auto

lemma generation_with_the_full_form_and_procession_with_the_same_power_yield_two_distinct_equality_comparisons:
  fixes father son spirit :: "'power"
    and able refuses envious :: "bool"
  assumes shortfall: "son \<noteq> father \<longrightarrow> \<not> able \<or> refuses"
    and almighty: "able"
    and motive: "refuses \<longrightarrow> envious"
    and good: "\<not> envious"
    and procession: "spirit = father"
  shows "son = father \<and> spirit = father \<and> spirit = son"
proof -
  have eq: "son = father" by (rule unequal_generation_would_imply_weakness_or_envy[OF shortfall almighty motive good])
  show ?thesis using eq procession by simp
qed

lemma the_human_fathers_preference_for_a_better_son_stops_at_equality_where_nothing_better_is_possible:
  fixes superior equal lesser delay unable refusal envy :: "bool"
  assumes alternatives: "superior \<or> equal \<or> lesser"
    and highest: "\<not> superior"
    and shortfall: "lesser \<longrightarrow> delay \<or> unable \<or> refusal"
    and eternal: "\<not> delay"
    and almighty: "\<not> unable"
    and reluctance: "refusal \<longrightarrow> envy"
    and good: "\<not> envy"
  shows "equal \<and> \<not> superior \<and> \<not> lesser"
using assms by auto

lemma the_origin_which_places_the_son_from_the_father_imposes_neither_a_later_beginning_nor_a_different_degree:
  fixes father son :: "'person"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> 'power"
    and beginning :: "'person \<Rightarrow> 'time"
  assumes birth: "fromPerson son father"
    and underived: "\<not> fromPerson father son"
    and onePower: "degree son = degree father"
    and coeternal: "beginning son = beginning father"
  shows "\<not> (\<forall>p q. fromPerson p q \<longrightarrow> degree p \<noteq> degree q) \<and> \<not> (\<forall>p q. fromPerson p q \<longrightarrow> beginning p \<noteq> beginning q)"
proof -
  note power = asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin[OF birth underived onePower]
  show ?thesis using power birth coeternal by blast
qed

lemma the_comparison_of_one_with_three_uses_a_common_measure_and_does_not_require_the_single_person_to_exist_apart:
  fixes group single :: "'subject"
    and father son :: "'person"
    and greater truer :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and truthOf :: "'subject \<Rightarrow> 'subject"
    and withAt :: "'person \<Rightarrow> 'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes byTruth: "\<forall>x y. greater x y \<longrightarrow> truer x y"
    and strict: "\<forall>x y. truer x y \<longrightarrow> truthOf x \<noteq> truthOf y"
    and oneTruth: "truthOf group = truthOf single"
    and distinct: "son \<noteq> father"
    and company: "\<forall>t. withAt father son t"
  shows "(\<not> greater group single \<and> \<not> greater single group) \<and> \<not> (\<exists>t. \<forall>p. withAt father p t \<longrightarrow> p = father)"
proof -
  note scale = an_equal_truth_of_being_across_all_the_counted_persons_gives_both_directions_of_equality_in_greatness[OF byTruth strict oneTruth]
  show ?thesis using scale distinct company by blast
qed

lemma the_exclusive_can_deny_other_divine_natures_without_saying_that_only_the_father_is_divine:
  fixes father son :: "'person"
    and oneNature :: "'nature"
    and paternal divine :: "'person \<Rightarrow> bool"
    and divinity :: "'nature \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes fatherhood: "\<forall>p. paternal p \<longrightarrow> p = father"
    and distinct: "son \<noteq> father"
    and deity: "divine son"
    and one: "\<forall>n. divinity n \<longleftrightarrow> n = oneNature"
    and shared: "nature father = oneNature \<and> nature son = oneNature"
  shows "\<not> (\<forall>p. divine p \<longrightarrow> p = father) \<and> (divinity (nature father) \<and> divinity (nature son)) \<and> (\<forall>n. divinity n \<longrightarrow> n = oneNature)"
proof -
  note scope = alone_restricts_paternity_differently_from_divinity[where father=father and son=son and paternal=paternal and divine=divine, OF fatherhood distinct deity]
  show ?thesis using scope one shared by blast
qed

lemma the_scholastic_reservation_about_authoritative_wording_tracks_the_occasion_of_speech_as_well_as_its_sense:
  fixes own cited :: "'occasion"
    and authoritative avoids interprets :: "'occasion \<Rightarrow> bool"
    and restricts :: "'occasion \<Rightarrow> bool"
  assumes usage: "\<not> authoritative own"
    and source: "authoritative cited"
    and restraint: "\<forall>occasion. \<not> authoritative occasion \<longrightarrow> avoids occasion"
    and exposition: "\<forall>occasion. authoritative occasion \<longrightarrow> interprets occasion"
    and common: "\<forall>occasion. interprets occasion \<longrightarrow> \<not> restricts occasion"
  shows "avoids own \<and> interprets cited \<and> \<not> restricts cited \<and> own \<noteq> cited"
using assms by auto

lemma shared_natural_perfections_exclude_restricting_the_scriptural_titles_to_one_person:
  fixes father son spirit :: "'person"
    and power wisdom invisibility immortality :: "'title"
    and nature :: "'person \<Rightarrow> 'nature"
    and applies :: "'title \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes titles: "applies power (nature father) \<and> applies wisdom (nature father) \<and> applies invisibility (nature father) \<and> applies immortality (nature father)"
    and shared: "nature son = nature father \<and> nature spirit = nature father"
    and persons: "son \<noteq> father"
  shows "\<forall>title. (title = power \<or> title = wisdom \<or> title = invisibility \<or> title = immortality) \<longrightarrow> ((applies title (nature son) \<and> applies title (nature spirit)) \<and> \<not> (\<forall>p. applies title (nature p) \<longrightarrow> p = father))"
proof (intro allI impI)
  fix title
  assume listed: "title = power \<or> title = wisdom \<or> title = invisibility \<or> title = immortality"
  have first: "applies title (nature father)" using listed titles by auto
  have sons: "applies title (nature son)" using first shared by simp
  have spirits: "applies title (nature spirit)" using first shared by simp
  show "(applies title (nature son) \<and> applies title (nature spirit)) \<and> \<not> (\<forall>p. applies title (nature p) \<longrightarrow> p = father)" using sons spirits persons by blast
qed

lemma the_worship_rendered_to_each_person_supplies_a_test_of_the_claim_that_divine_worship_is_owed_to_one_person_alone:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and worshipped :: "'person \<Rightarrow> bool"
  assumes honor: "worshipped father \<and> worshipped son \<and> worshipped spirit"
    and first: "father \<noteq> son"
    and third: "spirit \<noteq> father"
    and one: "nature father = nature son \<and> nature son = nature spirit"
  shows "\<not> (\<forall>p. worshipped p \<longrightarrow> p = father) \<and> \<not> (\<forall>p. worshipped p \<longrightarrow> p = son) \<and> \<not> (\<forall>p. worshipped p \<longrightarrow> p = spirit) \<and> nature father = nature spirit"
using assms by auto

lemma a_saint_can_be_wise_by_participation_while_the_only_divine_nature_is_wise_of_itself:
  fixes god creature :: "'being"
    and ownWise receivedWise wise :: "'being \<Rightarrow> bool"
  assumes intrinsic: "ownWise god"
    and gift: "receivedWise creature"
    and possesses: "\<forall>x. ownWise x \<or> receivedWise x \<longrightarrow> wise x"
    and unique: "\<forall>x. ownWise x \<longrightarrow> x = god"
    and distinct: "creature \<noteq> god"
  shows "wise god \<and> wise creature \<and> \<not> ownWise creature \<and> \<not> (\<forall>x. wise x \<longrightarrow> x = god)"
proof -
  have godWise: "wise god" using possesses[rule_format, of god] intrinsic by blast
  have creatureWise: "wise creature" using possesses[rule_format, of creature] gift by blast
  have creatureNotOwn: "\<not> ownWise creature" using unique[rule_format, of creature] distinct by blast
  show ?thesis using godWise creatureWise creatureNotOwn distinct by blast
qed

lemma the_presence_of_both_a_holy_spirit_and_a_human_soul_adds_no_further_god_to_the_trinity:
  fixes trinity angel soul :: "'being"
    and divine :: "'being \<Rightarrow> bool"
    and withBeing :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes onlyGod: "\<forall>x. divine x \<longrightarrow> x = trinity"
    and companions: "withBeing angel trinity \<and> withBeing soul trinity"
    and distinct: "angel \<noteq> trinity \<and> soul \<noteq> trinity"
  shows "(\<exists>x. withBeing x trinity \<and> \<not> divine x) \<and> (\<not> divine angel \<and> \<not> divine soul) \<and> (\<forall>x. x \<noteq> trinity \<longrightarrow> \<not> divine x)"
proof -
  have angel: "withBeing angel trinity" using companions by simp
  have other: "angel \<noteq> trinity" using distinct by simp
  note company = the_trinity_can_be_the_only_god_while_accompanied_by_a_saint[where trinity=trinity and saint=angel and divine=divine and withBeing=withBeing, OF onlyGod angel other]
  show ?thesis using company onlyGod distinct by blast
qed

end
