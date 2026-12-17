theory Lombard_Hypostasis_And_Nature_Arguments
  imports Lombard_Sanctification_And_Divine_Agency_Arguments
begin

lemma the_common_essence_is_not_begotten_even_though_its_possessor_is_begotten:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and begotten :: "'person \<Rightarrow> bool"
    and generates :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes personal: "begotten son"
    and one: "nature father = nature son"
    and noSelf: "\<forall>n. \<not> generates n n"
  shows "begotten son \<and> \<not> generates (nature father) (nature son)"
proof (rule conjI)
  show "begotten son" by (rule personal)
  show "\<not> generates (nature father) (nature son)"
    by (rule substituting_the_same_reality_for_its_begetter_would_give_self_generation[where subject="nature father" and object="nature son" and generates=generates, OF one noSelf])
qed

lemma the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis:
  fixes father son :: "'person"
    and deity :: "'nature"
    and hasNature unitedHere :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes shared: "\<forall>p. hasNature p deity"
    and inWord: "unitedHere son deity"
    and proper: "\<forall>p. unitedHere p deity \<longrightarrow> p = son"
    and persons: "father \<noteq> son"
  shows "(\<exists>p. hasNature p deity \<and> unitedHere p deity) \<and> \<not> (\<forall>p. hasNature p deity \<longrightarrow> unitedHere p deity)"
  using assms by metis

lemma union_of_natures_in_one_person_does_not_require_conversion_of_either_nature:
  fixes divine human :: "'nature"
    and word :: "'person"
    and united :: "'person \<Rightarrow> 'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes union: "united word divine human"
    and distinct: "divine \<noteq> human"
  shows "united word divine human \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)"
  using assms by metis

lemma a_rational_soul_always_united_to_another_does_not_supply_an_antecedent_human_person:
  fixes soulExists united independentlySubsists alreadyPerson :: "'time \<Rightarrow> bool"
  assumes always: "\<forall>t. soulExists t \<longrightarrow> united t"
    and criterion: "\<forall>t. alreadyPerson t \<longrightarrow> independentlySubsists t"
    and incompatible: "\<forall>t. united t \<longrightarrow> \<not> independentlySubsists t"
  shows "\<not> (\<exists>t. soulExists t \<and> alreadyPerson t)"
  using assms by metis

lemma substitution_of_the_two_senses_of_form_yields_nature_assuming_nature:
  fixes formOfGod formOfServant divineNature humanNature :: "'reality"
    and takes :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes authority: "takes formOfGod formOfServant"
    and divine: "formOfGod = divineNature"
    and human: "formOfServant = humanNature"
  shows "takes divineNature humanNature"
  using assms by metis

lemma concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person:
  fixes human :: "'nature"
    and word :: "'person"
    and borneBy :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
    and assumed :: "'nature \<Rightarrow> bool"
  assumes humanity: "assumed human"
    and incarnation: "borneBy human word"
    and personalUnity: "\<forall>p. borneBy human p \<longrightarrow> p = word"
  shows "(\<exists>n. assumed n \<and> borneBy n word) \<and> \<not> (\<exists>p. p \<noteq> word \<and> borneBy human p)"
  using assms by metis

lemma the_contents_of_the_healing_assumption_do_not_add_an_independently_subsisting_human_person:
  fixes human :: "'nature"
    and word :: "'person"
    and flesh soul :: "'part"
    and borneBy :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
    and assumed :: "'nature \<Rightarrow> bool"
    and included :: "'part \<Rightarrow> 'nature \<Rightarrow> bool"
    and toHeal :: "'part \<Rightarrow> bool"
  assumes humanity: "assumed human"
    and incarnation: "borneBy human word"
    and personalUnity: "\<forall>p. borneBy human p \<longrightarrow> p = word"
    and parts: "included flesh human \<and> included soul human"
    and purpose: "toHeal flesh \<and> toHeal soul"
  shows "(\<exists>n. assumed n \<and> borneBy n word \<and> included flesh n \<and> included soul n) \<and> (toHeal flesh \<and> toHeal soul) \<and> \<not> (\<exists>p. p \<noteq> word \<and> borneBy human p)"
proof -
 have one: "(\<exists>n. assumed n \<and> borneBy n word) \<and> \<not> (\<exists>p. p \<noteq> word \<and> borneBy human p)"
  by (rule concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person[where human=human and word=word and borneBy=borneBy and assumed=assumed, OF humanity incarnation personalUnity])
 show ?thesis using one humanity incarnation parts purpose by blast
qed

lemma the_councils_exclusion_of_a_common_personal_assumption_allows_the_nature_to_be_united_in_one_person:
  fixes father son spirit :: "'person"
    and deity :: "'nature"
    and hasNature unitedHere :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and works :: "'person \<Rightarrow> bool"
  assumes common: "\<forall>p. hasNature p deity"
    and one: "unitedHere son deity"
    and exclusive: "\<forall>p. unitedHere p deity \<longrightarrow> p = son"
    and distinct: "father \<noteq> son"
    and alsoDistinct: "spirit \<noteq> son"
    and acts: "works father \<and> works son \<and> works spirit"
  shows "((\<forall>p. hasNature p deity \<longrightarrow> unitedHere p deity) \<longrightarrow> unitedHere father deity \<and> unitedHere spirit deity) \<and> (\<exists>p. hasNature p deity \<and> unitedHere p deity) \<and> (works father \<and> \<not> unitedHere father deity) \<and> (works spirit \<and> \<not> unitedHere spirit deity) \<and> works son"
proof -
 have account: "(\<exists>p. hasNature p deity \<and> unitedHere p deity) \<and> \<not> (\<forall>p. hasNature p deity \<longrightarrow> unitedHere p deity)"
  by (rule the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis[where father=father and son=son and deity=deity and hasNature=hasNature and unitedHere=unitedHere, OF common one exclusive distinct])
 show ?thesis using common account acts exclusive distinct alsoDistinct by blast
qed

lemma the_separated_soul_existing_on_its_own_and_christs_soul_personally_united_to_the_word_have_different_verdicts_in_lombards_account:
  fixes apartSoul christsSoul :: "'subject"
    and rational standingAlone personallyJoined calledPerson :: "'subject \<Rightarrow> bool"
  assumes souls: "rational apartSoul \<and> rational christsSoul"
    and apart: "standingAlone apartSoul"
    and joined: "personallyJoined christsSoul"
    and exclusive: "\<forall>x. personallyJoined x \<longrightarrow> \<not> standingAlone x"
    and criterion: "\<forall>x. rational x \<longrightarrow> (calledPerson x \<longleftrightarrow> standingAlone x)"
  shows "(calledPerson apartSoul \<and> \<not> calledPerson christsSoul) \<and> \<not> (\<forall>x. rational x \<longrightarrow> calledPerson x) \<and> \<not> (\<forall>x. rational x \<longrightarrow> \<not> calledPerson x)"
  using assms by blast

lemma the_toledan_confession_of_the_man_assumed_and_its_exclusion_of_flesh_without_soul_allow_one_personal_bearer:
  fixes human :: "'nature"
    and word :: "'person"
    and flesh soul :: "'part"
    and borneBy :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
    and assumed :: "'nature \<Rightarrow> bool"
    and includesPart :: "'part \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes uptake: "assumed human"
    and unity: "borneBy human word"
    and unique: "\<forall>p. borneBy human p \<longrightarrow> p = word"
    and parts: "includesPart flesh human \<and> includesPart soul human"
  shows "(\<exists>n. assumed n \<and> borneBy n word \<and> includesPart flesh n \<and> includesPart soul n) \<and> \<not> (assumed human \<and> includesPart flesh human \<and> \<not> includesPart soul human) \<and> \<not> (\<exists>p. p \<noteq> word \<and> borneBy human p)"
proof -
 note humanCase = concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person[where human=human and word=word and borneBy=borneBy and assumed=assumed, OF uptake unity unique]
 show ?thesis using humanCase uptake unity parts by blast
qed

lemma the_singular_of_the_psalm_allows_both_the_humanity_assumed_and_the_one_body_of_many_members_in_augustines_two_readings:
  fixes first second :: "'member"
    and body :: "'body"
    and belongsTo :: "'member \<Rightarrow> 'body \<Rightarrow> bool"
    and chosenBody :: "'body \<Rightarrow> bool"
  assumes members: "belongsTo first body \<and> belongsTo second body"
    and different: "first \<noteq> second"
    and elected: "chosenBody body"
    and oneBody: "\<forall>b. chosenBody b \<longrightarrow> b = body"
  shows "(\<exists>b. chosenBody b \<and> (\<forall>other. chosenBody other \<longrightarrow> other = b)) \<and> (\<exists>x y. belongsTo x body \<and> belongsTo y body \<and> x \<noteq> y) \<and> \<not> (\<forall>b x y. chosenBody b \<longrightarrow> belongsTo x b \<longrightarrow> belongsTo y b \<longrightarrow> x = y)"
  using assms by blast

lemma a_true_incarnation_and_a_possible_reading_as_conversion_give_distinct_verdicts_on_the_unattested_abstract_formula:
  fixes divine human :: "'nature"
    and word :: "'person"
    and unionSense conversionSense :: "'sense"
    and united :: "'person \<Rightarrow> 'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and available accurate :: "'sense \<Rightarrow> bool"
    and scripturallyAttested :: "bool"
  assumes union: "united word divine human"
    and distinct: "divine \<noteq> human"
    and intended: "available unionSense"
    and heard: "available conversionSense"
    and unionReading: "accurate unionSense \<longleftrightarrow> united word divine human"
    and conversionReading: "accurate conversionSense \<longrightarrow> divine = human"
    and silence: "\<not> scripturallyAttested"
  shows "(available unionSense \<and> accurate unionSense) \<and> (\<not> scripturallyAttested \<and> \<not> (\<forall>r. available r \<longrightarrow> accurate r)) \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)"
proof -
 note natural = union_of_natures_in_one_person_does_not_require_conversion_of_either_nature[where divine=divine and human=human and word=word and united=united, OF union distinct]
 show ?thesis using natural distinct intended heard unionReading conversionReading silence by blast
qed

lemma the_union_of_the_two_natures_does_not_give_the_divine_nature_the_personal_singularity_in_which_the_word_is_man:
  fixes son divinity :: "'subject"
    and unitedToHumanity receivedIntoOwnPerson calledMan :: "'subject \<Rightarrow> bool"
  assumes joined: "unitedToHumanity son \<and> unitedToHumanity divinity"
    and personal: "receivedIntoOwnPerson son"
    and nature: "\<not> receivedIntoOwnPerson divinity"
    and concrete: "\<forall>x. calledMan x \<longleftrightarrow> unitedToHumanity x \<and> receivedIntoOwnPerson x"
  shows "(calledMan son \<and> \<not> calledMan divinity) \<and> (unitedToHumanity divinity \<and> \<not> (\<forall>x. unitedToHumanity x \<longrightarrow> calledMan x))"
  using assms by blast

lemma the_union_forming_the_humanity_and_the_union_to_the_word_can_be_simultaneous_without_being_one_relation:
  fixes constituting personal :: "'union"
    and bodySoulTerm wordTerm :: "'term"
    and endPoint :: "'union \<Rightarrow> 'term"
    and instant :: "'union \<Rightarrow> 'time"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes humanBond: "endPoint constituting = bodySoulTerm"
    and personalBond: "endPoint personal = wordTerm"
    and different: "bodySoulTerm \<noteq> wordTerm"
    and together: "instant constituting = instant personal"
    and strict: "\<forall>t. \<not> earlier t t"
  shows "(constituting \<noteq> personal \<and> instant constituting = instant personal) \<and> \<not> earlier (instant constituting) (instant personal) \<and> \<not> (\<forall>u v. instant u = instant v \<longrightarrow> u = v)"
  using assms by metis

lemma the_prior_simultaneity_of_soul_and_flesh_leaves_no_intervening_animated_humanity_for_the_word_to_take_as_an_earlier_subject:
  fixes conception soulTaken fleshTaken :: "'time"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and flesh animated united :: "'time \<Rightarrow> bool"
  assumes soul: "soulTaken = conception"
    and body: "fleshTaken = conception"
    and strict: "\<forall>t. \<not> earlier t t"
    and existsAt: "flesh conception"
    and life: "\<forall>t. flesh t \<longrightarrow> animated t"
    and fromFirst: "\<forall>t. flesh t \<longrightarrow> united t"
  shows "(soulTaken = fleshTaken \<and> \<not> earlier soulTaken fleshTaken) \<and> (animated conception \<and> united conception) \<and> \<not> (\<exists>t. flesh t \<and> animated t \<and> \<not> united t)"
proof -
 note dates = mediation_by_the_soul_does_not_put_its_assumption_at_an_earlier_time[where conception=conception and soulUnion=soulTaken and fleshUnion=fleshTaken and earlier=earlier, OF soul body strict]
 note humanity = simultaneous_animation_and_assumption_exclude_an_intervening_unassumed_stage[where conception=conception and humanFlesh=flesh and animated=animated and assumed=united, OF existsAt life fromFirst]
 show ?thesis using dates humanity by blast
qed

lemma johns_two_wholes_place_every_human_constituent_in_the_words_union_while_the_father_has_the_whole_divine_nature:
  fixes father word :: "'person"
    and body soul :: "'part"
    and properShare assumesHumanity :: "'person \<Rightarrow> bool"
    and intrinsic :: "'perfection \<Rightarrow> bool"
    and possesses :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
    and humanPart :: "'part \<Rightarrow> bool"
    and unitedIn :: "'person \<Rightarrow> 'part \<Rightarrow> bool"
  assumes entire: "\<forall>p a. intrinsic a \<longrightarrow> possesses p a"
    and missing: "\<forall>p. properShare p \<longrightarrow> (\<exists>a. intrinsic a \<and> \<not> possesses p a)"
    and distinct: "father \<noteq> word"
    and incarnation: "assumesHumanity word"
    and proper: "\<forall>p. assumesHumanity p \<longrightarrow> p = word"
    and humanity: "humanPart body \<and> humanPart soul"
    and completeUnion: "\<forall>c. humanPart c \<longrightarrow> unitedIn word c"
  shows "(\<not> properShare father \<and> \<not> properShare word) \<and> (unitedIn word body \<and> unitedIn word soul) \<and> (assumesHumanity word \<and> \<not> assumesHumanity father)"
proof -
 note divine = particularity_of_the_hypostasis_can_coexist_with_the_whole_nature_and_an_act_proper_to_that_one_person[where father=father and word=word and properShare=properShare and assumesHumanity=assumesHumanity and intrinsic=intrinsic and possesses=possesses, OF entire missing distinct incarnation proper]
 show ?thesis using divine humanity completeUnion by blast
qed

lemma a_wider_rule_for_the_name_man_and_the_masters_personal_rule_agree_on_the_union_but_diverge_on_the_divine_nature:
  fixes son divinity :: "'subject"
    and united receivedIntoOwnPerson mastersMan broaderMan :: "'subject \<Rightarrow> bool"
  assumes joined: "united son \<and> united divinity"
    and personal: "receivedIntoOwnPerson son"
    and nature: "\<not> receivedIntoOwnPerson divinity"
    and masterRule: "\<forall>x. mastersMan x \<longleftrightarrow> united x \<and> receivedIntoOwnPerson x"
    and wider: "\<forall>x. united x \<longrightarrow> broaderMan x"
  shows "(mastersMan son \<and> broaderMan son) \<and> (united divinity \<and> broaderMan divinity \<and> \<not> mastersMan divinity) \<and> \<not> (\<forall>x. broaderMan x \<longleftrightarrow> mastersMan x)"
proof -
 note finding = the_union_of_the_two_natures_does_not_give_the_divine_nature_the_personal_singularity_in_which_the_word_is_man[where son=son and divinity=divinity and unitedToHumanity=united and receivedIntoOwnPerson=receivedIntoOwnPerson and calledMan=mastersMan, OF joined personal nature masterRule]
 show ?thesis using finding wider joined by blast
qed

lemma the_three_undisputed_formulations_of_assumption_leave_the_nature_to_nature_formula_open:
  fixes person nature :: "'expression"
  assumes terms: "person \<noteq> nature"
  shows "(\<exists>reading::'expression \<Rightarrow> 'expression \<Rightarrow> bool. reading person nature \<and> \<not> reading person person \<and> \<not> reading nature person \<and> reading nature nature) \<and> (\<exists>reading::'expression \<Rightarrow> 'expression \<Rightarrow> bool. reading person nature \<and> \<not> reading person person \<and> \<not> reading nature person \<and> \<not> reading nature nature)"
proof -
 have affirmative: "\<exists>r::'expression \<Rightarrow> 'expression \<Rightarrow> bool. r person nature \<and> \<not> r person person \<and> \<not> r nature person \<and> r nature nature"
  using terms by (intro exI[of _ "\<lambda>a b. b = nature"]) simp
 have negative: "\<exists>r::'expression \<Rightarrow> 'expression \<Rightarrow> bool. r person nature \<and> \<not> r person person \<and> \<not> r nature person \<and> \<not> r nature nature"
  using terms by (intro exI[of _ "\<lambda>a b. a = person \<and> b = nature"]) auto
 show ?thesis using affirmative negative by blast
qed

lemma the_rival_readings_of_the_nature_assuming_agree_that_the_son_is_incarnate_but_differ_over_distribution_to_each_person:
  fixes father son :: "'person"
    and deity :: "'nature"
    and hasNature unitedHere :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and inOne inAll :: "bool"
  assumes shared: "\<forall>p. hasNature p deity"
    and incarnate: "unitedHere son deity"
    and onlySon: "\<forall>p. unitedHere p deity \<longrightarrow> p = son"
    and distinct: "father \<noteq> son"
    and oneReading: "inOne \<longleftrightarrow> (\<exists>p. hasNature p deity \<and> unitedHere p deity)"
    and allReading: "inAll \<longleftrightarrow> (\<forall>p. hasNature p deity \<longrightarrow> unitedHere p deity)"
  shows "(inOne \<and> \<not> inAll) \<and> (hasNature father deity \<and> \<not> unitedHere father deity \<and> hasNature son deity \<and> unitedHere son deity) \<and> \<not> (inOne \<longleftrightarrow> inAll)"
proof -
  note scopes = the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis[where father=father and son=son and deity=deity and hasNature=hasNature and unitedHere=unitedHere, OF shared incarnate onlySon distinct]
  have one: "inOne" using scopes oneReading by blast
  have notAll: "\<not> inAll" using scopes allReading by blast
  have father: "\<not> unitedHere father deity" using onlySon distinct by blast
  show ?thesis using one notAll shared father incarnate by blast
qed

lemma the_damascenes_whole_to_whole_union_neither_unites_every_divine_person_to_the_incarnation_nor_assumes_each_human_individual:
  fixes father son :: "'divine"
    and christsHumanity otherHumanity :: "'humaninstance"
    and united :: "'divine \<Rightarrow> 'humaninstance \<Rightarrow> bool"
    and complete :: "'humaninstance \<Rightarrow> bool"
  assumes carried: "united son christsHumanity"
    and integrity: "complete christsHumanity"
    and otherComplete: "complete otherHumanity"
    and personal: "\<forall>d h. united d h \<longrightarrow> d = son"
    and particular: "\<forall>d h. united d h \<longrightarrow> h = christsHumanity"
    and distinct: "father \<noteq> son"
    and other: "otherHumanity \<noteq> christsHumanity"
  shows "(complete christsHumanity \<and> united son christsHumanity) \<and> (\<not> united father christsHumanity \<and> \<not> united son otherHumanity) \<and> (\<not> (\<forall>d. united d christsHumanity) \<and> \<not> (\<forall>h. complete h \<longrightarrow> united son h))"
  using assms by metis

end
