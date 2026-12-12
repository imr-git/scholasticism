theory Lombard_Adoration_And_Natural_Sonship_Arguments
  imports Lombard_Predication_And_Two_Nativities_Arguments
begin

lemma the_creature_only_objection_depends_on_the_recipient_being_the_created_nature_alone:
  fixes word :: "'person"
    and adoration :: "'act"
    and target :: "'act \<Rightarrow> 'person"
    and creator merelyCreated :: "'person \<Rightarrow> bool"
    and idolatrousOnTheseGrounds :: "'act \<Rightarrow> bool"
  assumes directed: "target adoration = word"
    and deity: "creator word"
    and division: "\<forall>p. creator p \<longrightarrow> \<not> merelyCreated p"
    and objection: "\<forall>x. idolatrousOnTheseGrounds x \<longrightarrow> merelyCreated (target x)"
  shows "creator (target adoration) \<and> \<not> idolatrousOnTheseGrounds adoration"
proof -
  have recipient: "creator (target adoration) \<and> \<not> merelyCreated (target adoration)"
    by (rule worship_of_the_incarnate_word_has_a_divine_recipient[where word=word and worship=adoration and recipient=target and creator=creator and solelyCreated=merelyCreated, OF directed deity division])
  show ?thesis using recipient objection by blast
qed

lemma the_royal_garment_can_accompany_honor_without_being_its_recipient:
  fixes king robe :: "'object"
    and homage :: "'act"
    and present :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
    and recipient :: "'act \<Rightarrow> 'object"
  assumes wearing: "present homage robe"
    and royal: "recipient homage = king"
    and distinction: "king \<noteq> robe"
  shows "present homage robe \<and> \<not> (\<forall>a x. present a x \<longrightarrow> recipient a = x)"
  using assms by metis

lemma a_rational_constituent_in_union_is_a_counterexample_to_the_unqualified_person_rule:
  fixes soul :: "'being"
    and rational independent person :: "'being \<Rightarrow> bool"
  assumes reason: "rational soul"
    and united: "\<not> independent soul"
    and requirement: "\<forall>b. person b \<longrightarrow> independent b"
  shows "\<not> person soul \<and> \<not> (\<forall>b. rational b \<longrightarrow> person b)"
  using assms by metis

lemma perpetual_sonship_excludes_adoption_without_excluding_the_grace_of_union:
  fixes son :: "'time \<Rightarrow> bool"
    and adopted graced :: "bool"
  assumes always: "\<forall>t. son t"
    and adoption: "adopted \<longrightarrow> (\<exists>t. \<not> son t)"
    and gift: "graced"
  shows "graced \<and> \<not> adopted \<and> \<not> (graced \<longrightarrow> adopted)"
  using assms by metis

lemma the_received_divine_worship_excludes_classing_the_son_as_a_mere_creature:
  fixes son :: "'being"
    and merelyCreated isOwedDivineWorship :: "'being \<Rightarrow> bool"
  assumes confession: "isOwedDivineWorship son"
    and restriction: "\<forall>b. merelyCreated b \<longrightarrow> \<not> isOwedDivineWorship b"
  shows "\<not> merelyCreated son"
  using assms by metis

lemma predicating_sonship_of_the_man_does_not_make_humanity_its_formal_ground:
  fixes incarnate :: "'person"
    and human eternalBirth :: "'respect"
    and sonOfGod isHuman :: "'person \<Rightarrow> bool"
    and ground :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes humanity: "isHuman incarnate"
    and sonship: "sonOfGod incarnate"
    and origin: "ground incarnate eternalBirth"
    and unique: "\<forall>r. ground incarnate r \<longrightarrow> r = eternalBirth"
    and different: "human \<noteq> eternalBirth"
  shows "(\<exists>p. isHuman p \<and> sonOfGod p) \<and> ground incarnate eternalBirth \<and> \<not> ground incarnate human"
  using assms by metis

lemma honoring_the_humanity_in_the_hypostasis_of_the_word_introduces_no_fourth_person:
  fixes father word spirit recipient :: "'person"
    and amongThree :: "'person \<Rightarrow> bool"
  assumes reference: "recipient = word"
    and trinity: "\<forall>p. amongThree p \<longleftrightarrow> p = father \<or> p = word \<or> p = spirit"
  shows "amongThree recipient \<and> \<not> (recipient \<noteq> father \<and> recipient \<noteq> word \<and> recipient \<noteq> spirit)"
  using assms by metis

lemma the_first_school_can_reserve_a_special_reverence_for_christs_humanity_without_assigning_it_the_cult_of_divinity:
  fixes humanity creature :: "'recipient"
    and ordinary special divineCult :: "'recipient \<Rightarrow> bool"
  assumes ordinaryUse: "ordinary creature"
    and privilege: "special humanity"
    and exclusive: "\<forall>r. special r \<longrightarrow> r = humanity"
    and other: "creature \<noteq> humanity"
    and reserved: "\<not> divineCult humanity"
  shows "(ordinary creature \<and> \<not> special creature) \<and> (special humanity \<and> \<not> divineCult humanity) \<and> \<not> (\<forall>r. special r \<longrightarrow> divineCult r)"
  using assms by metis

lemma the_first_objectors_inference_from_something_to_person_requires_its_rule_for_rational_substance:
  fixes somethingAsMan personalAsMan substantialAsMan otherAsMan rationalAsMan irrationalAsMan :: "bool"
  assumes division: "somethingAsMan \<longrightarrow> personalAsMan \<or> substantialAsMan \<or> otherAsMan"
    and noOther: "\<not> otherAsMan"
    and substances: "substantialAsMan \<longrightarrow> rationalAsMan \<or> irrationalAsMan"
    and noIrrational: "\<not> irrationalAsMan"
  shows "(somethingAsMan \<longrightarrow> personalAsMan \<or> rationalAsMan) \<and> ((rationalAsMan \<longrightarrow> personalAsMan) \<longrightarrow> somethingAsMan \<longrightarrow> personalAsMan)"
  using assms by blast

lemma the_counting_objection_reaches_deity_only_if_personal_membership_is_taken_in_the_same_respect:
  fixes personalAsMan amongThreeAsMan additionalPerson divineAsMan :: "bool"
  assumes count: "personalAsMan \<longrightarrow> amongThreeAsMan \<or> additionalPerson"
    and noFourth: "\<not> additionalPerson"
    and triune: "amongThreeAsMan \<longrightarrow> divineAsMan"
  shows "(personalAsMan \<longrightarrow> amongThreeAsMan \<and> divineAsMan) \<and> (\<not> divineAsMan \<longrightarrow> \<not> personalAsMan)"
  using assms by blast

lemma using_both_objectors_bridges_would_make_deity_follow_from_being_something_according_to_humanity:
  fixes somethingAsMan personalAsMan substantialAsMan otherAsMan rationalAsMan irrationalAsMan :: "bool"
    and amongThreeAsMan additionalPerson divineAsMan :: "bool"
  assumes division: "somethingAsMan \<longrightarrow> personalAsMan \<or> substantialAsMan \<or> otherAsMan"
    and noOther: "\<not> otherAsMan"
    and substances: "substantialAsMan \<longrightarrow> rationalAsMan \<or> irrationalAsMan"
    and noIrrational: "\<not> irrationalAsMan"
    and bridge: "rationalAsMan \<longrightarrow> personalAsMan"
    and count: "personalAsMan \<longrightarrow> amongThreeAsMan \<or> additionalPerson"
    and noFourth: "\<not> additionalPerson"
    and triune: "amongThreeAsMan \<longrightarrow> divineAsMan"
  shows "(somethingAsMan \<longrightarrow> personalAsMan \<and> divineAsMan) \<and> (\<not> divineAsMan \<longrightarrow> \<not> somethingAsMan)"
proof -
 note first = the_first_objectors_inference_from_something_to_person_requires_its_rule_for_rational_substance[OF division noOther substances noIrrational]
 note second = the_counting_objection_reaches_deity_only_if_personal_membership_is_taken_in_the_same_respect[OF count noFourth triune]
 show ?thesis using first second bridge by blast
qed

lemma the_four_uses_of_according_to_preserve_personal_sonship_while_distinguishing_its_ground_from_the_assumed_condition:
  fixes divine human eternalBirth :: "'respect"
    and son father :: "'person"
    and equalAs lessAs :: "'person \<Rightarrow> 'person \<Rightarrow> 'respect \<Rightarrow> bool"
    and assumed :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
    and sonOfGod isHuman :: "'person \<Rightarrow> bool"
    and ground :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes equality: "equalAs son father divine"
    and servant: "assumed son human"
    and lowRule: "\<forall>p. assumed p human \<longrightarrow> lessAs p father human"
    and strict: "\<forall>n. lessAs son father n \<longrightarrow> \<not> equalAs son father n"
    and humanity: "isHuman son"
    and sonship: "sonOfGod son"
    and origin: "ground son eternalBirth"
    and unique: "\<forall>r. ground son r \<longrightarrow> r = eternalBirth"
    and different: "human \<noteq> eternalBirth"
  shows "(divine \<noteq> human \<and> (\<exists>p. equalAs p father divine \<and> lessAs p father human)) \<and> (\<exists>p. isHuman p \<and> sonOfGod p) \<and> ground son eternalBirth \<and> \<not> ground son human"
proof -
 note natural = inequality_through_the_assumed_condition_and_equality_by_nature_do_not_divide_the_person[where divine=divine and human=human and son=son and father=father and equalAs=equalAs and lessAs=lessAs and assumed=assumed, OF equality servant lowRule strict]
 note personal = predicating_sonship_of_the_man_does_not_make_humanity_its_formal_ground[where incarnate=son and human=human and eternalBirth=eternalBirth and sonOfGod=sonOfGod and isHuman=isHuman and ground=ground, OF humanity sonship origin unique different]
 show ?thesis using natural personal by blast
qed

lemma the_rational_soul_and_human_flesh_ground_a_true_human_confession_without_making_the_soul_a_second_person:
  fixes christ soul flesh :: "'being"
    and constitutedFrom :: "'being \<Rightarrow> 'being \<Rightarrow> 'being \<Rightarrow> bool"
    and humanFlesh rational independent person trulyHuman :: "'being \<Rightarrow> bool"
  assumes constitution: "constitutedFrom christ soul flesh"
    and reason: "rational soul"
    and body: "humanFlesh flesh"
    and realHumanity: "\<forall>p s f. constitutedFrom p s f \<longrightarrow> rational s \<longrightarrow> humanFlesh f \<longrightarrow> trulyHuman p"
    and union: "\<not> independent soul"
    and subsistence: "\<forall>b. person b \<longrightarrow> independent b"
  shows "(trulyHuman christ \<and> (\<exists>s f. constitutedFrom christ s f \<and> rational s \<and> humanFlesh f)) \<and> \<not> person soul \<and> \<not> (\<forall>b. rational b \<longrightarrow> person b)"
proof -
 note limit = a_rational_constituent_in_union_is_a_counterexample_to_the_unqualified_person_rule[where soul=soul and rational=rational and independent=independent and person=person, OF reason union subsistence]
 show ?thesis using realHumanity constitution reason body limit by blast
qed

lemma the_two_natural_births_of_one_son_distinguish_his_parents_and_the_respects_of_his_birth:
  fixes son father mary :: "'person"
    and eternal temporal :: "'birth"
    and subject parent :: "'birth \<Rightarrow> 'person"
    and inTime :: "'birth \<Rightarrow> bool"
  assumes first: "subject eternal = son \<and> parent eternal = father"
    and second: "subject temporal = son \<and> parent temporal = mary"
    and parents: "father \<noteq> mary"
    and chronology: "\<not> inTime eternal \<and> inTime temporal"
  shows "(subject eternal = subject temporal \<and> parent eternal \<noteq> parent temporal) \<and> (eternal \<noteq> temporal \<and> \<not> (\<forall>x y. subject x = subject y \<longrightarrow> inTime x = inTime y))"
  using assms by metis

lemma hilarys_contrast_between_your_son_and_the_many_called_children_requires_a_proper_ground_beyond_the_shared_title:
  fixes christ believer :: "'person"
    and naturalBirth adoption :: "'origin"
    and calledSon :: "'person \<Rightarrow> bool"
    and basis :: "'person \<Rightarrow> 'origin"
  assumes prayer: "calledSon christ"
    and others: "calledSon believer"
    and proper: "basis christ = naturalBirth"
    and received: "basis believer = adoption"
    and distinct: "naturalBirth \<noteq> adoption"
  shows "(calledSon christ \<and> calledSon believer \<and> basis christ \<noteq> basis believer) \<and> \<not> (\<forall>p q. calledSon p \<longrightarrow> calledSon q \<longrightarrow> basis p = basis q)"
  using assms by metis

lemma augustines_question_on_the_fathers_love_refers_to_grace_in_the_mediator_without_making_the_son_adopted:
  fixes sonAt :: "'time \<Rightarrow> bool"
    and isAdopted receivedUnion mediatesAsHuman isLovedAsMediator :: "bool"
  assumes abiding: "\<forall>t. sonAt t"
    and priorNonson: "isAdopted \<longrightarrow> (\<exists>t. \<not> sonAt t)"
    and assumption: "receivedUnion"
    and office: "receivedUnion \<longrightarrow> mediatesAsHuman"
    and love: "mediatesAsHuman \<longrightarrow> isLovedAsMediator"
  shows "(mediatesAsHuman \<and> isLovedAsMediator) \<and> (receivedUnion \<and> \<not> isAdopted) \<and> \<not> (isLovedAsMediator \<longrightarrow> isAdopted)"
proof -
 note earlier = perpetual_sonship_excludes_adoption_without_excluding_the_grace_of_union[where son=sonAt and adopted=isAdopted and graced=receivedUnion, OF abiding priorNonson assumption]
 show ?thesis using earlier office love by blast
qed

lemma ambroses_argument_against_origin_from_nothing_distinguishes_the_maker_of_all_created_things_from_an_adopted_child:
  fixes son believer :: "'person"
    and fromNothing adopted naturalSon :: "'person \<Rightarrow> bool"
    and made :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes creator: "\<forall>p. fromNothing p \<longrightarrow> made son p"
    and noSelfMaking: "\<forall>p. \<not> made p p"
    and natural: "naturalSon son"
    and adoptive: "adopted believer"
    and different: "\<forall>p. naturalSon p \<longrightarrow> \<not> adopted p"
  shows "(naturalSon son \<and> \<not> adopted son \<and> \<not> fromNothing son) \<and> (adopted believer \<and> believer \<noteq> son)"
  using assms by metis

lemma the_predestined_grace_of_the_union_precedes_the_mediators_merits_in_augustines_exposition_of_john:
  fixes union :: "'moment"
    and humanMerit :: "'moment \<Rightarrow> bool"
    and prior :: "'moment \<Rightarrow> 'moment \<Rightarrow> bool"
  assumes beginning: "\<forall>m. humanMerit m \<longrightarrow> (m = union \<or> prior union m)"
    and irreflexive: "\<forall>t. \<not> prior t t"
    and asymmetric: "\<forall>t u. prior t u \<longrightarrow> \<not> prior u t"
  shows "\<not> (\<exists>m. humanMerit m \<and> prior m union)"
  using assms by metis

end
