theory Lombard_Predication_Arguments
  imports Lombard_Equality_And_Exclusion_Arguments
begin

lemma incarnation_is_a_temporal_predicate_not_distributed_to_every_divine_person:
  fixes father son :: "'person"
    and divine incarnate :: "'person \<Rightarrow> bool"
  assumes fatherData: "divine father \<and> \<not> incarnate father"
    and sonData: "divine son \<and> incarnate son"
  shows "(\<exists>p. divine p \<and> incarnate p) \<and> \<not> (\<forall>p. divine p \<longrightarrow> incarnate p)"
  using assms by metis

lemma the_three_what_question_cannot_be_answered_by_counting_divine_natures:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes distinct: "father \<noteq> son"
    and unity: "nature father = nature son"
  shows "\<not> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
  using assms by metis

lemma one_father_excludes_an_additional_bearer_of_paternity:
  fixes father :: "'person"
    and paternity :: "'person \<Rightarrow> bool"
  assumes property: "paternity father"
    and unique: "\<forall>p. paternity p \<longrightarrow> p = father"
  shows "paternity father \<and> \<not> (\<exists>p. paternity p \<and> p \<noteq> father)"
  using assms by metis

lemma different_personal_properties_require_distinct_bearers:
  fixes father son :: "'person"
    and characteristic :: "'person \<Rightarrow> 'property"
  assumes origins: "characteristic father \<noteq> characteristic son"
  shows "father \<noteq> son"
  using assms by metis

lemma jeromes_profession_excludes_a_blanket_rejection_of_hypostasis:
  fixes profession :: "'use"
    and affirmsHypostasis permissible :: "'use \<Rightarrow> bool"
  assumes confesses: "affirmsHypostasis profession"
    and endorsed: "permissible profession"
  shows "\<not> (\<forall>u. affirmsHypostasis u \<longrightarrow> \<not> permissible u)"
  using assms by metis

lemma everlasting_paternity_excludes_a_loss_of_the_personal_property:
  fixes paternal :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. paternal t"
  shows "\<not> (\<exists>a b. paternal a \<and> \<not> paternal b)"
  using assms by metis

lemma supreme_divine_greatness_excludes_participation_in_a_greater_external_measure:
  fixes god :: "'being"
    and derivesMeasureFrom greater :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes participation: "\<forall>m. derivesMeasureFrom god m \<longrightarrow> greater m god"
    and supremacy: "\<forall>m. \<not> greater m god"
  shows "\<not> (\<exists>m. derivesMeasureFrom god m)"
  using assms by metis

lemma scriptural_silence_does_not_by_itself_explain_the_different_verdicts_on_two_plural_formulas:
  fixes persons gods :: "'formula"
    and explicit contradicts :: "'formula \<Rightarrow> bool"
  assumes silencePersons: "\<not> explicit persons"
    and silenceGods: "\<not> explicit gods"
    and compatible: "\<not> contradicts persons"
    and excluded: "contradicts gods"
  shows "(\<exists>f. \<not> explicit f \<and> \<not> contradicts f) \<and> (\<exists>f. \<not> explicit f \<and> contradicts f)"
  using assms by metis

lemma the_one_supreme_object_of_enjoyment_can_be_named_through_distinct_personal_referents:
  fixes father son :: "'person"
    and supreme :: "'good"
    and goodNamed :: "'person \<Rightarrow> 'good"
  assumes other: "father \<noteq> son"
    and first: "goodNamed father = supreme"
    and second: "goodNamed son = supreme"
  shows "\<not> (\<forall>p q. goodNamed p = goodNamed q \<longrightarrow> p = q)"
  using assms by metis

lemma the_eternal_paternal_relation_refutes_the_claim_that_every_relation_is_an_accident:
  fixes paternity :: "'property"
    and relative accidental :: "'property \<Rightarrow> bool"
    and present :: "'property \<Rightarrow> 'time \<Rightarrow> bool"
  assumes relation: "relative paternity"
    and eternal: "\<forall>t. present paternity t"
    and canBeAbsent: "\<forall>p. accidental p \<longrightarrow> (\<exists>t. \<not> present p t)"
  shows "\<exists>p. relative p \<and> \<not> accidental p"
  using assms by metis

lemma singular_predication_of_deity_excludes_another_god_without_a_measure_of_size:
  fixes god :: "'being"
    and divine quantitative :: "'being \<Rightarrow> bool"
  assumes existsGod: "divine god"
    and singular: "\<forall>x. divine x \<longrightarrow> x = god"
    and simple: "\<not> quantitative god"
  shows "\<not> (\<exists>x y. divine x \<and> divine y \<and> x \<noteq> y) \<and> (\<exists>x. divine x \<and> \<not> quantitative x)"
  using assms by metis

lemma translating_the_plural_hypostases_preserves_the_distinction_from_ousia:
  fixes latinPersons greekHypostases latinSubstance :: "'expression"
    and subsistent nature :: "'sense"
    and sense :: "'expression \<Rightarrow> 'sense"
  assumes greek: "sense greekHypostases = subsistent"
    and translation: "sense latinPersons = sense greekHypostases"
    and latin: "sense latinSubstance = nature"
    and different: "subsistent \<noteq> nature"
  shows "sense latinPersons = subsistent \<and> sense latinPersons \<noteq> sense latinSubstance"
  using assms by metis

lemma essential_predication_reaches_each_person_through_one_and_the_same_nature:
  fixes deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and attributed :: "'nature \<Rightarrow> bool"
  assumes one: "\<forall>p. nature p = deity"
    and essential: "attributed deity"
  shows "(\<forall>p. attributed (nature p)) \<and> \<not> (\<exists>p q. nature p \<noteq> nature q)"
  using assms by metis

lemma the_essential_reading_of_person_does_not_distinguish_the_father_from_the_son:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and personal :: "'nature \<Rightarrow> bool"
    and paternal :: "'person \<Rightarrow> bool"
  assumes same: "nature father = nature son"
    and fatherPerson: "personal (nature father)"
    and fatherhood: "paternal father"
    and distinction: "\<not> paternal son"
  shows "personal (nature son) \<and> father \<noteq> son \<and> \<not> (\<forall>p. personal (nature p) \<longrightarrow> paternal p)"
  using assms by metis

lemma two_singular_predicates_can_designate_one_essence_in_each_person:
  fixes godTerm personTerm nature :: "'person \<Rightarrow> 'nature"
    and deity :: "'nature"
  assumes asGod: "\<forall>p. godTerm p = nature p"
    and asPerson: "\<forall>p. personTerm p = nature p"
    and common: "\<forall>p. nature p = deity"
  shows "(\<forall>p. godTerm p = personTerm p) \<and> (\<forall>p q. personTerm p = personTerm q)"
  using assms by metis

lemma latin_person_and_greek_hypostasis_can_name_the_same_three_referents_under_one_essence:
  fixes father son spirit :: "'person"
    and latin greek :: "'person \<Rightarrow> 'name"
    and refers :: "'name \<Rightarrow> 'person"
    and nature :: "'person \<Rightarrow> 'essence"
  assumes latinUsage: "\<forall>p. refers (latin p) = p"
    and greekUsage: "\<forall>p. refers (greek p) = p"
    and distinct: "father \<noteq> son"
    and one: "nature father = nature son"
    and third: "nature spirit = nature son"
  shows "(refers (latin father) = refers (greek father) \<and> refers (latin son) = refers (greek son) \<and> refers (latin spirit) = refers (greek spirit)) \<and> (nature father = nature spirit \<and> \<not> (\<forall>a b. nature a = nature b \<longrightarrow> a = b))"
proof -
  have count: "\<not> (\<forall>x y. nature x = nature y \<longrightarrow> x = y)"
    by (rule distinct_hypostases_do_not_count_distinct_essences[where father=father and son=son and essence=nature, OF distinct one])
  show ?thesis using count latinUsage greekUsage one third by auto
qed

lemma a_personal_name_proper_to_one_cannot_answer_what_all_three_are_but_the_common_name_can:
  fixes father son spirit :: "'divineperson"
    and calledPerson :: "'divineperson \<Rightarrow> bool"
  assumes distinct: "father \<noteq> son"
    and distinctSpirit: "father \<noteq> spirit"
    and common: "calledPerson father \<and> calledPerson son \<and> calledPerson spirit"
  shows "(calledPerson father \<and> calledPerson son \<and> calledPerson spirit) \<and> \<not> (\<forall>p. p = father) \<and> \<not> (\<forall>p. p = son) \<and> \<not> (\<forall>p. p = spirit)"
  using assms by metis

lemma a_converse_relation_can_exist_without_a_conventional_converse_name_for_it:
  fixes spirit father :: "'person"
    and ofSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and conventional :: "'relationname \<Rightarrow> bool"
    and expressesConverse :: "'relationname \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "ofSource spirit father"
    and usage: "\<not> (\<exists>n. conventional n \<and> expressesConverse n father spirit)"
  shows "(\<exists>x. ofSource x father) \<and> \<not> (\<forall>x y. ofSource x y \<longrightarrow> (\<exists>n. conventional n \<and> expressesConverse n y x))"
  using assms by metis

lemma a_reported_essential_reading_of_the_plural_can_distinguish_the_bearers_while_giving_every_bearer_one_nature:
  fixes father son :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and calledPerson :: "'nature \<Rightarrow> bool"
  assumes two: "father \<noteq> son"
    and commonNature: "\<forall>p. nature p = deity"
    and designation: "calledPerson deity"
  shows "father \<noteq> son \<and> (calledPerson (nature father) \<and> calledPerson (nature son)) \<and> nature father = nature son"
proof -
 have attr: "(\<forall>p. calledPerson (nature p)) \<and> \<not> (\<exists>p q. nature p \<noteq> nature q)"
  by (rule essential_predication_reaches_each_person_through_one_and_the_same_nature[where deity=deity and nature=nature and attributed=calledPerson, OF commonNature designation])
 show ?thesis using attr commonNature two by metis
qed

lemma the_shared_essential_predicates_holy_and_spirit_do_not_distribute_the_proper_personal_designation:
  fixes father spirit :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and holy spiritual :: "'nature \<Rightarrow> bool"
    and properTitle :: "'person \<Rightarrow> bool"
  assumes one: "\<forall>p. nature p = deity"
    and sanctity: "holy deity"
    and incorporeal: "spiritual deity"
    and personal: "\<forall>p. properTitle p \<longrightarrow> p = spirit"
    and distinct: "father \<noteq> spirit"
  shows "(\<forall>p. holy (nature p) \<and> spiritual (nature p)) \<and> \<not> properTitle father"
proof -
 have conjunction: "holy deity \<and> spiritual deity" using sanctity incorporeal by blast
 have qualities: "(\<forall>p. (\<lambda>n. holy n \<and> spiritual n) (nature p)) \<and> \<not> (\<exists>p q. nature p \<noteq> nature q)"
  by (rule essential_predication_reaches_each_person_through_one_and_the_same_nature[where deity=deity and nature=nature and attributed="\<lambda>n. holy n \<and> spiritual n", OF one conjunction])
 show ?thesis using qualities distinct personal by auto
qed

lemma one_undivided_divine_substance_admits_distinct_personal_subjects_without_separation:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and separated :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes subjects: "father \<noteq> son"
    and unity: "nature father = nature son"
    and division: "\<forall>p q. separated p q \<longrightarrow> nature p \<noteq> nature q"
  shows "(\<exists>p q. p \<noteq> q \<and> \<not> separated p q) \<and> \<not> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
proof -
 have no_transfer: "\<not> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
   by (rule the_three_what_question_cannot_be_answered_by_counting_divine_natures[OF subjects unity])
 show ?thesis using no_transfer subjects unity division by blast
qed

lemma isidores_numerable_trinity_and_singular_unity_admit_one_essence_and_three_named_persons:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes named: "\<forall>p. p = father \<or> p = son \<or> p = spirit"
    and persons: "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
    and unity: "nature father = nature son \<and> nature son = nature spirit"
  shows "(\<exists>e. \<forall>p. nature p = e) \<and> ((\<not> (\<exists>p. p = father \<and> p = son) \<and> \<not> (\<exists>p. p \<noteq> father \<and> p \<noteq> son \<and> p \<noteq> spirit)) \<and> son \<noteq> spirit \<and> father \<noteq> spirit)"
proof -
 have exclusion: "(\<not> (\<exists>p. p = father \<and> p = son)) \<and> \<not> (\<exists>p. p \<noteq> father \<and> p \<noteq> son \<and> p \<noteq> spirit)"
    by (rule three_names_exclude_solitude_and_a_fourth[OF named conjunct1[OF persons]])
 have common: "\<forall>p. nature p = nature father" using named unity by metis
 show ?thesis using common exclusion persons by blast
qed

lemma a_collective_designation_with_two_distinct_members_cannot_be_the_designation_of_one_member_alone:
  fixes father son :: "'person"
    and within :: "'person \<Rightarrow> bool"
  assumes first: "within father"
    and second: "within son"
    and distinct: "father \<noteq> son"
  shows "\<forall>p. \<not> (\<forall>q. within q \<longleftrightarrow> q = p)"
  using assms by metis

lemma no_single_person_has_the_extension_of_the_name_trinity:
  fixes father son spirit :: "'person"
    and inTrinity :: "'person \<Rightarrow> bool"
  assumes first: "inTrinity father"
    and second: "inTrinity son"
    and third: "inTrinity spirit"
    and distinct: "father \<noteq> son"
  shows "(\<forall>p. \<not> (\<forall>q. inTrinity q \<longleftrightarrow> q = p)) \<and> inTrinity spirit"
proof -
  have collective: "\<forall>p. \<not> (\<forall>q. inTrinity q \<longleftrightarrow> q = p)"
    by (rule a_collective_designation_with_two_distinct_members_cannot_be_the_designation_of_one_member_alone[where father=father and son=son and within=inTrinity, OF first second distinct])
  show ?thesis using collective third by blast
qed

lemma the_two_uses_of_person_cannot_be_interpreted_by_the_word_alone:
  fixes singular plural :: "'context"
    and persona :: "'word"
    and essence hypostasis :: "'sense"
    and senseIn :: "'context \<Rightarrow> 'word \<Rightarrow> 'sense"
  assumes singularUse: "senseIn singular persona = essence"
    and pluralUse: "senseIn plural persona = hypostasis"
    and different: "essence \<noteq> hypostasis"
  shows "singular \<noteq> plural \<and> \<not> (\<exists>lexicon::'word \<Rightarrow> 'sense. lexicon persona = senseIn singular persona \<and> lexicon persona = senseIn plural persona)"
  using assms by metis

lemma hilarys_reading_of_seeing_the_father_in_the_son_requires_revelation_of_one_nature_by_distinct_persons:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and bornOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and seeing :: "'witness \<Rightarrow> 'person \<Rightarrow> bool"
    and discloses :: "'witness \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes birth: "bornOf son father"
    and noSelfBirth: "\<forall>x. \<not> bornOf x x"
    and one: "nature son = nature father"
    and manifestation: "\<forall>w. seeing w son \<longrightarrow> discloses w (nature son)"
  shows "son \<noteq> father \<and> (\<forall>w. seeing w son \<longrightarrow> discloses w (nature father)) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> p = q)"
  using assms by metis

lemma the_later_manifestation_of_the_son_does_not_add_a_divine_person_who_previously_did_not_exist:
  fixes before later :: "'stage"
    and father son :: "'person"
    and coexists :: "'stage \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and manifested :: "'stage \<Rightarrow> 'person \<Rightarrow> bool"
  assumes eternal: "\<forall>t. coexists t son father"
    and concealed: "\<not> manifested before son"
    and revealed: "manifested later son"
    and persons: "son \<noteq> father"
  shows "(coexists before son father \<and> \<not> manifested before son) \<and> (coexists later son father \<and> manifested later son) \<and> before \<noteq> later \<and> \<not> (\<forall>t. coexists t son father \<longrightarrow> manifested t son) \<and> son \<noteq> father"
  using assms by metis

lemma ambroses_distinction_of_generation_excludes_confusion_while_shared_divinity_excludes_multiplication_of_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and generates separated :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "generates father son"
    and irreflexive: "\<forall>p. \<not> generates p p"
    and common: "nature father = nature son"
    and division: "\<forall>p q. separated p q \<longrightarrow> nature p \<noteq> nature q"
  shows "(father \<noteq> son \<and> \<not> separated father son) \<and> \<not> (\<forall>p q. generates p q \<longrightarrow> nature p \<noteq> nature q) \<and> (\<exists>p q. p \<noteq> q \<and> \<not> separated p q)"
proof -
 have subjects: "father \<noteq> son" using origin irreflexive by metis
 have indivisible: "(\<exists>p q. p \<noteq> q \<and> \<not> separated p q) \<and> \<not> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
 by (rule one_undivided_divine_substance_admits_distinct_personal_subjects_without_separation[where father=father and son=son and nature=nature and separated=separated, OF subjects common division])
 show ?thesis using subjects indivisible origin common division by metis
qed

lemma the_unity_excluding_another_god_does_not_specify_an_intrinsic_measure_of_the_one_divinity:
  fixes deity :: "'nature"
    and divine :: "'nature \<Rightarrow> bool"
  assumes existsOne: "divine deity"
    and noOther: "\<forall>n. divine n \<longrightarrow> n = deity"
  shows "(\<forall>n. divine n \<longleftrightarrow> n = deity) \<and> ((\<exists>measured::'nature \<Rightarrow> bool. measured deity) \<and> (\<exists>measured::'nature \<Rightarrow> bool. \<not> measured deity))"
proof -
 have un: "\<forall>n. divine n \<longleftrightarrow> n = deity" using existsOne noOther by blast
 have withMeasure: "\<exists>measured::'nature \<Rightarrow> bool. measured deity" by (rule exI[of _ "\<lambda>_. True"]; simp)
 have withoutMeasure: "\<exists>measured::'nature \<Rightarrow> bool. \<not> measured deity" by (rule exI[of _ "\<lambda>_. False"]; simp)
 show ?thesis using un withMeasure withoutMeasure by blast
qed

lemma the_schools_argument_from_what_the_three_are_requires_its_semantic_premise_about_an_adequate_answer:
  fixes whatThree :: "'question"
    and persons :: "'word"
    and essence :: "'subjectmatter"
    and asks :: "'question \<Rightarrow> 'subjectmatter"
    and adequate :: "'word \<Rightarrow> 'question \<Rightarrow> bool"
    and signifies :: "'word \<Rightarrow> 'subjectmatter \<Rightarrow> bool"
  assumes scope: "asks whatThree = essence"
    and answer: "adequate persons whatThree"
    and semanticRule: "\<forall>w q. adequate w q \<longrightarrow> signifies w (asks q)"
  shows "signifies persons essence \<and> (\<forall>w. \<not> signifies w essence \<longrightarrow> \<not> adequate w whatThree)"
  using assms by metis

lemma distinction_by_generation_permits_other_personal_designations_without_either_separation_or_another_divinity:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and generates separated :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and namedOther :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "generates father son"
    and irreflexive: "\<forall>p. \<not> generates p p"
    and common: "nature father = nature son"
    and division: "\<forall>p q. separated p q \<longrightarrow> nature p \<noteq> nature q"
    and designation: "\<forall>p q. p \<noteq> q \<longrightarrow> namedOther p q"
  shows "(namedOther father son \<and> \<not> separated father son) \<and> \<not> (\<forall>p q. namedOther p q \<longrightarrow> nature p \<noteq> nature q)"
proof -
 have relation: "(father \<noteq> son \<and> \<not> separated father son) \<and> \<not> (\<forall>p q. generates p q \<longrightarrow> nature p \<noteq> nature q) \<and> (\<exists>p q. p \<noteq> q \<and> \<not> separated p q)"
 by (rule ambroses_distinction_of_generation_excludes_confusion_while_shared_divinity_excludes_multiplication_of_nature[where father=father and son=son and nature=nature and generates=generates and separated=separated, OF origin irreflexive common division])
 show ?thesis using relation common designation by blast
qed

lemma the_sons_proper_name_and_the_common_wisdom_have_different_conditions_for_transfer:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and proper :: "'person \<Rightarrow> bool"
    and wise :: "'nature \<Rightarrow> bool"
  assumes common: "nature son = nature father"
    and sonship: "proper son"
    and unique: "\<forall>p. proper p \<longrightarrow> p = son"
    and distinct: "father \<noteq> son"
    and wisdom: "wise (nature son)"
  shows "(proper son \<and> \<not> proper father) \<and> (wise (nature son) \<and> wise (nature father)) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> proper p \<longrightarrow> proper q)"
proof -
 have limited: "\<not> (\<forall>p q. nature p = nature q \<longrightarrow> proper p \<longrightarrow> proper q)"
   by (rule personal_name_does_not_transfer_with_essence[where father=father and son=son and nature=nature and proper=proper, OF common sonship unique distinct])
 show ?thesis using limited common sonship unique distinct wisdom by metis
qed

lemma one_god_preserves_the_bearer_and_excludes_a_second_without_adding_a_quantity:
  fixes god :: "'being"
    and divine quantitative :: "'being \<Rightarrow> bool"
  assumes bearer: "divine god"
    and simplicity: "\<not> quantitative god"
  shows "((\<forall>x. divine x \<longrightarrow> x = god) \<longleftrightarrow> \<not> (\<exists>x y. divine x \<and> divine y \<and> x \<noteq> y)) \<and> (\<exists>x. divine x \<and> \<not> quantitative x)"
  using assms singular_predication_of_deity_excludes_another_god_without_a_measure_of_size[where god=god and divine=divine and quantitative=quantitative] by metis

lemma the_plural_utterance_and_the_shared_image_exclude_both_a_solitary_speaker_and_an_alien_partner:
  fixes speaker partner :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and invites joinsInOurImage :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes summons: "invites speaker partner"
    and company: "\<forall>p q. invites p q \<longrightarrow> p \<noteq> q"
    and possessive: "joinsInOurImage speaker partner"
    and commonImage: "\<forall>p q. joinsInOurImage p q \<longrightarrow> nature p = nature q"
  shows "(speaker \<noteq> partner \<and> nature speaker = nature partner) \<and> \<not> (\<forall>p q. invites p q \<longrightarrow> p = q) \<and> \<not> (\<forall>p q. invites p q \<longrightarrow> nature p \<noteq> nature q)"
  using assms by blast

lemma counting_two_named_persons_does_not_exhaust_the_persons_or_count_two_divine_natures:
  fixes father son spirit :: "'person"
    and namedInPair :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes pairScope: "\<forall>p. namedInPair p \<longleftrightarrow> p = father \<or> p = son"
    and apart: "father \<noteq> son \<and> spirit \<noteq> father \<and> spirit \<noteq> son"
    and unity: "nature father = nature son"
  shows "(namedInPair father \<and> namedInPair son \<and> \<not> namedInPair spirit) \<and> (\<exists>p q. namedInPair p \<and> namedInPair q \<and> p \<noteq> q) \<and> \<not> (\<forall>p q. namedInPair p \<longrightarrow> namedInPair q \<longrightarrow> p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
  using assms by metis

lemma the_opening_difficulty_about_number_fails_if_counting_distinct_persons_need_not_multiply_their_shared_essence:
  fixes father son :: "'person"
    and god :: "'being"
    and nature :: "'person \<Rightarrow> 'being"
    and divine quantitative :: "'being \<Rightarrow> bool"
  assumes distinct: "father \<noteq> son"
    and first: "nature father = god"
    and second: "nature son = god"
    and bearer: "divine god"
    and unity: "\<forall>x. divine x \<longrightarrow> x = god"
    and simplicity: "\<not> quantitative god"
  shows "(\<exists>p q. p \<noteq> q \<and> nature p = nature q) \<and> \<not> (\<exists>x y. divine x \<and> divine y \<and> x \<noteq> y) \<and> (\<exists>x. divine x \<and> \<not> quantitative x)"
proof -
 note essential = singular_predication_of_deity_excludes_another_god_without_a_measure_of_size[where god=god and divine=divine and quantitative=quantitative, OF bearer unity simplicity]
 show ?thesis using essential distinct first second by metis
qed

lemma the_three_subsistences_support_exactly_one_supreme_good_in_the_masters_reuse_of_the_first_distinctions_argument:
  fixes father son spirit :: "'person"
    and first second :: "'enjoyer"
    and supreme :: "'good"
    and namedGood :: "'person \<Rightarrow> 'good"
    and endOf :: "'enjoyer \<Rightarrow> 'good"
    and enjoys :: "'enjoyer \<Rightarrow> bool"
    and counted :: "'person \<Rightarrow> bool"
  assumes persons: "namedGood father = supreme \<and> namedGood son = supreme \<and> namedGood spirit = supreme"
    and commonEnd: "\<forall>x. enjoys x \<longrightarrow> endOf x = supreme"
    and participants: "enjoys first \<and> enjoys second"
    and different: "first \<noteq> second"
    and distinction: "father \<noteq> son"
    and enumeration: "\<forall>p. counted p \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit"
  shows "(\<forall>g. (\<exists>p. counted p \<and> namedGood p = g) \<longleftrightarrow> g = endOf first) \<and> (endOf first = endOf second) \<and> \<not> (\<forall>p q. namedGood p = namedGood q \<longrightarrow> p = q)"
proof -
 note common = the_three_persons_named_as_objects_of_enjoyment_do_not_assign_different_supreme_goods_to_their_enjoyers[where father=father and son=son and spirit=spirit and first=first and second=second and supreme=supreme and namedGood=namedGood and endOf=endOf and enjoys=enjoys, OF persons commonEnd participants different]
 note distinctNames = the_one_supreme_object_of_enjoyment_can_be_named_through_distinct_personal_referents[where father=father and son=son and supreme=supreme and goodNamed=namedGood, OF distinction persons[THEN conjunct1] persons[THEN conjunct2, THEN conjunct1]]
 show ?thesis using common distinctNames enumeration by metis
qed

lemma to_be_a_person_is_not_to_be_a_person_of_two_others_in_the_way_one_is_a_friend_of_two_others:
  fixes father son spirit :: "'person"
    and friendOf personOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and isPerson :: "'person \<Rightarrow> bool"
  assumes friends: "friendOf father son \<and> friendOf father spirit"
    and substantive: "isPerson father"
    and genitives: "\<not> personOf father son \<and> \<not> personOf father spirit"
    and distinct: "son \<noteq> spirit"
  shows "(isPerson father \<and> friendOf father son \<and> friendOf father spirit) \<and> (\<not> personOf father son \<and> \<not> personOf father spirit) \<and> \<not> (\<forall>p q. friendOf p q \<longrightarrow> personOf p q) \<and> (\<exists>x y. x \<noteq> y \<and> friendOf father x \<and> friendOf father y \<and> \<not> personOf father x \<and> \<not> personOf father y)"
  using assms by metis

lemma augustines_unworked_gold_and_nongolden_statue_exclude_identifying_being_gold_with_being_a_statue:
  fixes raw statueOfOtherMaterial goldenStatue :: "'object"
    and gold statue madeIntoStatue :: "'object \<Rightarrow> bool"
  assumes unworked: "gold raw \<and> \<not> madeIntoStatue raw"
    and shaped: "\<forall>x. statue x \<longrightarrow> madeIntoStatue x"
    and other: "statue statueOfOtherMaterial \<and> \<not> gold statueOfOtherMaterial"
    and both: "gold goldenStatue \<and> statue goldenStatue"
  shows "(gold raw \<and> \<not> statue raw) \<and> (statue statueOfOtherMaterial \<and> \<not> gold statueOfOtherMaterial) \<and> (gold goldenStatue \<and> statue goldenStatue) \<and> \<not> (\<forall>x. gold x \<longleftrightarrow> statue x) \<and> \<not> (\<forall>x. statue x \<longrightarrow> gold x)"
  using assms by metis

lemma the_words_in_person_and_personally_can_mark_distinct_bearers_even_when_the_singular_person_designates_one_shared_essence:
  fixes father son spirit :: "'person"
    and deity :: "'nature"
    and nature godTerm personTerm :: "'person \<Rightarrow> 'nature"
    and mark :: "'person \<Rightarrow> 'mark"
  assumes fatherSon: "mark father \<noteq> mark son"
    and sonSpirit: "mark son \<noteq> mark spirit"
    and fatherSpirit: "mark father \<noteq> mark spirit"
    and asGod: "\<forall>p. godTerm p = nature p"
    and asPerson: "\<forall>p. personTerm p = nature p"
    and common: "\<forall>p. nature p = deity"
  shows "(father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit) \<and> (personTerm father = personTerm son \<and> personTerm son = personTerm spirit) \<and> (godTerm father = personTerm father \<and> godTerm spirit = personTerm spirit) \<and> \<not> (\<exists>readMark::'nature \<Rightarrow> 'mark. \<forall>p. mark p = readMark (personTerm p))"
proof -
 note singular = two_singular_predicates_can_designate_one_essence_in_each_person[where godTerm=godTerm and personTerm=personTerm and nature=nature and deity=deity, OF asGod asPerson common]
 note distinct = different_personal_properties_require_distinct_bearers[where father=father and son=son and characteristic=mark, OF fatherSon]
 have other: "son \<noteq> spirit \<and> father \<noteq> spirit" using sonSpirit fatherSpirit by auto
 show ?thesis using singular distinct other fatherSon by metis
qed

lemma augustines_comparison_with_three_friends_requires_a_reciprocal_use_which_the_name_person_does_not_have:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and common :: "'nature \<Rightarrow> bool"
    and paternal :: "'person \<Rightarrow> bool"
    and personOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes one: "nature father = nature son"
    and fatherPerson: "common (nature father)"
    and fatherhood: "paternal father"
    and sonship: "\<not> paternal son"
    and self: "personOf father father"
    and reference: "\<forall>x y. personOf x y \<longrightarrow> x = y"
  shows "(common (nature father) \<and> common (nature son) \<and> father \<noteq> son) \<and> personOf father father \<and> \<not> personOf father son \<and> \<not> (\<forall>x y. common (nature x) \<longrightarrow> common (nature y) \<longrightarrow> x \<noteq> y \<longrightarrow> personOf x y)"
proof -
 note persons = the_essential_reading_of_person_does_not_distinguish_the_father_from_the_son[where father=father and son=son and nature=nature and personal=common and paternal=paternal, OF one fatherPerson fatherhood sonship]
 have distinct: "father \<noteq> son" using persons by blast
 have excluded: "\<not> personOf father son" using distinct reference by blast
 show ?thesis using persons distinct excluded fatherPerson self by blast
qed

lemma the_masters_paraphrase_of_the_person_of_the_father_can_hold_by_identity_of_the_reality_without_fixing_the_terms_mode_of_signification:
  fixes personTerm essenceTerm :: "'term"
    and hypostasis nature :: "'sense"
    and divine :: "'reality"
    and means :: "'term \<Rightarrow> 'sense"
    and denotes :: "'sense \<Rightarrow> 'reality"
  assumes personal: "means personTerm = hypostasis"
    and essential: "means essenceTerm = nature"
    and first: "denotes hypostasis = divine"
    and second: "denotes nature = divine"
    and difference: "hypostasis \<noteq> nature"
  shows "(denotes (means personTerm) = denotes (means essenceTerm)) \<and> means personTerm \<noteq> means essenceTerm \<and> \<not> (\<forall>x y. denotes (means x) = denotes (means y) \<longrightarrow> means x = means y)"
  using assms by metis

lemma the_common_silence_about_three_essences_and_three_persons_leaves_the_distinction_of_natures_as_a_further_test:
  fixes persons gods essences :: "'formula"
    and written contradicted indicatesDiverse admissible :: "'formula \<Rightarrow> bool"
  assumes personsSilent: "\<not> written persons"
    and godsSilent: "\<not> written gods"
    and personsOpen: "\<not> contradicted persons"
    and godsExcluded: "contradicted gods"
    and thirdSilent: "\<not> written essences"
    and thirdOpen: "\<not> contradicted essences"
    and difference: "indicatesDiverse essences"
    and unity: "\<forall>f. indicatesDiverse f \<longrightarrow> \<not> admissible f"
    and use: "admissible persons"
  shows "(\<exists>f. \<not> written f \<and> contradicted f) \<and> (\<not> written persons \<and> \<not> contradicted persons \<and> admissible persons) \<and> (\<not> written essences \<and> \<not> contradicted essences \<and> \<not> admissible essences) \<and> \<not> (\<forall>f. \<not> written f \<longrightarrow> \<not> contradicted f \<longrightarrow> admissible f)"
proof -
 note earlier = scriptural_silence_does_not_by_itself_explain_the_different_verdicts_on_two_plural_formulas[where persons=persons and gods=gods and explicit=written and contradicts=contradicted, OF personsSilent godsSilent personsOpen godsExcluded]
 have excluded: "\<not> admissible essences" using unity difference by blast
 show ?thesis using earlier personsSilent personsOpen use thirdSilent thirdOpen excluded by blast
qed

lemma the_exception_for_personal_names_in_the_profession_of_faith_prevents_transferring_paternity_with_common_divine_predicates:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and paternal :: "'name"
    and mark :: "'person \<Rightarrow> 'name"
    and common :: "'name \<Rightarrow> bool"
    and essential :: "'nature \<Rightarrow> 'name \<Rightarrow> bool"
    and said :: "'person \<Rightarrow> 'name \<Rightarrow> bool"
  assumes unity: "nature father = nature son \<and> nature son = nature spirit"
    and marks: "mark father \<noteq> mark son"
    and usage: "\<forall>p n. common n \<longrightarrow> (said p n \<longleftrightarrow> essential (nature p) n)"
    and proper: "\<forall>p. said p paternal \<longleftrightarrow> mark p = mark father"
  shows "(father \<noteq> son \<and> nature father = nature son) \<and> (\<forall>n. common n \<longrightarrow> (said father n \<longleftrightarrow> said son n) \<and> (said son n \<longleftrightarrow> said spirit n)) \<and> (said father paternal \<and> \<not> said son paternal) \<and> \<not> common paternal"
proof -
 have bearers: "father \<noteq> son" by (rule different_personal_properties_require_distinct_bearers[where characteristic=mark, OF marks])
 have share: "\<forall>n. common n \<longrightarrow> (said father n \<longleftrightarrow> said son n) \<and> (said son n \<longleftrightarrow> said spirit n)" using unity usage by metis
 have pos: "said father paternal" and neg: "\<not> said son paternal" using proper marks by metis+
 show ?thesis using unity bearers share pos neg by blast
qed

lemma the_persistence_of_each_proper_name_excludes_succession_in_a_role_and_leaves_the_other_persons_present:
  fixes early later :: "'stage"
    and father son spirit :: "'person"
    and paternal filial proceeding :: "'name"
    and bearer :: "'stage \<Rightarrow> 'name \<Rightarrow> 'person"
    and present :: "'stage \<Rightarrow> 'person \<Rightarrow> bool"
  assumes fixed: "\<forall>t. bearer t paternal = father \<and> bearer t filial = son \<and> bearer t proceeding = spirit"
    and real: "\<forall>t n. present t (bearer t n)"
    and distinct: "father \<noteq> son \<and> father \<noteq> spirit"
  shows "(bearer early paternal = bearer later paternal \<and> bearer early filial = bearer later filial \<and> bearer early proceeding = bearer later proceeding) \<and> (\<forall>t. present t father \<and> present t son \<and> present t spirit) \<and> \<not> (\<exists>t. bearer t filial = father \<or> bearer t proceeding = father)"
  using assms by metis

lemma the_longer_text_identifies_person_with_subsistence_in_a_clause_absent_from_some_witnesses_while_damascene_supplies_a_second_attestation:
  fixes longer shorter john :: "'witness"
    and namesProperties namesSubsistences greekGloss directlyEquates :: "'witness \<Rightarrow> bool"
  assumes properties: "namesProperties longer \<and> namesProperties shorter"
    and reading: "greekGloss longer \<and> \<not> greekGloss shorter"
    and glossRule: "\<forall>w. greekGloss w \<longrightarrow> namesSubsistences w"
    and directTest: "\<forall>w. directlyEquates w \<longleftrightarrow> greekGloss w"
    and damascene: "namesSubsistences john"
  shows "(namesProperties longer \<and> namesSubsistences longer \<and> directlyEquates longer) \<and> (namesProperties shorter \<and> \<not> directlyEquates shorter) \<and> (\<exists>w. namesSubsistences w) \<and> \<not> (\<forall>w. namesProperties w \<longrightarrow> directlyEquates w)"
  using assms by metis

lemma the_count_of_three_can_be_professed_of_subsisting_persons_only_under_a_different_reading_from_the_count_of_divine_substances:
  fixes personal essential :: "'sense"
    and number :: "'sense \<Rightarrow> nat"
    and trueCount :: "'sense \<Rightarrow> nat \<Rightarrow> bool"
  assumes persons: "number personal = 3"
    and nature: "number essential = 1"
    and truth: "\<forall>s n. trueCount s n \<longleftrightarrow> number s = n"
  shows "(trueCount personal 3 \<and> trueCount essential 1) \<and> (\<not> trueCount personal 1 \<and> \<not> trueCount essential 3) \<and> personal \<noteq> essential"
proof -
  have distinct: "personal \<noteq> essential" using persons nature by auto
  show ?thesis by (simp add: truth[rule_format] persons nature distinct)
qed

lemma the_same_word_with_different_meanings_and_different_words_with_the_same_meaning_are_independent_tests_in_the_dispute_with_jerome:
  fixes greekPersonal latinPersonal greekEssential :: "'use"
    and word :: "'use \<Rightarrow> 'word"
    and meaning :: "'use \<Rightarrow> 'sense"
  assumes vocabulary: "word greekPersonal \<noteq> word latinPersonal"
    and common: "meaning greekPersonal = meaning latinPersonal"
    and oneForm: "word greekPersonal = word greekEssential"
    and division: "meaning greekPersonal \<noteq> meaning greekEssential"
  shows "(\<not> (\<forall>x y. meaning x = meaning y \<longrightarrow> word x = word y)) \<and> (\<not> (\<forall>x y. word x = word y \<longrightarrow> meaning x = meaning y)) \<and> latinPersonal \<noteq> greekEssential"
  using assms by metis

lemma the_profession_of_three_subsistents_does_not_require_an_unexplained_formula_from_every_speaker:
  fixes explained bare :: "'use"
    and affirmsHypostasis permissible acceptsCreed :: "'use \<Rightarrow> bool"
  assumes profession: "affirmsHypostasis explained"
    and endorsed: "permissible explained"
    and orthodox: "acceptsCreed explained \<and> acceptsCreed bare"
    and unqualified: "affirmsHypostasis bare"
    and disputed: "\<not> permissible bare"
  shows "(\<not> (\<forall>x. affirmsHypostasis x \<longrightarrow> \<not> permissible x)) \<and> \<not> (\<forall>x. affirmsHypostasis x \<longrightarrow> permissible x) \<and> \<not> (\<forall>x. acceptsCreed x \<longrightarrow> permissible x) \<and> explained \<noteq> bare"
proof -
  note some = jeromes_profession_excludes_a_blanket_rejection_of_hypostasis[where profession=explained and affirmsHypostasis=affirmsHypostasis and permissible=permissible, OF profession endorsed]
  show ?thesis using some orthodox unqualified disputed endorsed by blast
qed

lemma ambroses_use_of_god_among_the_marks_of_the_sons_origin_does_not_make_deity_a_personal_property_of_the_son:
  fixes father son :: "'person"
    and godName sonName :: "'name"
    and marksOrigin :: "'name \<Rightarrow> bool"
    and applies :: "'name \<Rightarrow> 'person \<Rightarrow> bool"
  assumes godInList: "marksOrigin godName"
    and sonInList: "marksOrigin sonName"
    and deity: "applies godName father \<and> applies godName son"
    and filial: "applies sonName son \<and> \<not> applies sonName father"
    and persons: "father \<noteq> son"
  shows "(\<exists>n. marksOrigin n \<and> applies n son \<and> \<not> applies n father) \<and> (\<exists>n. marksOrigin n \<and> applies n father \<and> applies n son) \<and> \<not> (\<forall>n p. marksOrigin n \<longrightarrow> applies n p \<longrightarrow> p = son)"
using assms by auto

lemma common_temporal_names_and_a_restricted_temporal_mission_distinguish_two_uses_of_names_relative_to_creatures:
  fixes early late :: "'time"
    and father son :: "'person"
    and subjectAt :: "'time \<Rightarrow> 'creature \<Rightarrow> bool"
    and lordAt :: "'time \<Rightarrow> bool"
    and lord sent :: "'person \<Rightarrow> bool"
  assumes noSubjects: "\<forall>c. \<not> subjectAt early c"
    and created: "\<exists>c. subjectAt late c"
    and lordship: "\<forall>t. lordAt t \<longleftrightarrow> (\<exists>c. subjectAt t c)"
    and commonTitle: "\<forall>p. lord p"
    and mission: "sent son \<and> \<not> sent father"
  shows "(\<not> lordAt early \<and> lordAt late) \<and> (\<exists>p. lord p \<and> sent p) \<and> (\<exists>p. lord p \<and> \<not> sent p)"
proof -
  note begins = lordship_begins_with_a_subject[where early=early and late=late and subjectAt=subjectAt and lordAt=lordAt, OF noSubjects created lordship]
  show ?thesis using begins commonTitle mission by blast
qed

lemma a_collective_title_and_a_common_essential_name_have_different_distributions_despite_reaching_the_same_three_persons:
  fixes father son :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and divine :: "'nature \<Rightarrow> bool"
    and member :: "'person \<Rightarrow> bool"
  assumes one: "\<forall>p. nature p = deity"
    and essential: "divine deity"
    and members: "member father \<and> member son"
    and distinct: "father \<noteq> son"
  shows "(\<forall>p. divine (nature p)) \<and> \<not> (\<exists>single. \<forall>p. member p \<longrightarrow> p = single)"
proof -
  note all = essential_predication_reaches_each_person_through_one_and_the_same_nature[where deity=deity and nature=nature and attributed=divine, OF one essential]
  show ?thesis using all members distinct by metis
qed

lemma the_incarnate_son_supplies_a_counterexample_to_identifying_every_temporal_name_with_a_relation_in_lombards_list:
  fixes father son :: "'person"
    and incarnateName lordName :: "'name"
    and divine incarnate :: "'person \<Rightarrow> bool"
    and temporal relativeName :: "'name \<Rightarrow> bool"
  assumes fatherData: "divine father \<and> \<not> incarnate father"
    and sonData: "divine son \<and> incarnate son"
    and incarnationClass: "temporal incarnateName \<and> \<not> relativeName incarnateName"
    and lordClass: "temporal lordName \<and> relativeName lordName"
  shows "(\<not> (\<forall>n. temporal n \<longrightarrow> relativeName n)) \<and> (\<exists>n. temporal n \<and> relativeName n) \<and> \<not> (\<forall>p. divine p \<longrightarrow> incarnate p)"
proof -
  note person = incarnation_is_a_temporal_predicate_not_distributed_to_every_divine_person[where father=father and son=son and divine=divine and incarnate=incarnate, OF fatherData sonData]
  show ?thesis using person incarnationClass lordClass by blast
qed

lemma one_essential_ground_suffices_for_each_of_the_three_examples_of_singular_divine_predication:
  fixes deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and god great almighty :: "'nature \<Rightarrow> bool"
  assumes one: "\<forall>p. nature p = deity"
    and properties: "god deity \<and> great deity \<and> almighty deity"
  shows "(\<forall>p. god (nature p) \<and> great (nature p) \<and> almighty (nature p)) \<and> \<not> (\<exists>p q. nature p \<noteq> nature q)"
by (rule essential_predication_reaches_each_person_through_one_and_the_same_nature[where attributed="\<lambda>n. god n \<and> great n \<and> almighty n", OF one properties])

lemma excluding_an_external_greatness_leaves_the_identical_ground_and_rules_out_a_plurality_of_measures:
  fixes god :: "'being"
    and derives greater :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and measures :: "'being \<Rightarrow> bool"
  assumes participation: "\<forall>m. derives god m \<longrightarrow> greater m god"
    and supremacy: "\<forall>m. \<not> greater m god"
    and casesOfMeasure: "\<forall>m. measures m \<longrightarrow> m = god \<or> derives god m"
    and actual: "\<exists>m. measures m"
  shows "measures god \<and> (\<forall>m. measures m \<longrightarrow> m = god) \<and> (\<forall>m n. measures m \<longrightarrow> measures n \<longrightarrow> m = n)"
proof -
  note excluded = supreme_divine_greatness_excludes_participation_in_a_greater_external_measure[where god=god and derivesMeasureFrom=derives and greater=greater, OF participation supremacy]
  have unique: "\<forall>m. measures m \<longrightarrow> m = god" using excluded casesOfMeasure by blast
  show ?thesis using unique actual by metis
qed

lemma augustines_two_uses_of_father_distinguish_the_personal_correlate_from_the_relation_of_adopted_children_to_the_trinity:
  fixes father son trinity :: "'subject"
    and child :: "'child"
    and paternal :: "'subject \<Rightarrow> bool"
    and fatherOfAdopted :: "'subject \<Rightarrow> 'child \<Rightarrow> bool"
  assumes properName: "\<forall>p. paternal p \<longrightarrow> p = father"
    and distinct: "son \<noteq> father"
    and collective: "trinity \<noteq> father"
    and adoption: "fatherOfAdopted trinity child"
  shows "\<not> paternal son \<and> \<not> paternal trinity \<and> \<not> (\<forall>p c. fatherOfAdopted p c \<longrightarrow> paternal p)"
using assms by auto

lemma the_plural_of_person_counts_three_distinct_bearers_while_the_essential_description_is_true_on_one_reality:
  fixes father son spirit :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and personal :: "'person \<Rightarrow> bool"
  assumes persons: "personal father \<and> personal son \<and> personal spirit"
    and distinct: "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
    and one: "\<forall>p. nature p = deity"
  shows "(\<exists>p q r. personal p \<and> personal q \<and> personal r \<and> p \<noteq> q \<and> p \<noteq> r \<and> q \<noteq> r) \<and> (nature father = nature son \<and> nature son = nature spirit) \<and> \<not> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
proof -
  have nat: "\<forall>p q. nature p = nature q" using one by simp
  have fs: "father \<noteq> son" using distinct by simp
  have eq: "nature father = nature son" using nat by blast
  note counter = the_three_what_question_cannot_be_answered_by_counting_divine_natures[OF fs eq]
  have tri: "\<exists>p q r. personal p \<and> personal q \<and> personal r \<and> p \<noteq> q \<and> p \<noteq> r \<and> q \<noteq> r"
    by (intro exI[of _ father] exI[of _ son] exI[of _ spirit]) (use persons distinct in auto)
  show ?thesis using nat tri counter by blast
qed

lemma a_word_can_answer_the_question_about_the_three_without_comprehensively_explaining_the_ineffable_reality:
  fixes expression :: "'name"
    and unexpressed :: "'truth"
    and applies :: "'name \<Rightarrow> 'person \<Rightarrow> bool"
    and conveys :: "'name \<Rightarrow> 'truth \<Rightarrow> bool"
    and aboutGod :: "'truth \<Rightarrow> bool"
    and answers :: "'name \<Rightarrow> bool"
  assumes common: "\<forall>p. applies expression p"
    and criterion: "\<forall>n. (\<forall>p. applies n p) \<longrightarrow> answers n"
    and reality: "aboutGod unexpressed"
    and limited: "\<not> conveys expression unexpressed"
  shows "answers expression \<and> \<not> (\<forall>claim. aboutGod claim \<longrightarrow> conveys expression claim) \<and> \<not> (\<forall>n. answers n \<longrightarrow> (\<forall>claim. aboutGod claim \<longrightarrow> conveys n claim))"
using assms by auto

lemma the_unexpressed_plural_for_persons_and_the_express_confession_of_one_god_make_two_different_tests:
  fixes father son :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and divine :: "'nature \<Rightarrow> bool"
  assumes unique: "\<forall>n. divine n \<longrightarrow> n = deity"
    and one: "nature father = deity \<and> nature son = deity"
    and truth: "divine deity"
    and persons: "father \<noteq> son"
  shows "\<not> (\<exists>m n. divine m \<and> divine n \<and> m \<noteq> n) \<and> (\<exists>p q. p \<noteq> q \<and> divine (nature p) \<and> divine (nature q) \<and> nature p = nature q)"
proof -
  have excluded: "\<not> (\<exists>m n. divine m \<and> divine n \<and> m \<noteq> n)" using unique by metis
  have joint: "father \<noteq> son \<and> divine (nature father) \<and> divine (nature son) \<and> nature father = nature son" using one truth persons by simp
  show ?thesis using excluded joint by blast
qed

lemma rejecting_three_essences_and_refusing_to_deny_the_three_preserve_distinct_constraints_on_an_answer:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes persons: "father \<noteq> son"
    and one: "nature father = nature son"
  shows "\<not> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> p = q)"
proof -
  note first = the_three_what_question_cannot_be_answered_by_counting_divine_natures[OF persons one]
  note second = distinct_hypostases_do_not_count_distinct_essences[OF persons one]
  show ?thesis using first second by blast
qed

lemma the_greek_speakers_preference_for_hypostases_does_not_make_an_alternative_personal_term_unintelligible:
  fixes father :: "'person"
    and latin hypostasis prosopon :: "'name"
    and refers :: "'name \<Rightarrow> 'person"
    and preferred :: "'name \<Rightarrow> bool"
  assumes first: "refers latin = father"
    and second: "refers hypostasis = father"
    and alternative: "refers prosopon = father"
    and custom: "preferred hypostasis \<and> \<not> preferred prosopon"
  shows "(refers latin = refers hypostasis \<and> refers latin = refers prosopon) \<and> (\<exists>n m. preferred n \<and> \<not> preferred m \<and> refers n = refers m)"
proof -
  have pair: "\<exists>n m. preferred n \<and> \<not> preferred m \<and> refers n = refers m"
    by (intro exI[of _ hypostasis] exI[of _ prosopon]) (use custom second alternative in simp)
  show ?thesis using first second alternative pair by simp
qed

lemma the_use_of_diverse_for_distinct_persons_gives_no_licence_to_infer_diverse_natures:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and wordApplies :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes reading: "\<forall>p q. wordApplies p q \<longleftrightarrow> p \<noteq> q"
    and persons: "father \<noteq> son"
    and one: "nature father = nature son"
  shows "wordApplies father son \<and> nature father = nature son \<and> \<not> (\<forall>p q. wordApplies p q \<longrightarrow> nature p \<noteq> nature q)"
using assms by auto

lemma ambroses_equality_compares_distinct_subjects_without_making_their_divine_power_different:
  fixes father son :: "'person"
    and someWork :: "'work"
    and does :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
  assumes persons: "father \<noteq> son"
    and act: "does father someWork"
    and works: "\<forall>w. does father w \<longrightarrow> does son w"
  shows "(\<exists>p q. p \<noteq> q \<and> does p someWork \<and> does q someWork) \<and> \<not> (\<exists>w. does father w \<and> \<not> does son w)"
using assms by auto

lemma an_affirmed_unity_of_nature_and_a_real_generation_jointly_exclude_the_two_contrary_errors_about_the_son:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and begets separated :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and personal: "\<forall>p. \<not> begets p p"
    and one: "nature father = nature son"
    and division: "\<forall>p q. separated p q \<longrightarrow> nature p \<noteq> nature q"
  shows "father \<noteq> son \<and> (\<not> separated father son \<and> \<not> (\<forall>p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q))"
proof -
  have dist: "father \<noteq> son" using generation personal by blast
  note excluded = the_three_what_question_cannot_be_answered_by_counting_divine_natures[OF dist one]
  show ?thesis using dist excluded division[rule_format, of father son] one by blast
qed

lemma the_three_personal_subjects_agree_in_divinity_without_constituting_a_compound_of_distinct_divine_natures:
  fixes father son spirit :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and composite :: "bool"
  assumes one: "\<forall>p. nature p = deity"
    and division: "composite \<longrightarrow> (\<exists>p q. nature p \<noteq> nature q)"
    and persons: "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "\<not> composite \<and> (\<exists>p q r. p \<noteq> q \<and> p \<noteq> r \<and> q \<noteq> r \<and> nature p = deity)"
proof -
  have same: "\<forall>p q. nature p = nature q" using one by simp
  have tri: "\<exists>p q r. p \<noteq> q \<and> p \<noteq> r \<and> q \<noteq> r \<and> nature p = deity" by (intro exI[of _ father] exI[of _ son] exI[of _ spirit]) (use persons one in auto)
  show ?thesis using same division tri by blast
qed

lemma one_father_and_one_son_exclude_a_second_bearer_under_each_title_without_making_the_two_bearers_identical:
  fixes father son :: "'person"
    and paternal filial :: "'person \<Rightarrow> bool"
  assumes first: "paternal father"
    and second: "filial son"
    and fatherOnly: "\<forall>p. paternal p \<longrightarrow> p = father"
    and sonOnly: "\<forall>p. filial p \<longrightarrow> p = son"
    and distinct: "father \<noteq> son"
  shows "(\<not> (\<exists>p. paternal p \<and> p \<noteq> father)) \<and> (\<not> (\<exists>p. filial p \<and> p \<noteq> son)) \<and> (\<not> paternal son \<and> \<not> filial father)"
proof -
  note fathers = one_father_excludes_an_additional_bearer_of_paternity[where father=father and paternity=paternal, OF first fatherOnly]
  note sons = one_father_excludes_an_additional_bearer_of_paternity[where father=son and paternity=filial, OF second sonOnly]
  show ?thesis using fathers sons distinct fatherOnly[rule_format, of son] sonOnly[rule_format, of father] by blast
qed

lemma plural_predication_by_itself_is_compatible_with_two_named_persons_or_with_a_third_and_does_not_decide_between_them:
  fixes father son spirit :: "'person"
    and pair triad :: "'person \<Rightarrow> bool"
  assumes two: "pair father \<and> pair son"
    and three: "triad father \<and> triad son \<and> triad spirit"
    and distinct: "father \<noteq> son"
    and pairStops: "\<not> pair spirit"
  shows "((\<exists>p q. pair p \<and> pair q \<and> p \<noteq> q) \<and> (\<exists>p q. triad p \<and> triad q \<and> p \<noteq> q)) \<and> (\<exists>p. triad p \<and> \<not> pair p)"
using assms by auto

lemma the_named_spirit_excludes_the_father_and_son_as_an_exhaustive_pair_while_the_three_names_exclude_any_fourth:
  fixes father son spirit :: "'person"
  assumes named: "\<forall>p. p = father \<or> p = son \<or> p = spirit"
    and distinct: "father \<noteq> son \<and> spirit \<noteq> father \<and> spirit \<noteq> son"
  shows "(\<not> (\<forall>p. p = father) \<and> \<not> (\<forall>p. p = son) \<and> \<not> (\<forall>p. p = father \<or> p = son)) \<and> \<not> (\<exists>p. p \<noteq> father \<and> p \<noteq> son \<and> p \<noteq> spirit)"
proof -
  have fs: "father \<noteq> son" using distinct by simp
  note bounds = three_names_exclude_solitude_and_a_fourth[OF named fs]
  show ?thesis using bounds distinct by blast
qed

lemma the_synonymous_readings_of_distinction_and_discretion_preserve_one_nature_and_deny_a_confusion_of_persons:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and distinctName discreteName divided :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "\<forall>p q. distinctName p q \<longleftrightarrow> p \<noteq> q"
    and second: "\<forall>p q. discreteName p q \<longleftrightarrow> p \<noteq> q"
    and persons: "father \<noteq> son"
    and one: "nature father = nature son"
    and separates: "\<forall>p q. divided p q \<longrightarrow> nature p \<noteq> nature q"
  shows "(\<forall>p q. distinctName p q \<longleftrightarrow> discreteName p q) \<and> distinctName father son \<and> discreteName father son \<and> \<not> divided father son"
using assms by auto

lemma ambroses_one_power_with_several_personal_bearers_excludes_counting_a_separate_divine_power_for_each:
  fixes father son :: "'person"
    and onePower :: "'power"
    and powerOf :: "'person \<Rightarrow> 'power"
  assumes shared: "\<forall>p. powerOf p = onePower"
    and persons: "father \<noteq> son"
  shows "(\<exists>p q. p \<noteq> q \<and> powerOf p = powerOf q) \<and> \<not> (\<forall>p q. p \<noteq> q \<longrightarrow> powerOf p \<noteq> powerOf q) \<and> \<not> (\<exists>x y. x \<noteq> y \<and> (\<exists>p. powerOf p = x) \<and> (\<exists>p. powerOf p = y))"
proof -
  have same: "\<forall>p q. powerOf p = powerOf q" using shared by simp
  have pair: "\<exists>p q. p \<noteq> q \<and> powerOf p = powerOf q" by (intro exI[of _ father] exI[of _ son]) (use persons shared in simp)
  show ?thesis using pair same by metis
qed

lemma isidores_personal_series_and_singular_divinity_exclude_a_repetition_of_deity_for_each_personal_name:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes named: "\<forall>p. p = father \<or> p = son \<or> p = spirit"
    and persons: "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
    and unity: "nature father = nature son \<and> nature son = nature spirit"
  shows "(\<exists>e. \<forall>p. nature p = e) \<and> \<not> (\<exists>p q r. nature p \<noteq> nature q \<and> nature p \<noteq> nature r \<and> nature q \<noteq> nature r) \<and> father \<noteq> spirit"
proof -
  note isidore = isidores_numerable_trinity_and_singular_unity_admit_one_essence_and_three_named_persons[OF named persons unity]
  obtain e where one: "\<forall>p. nature p = e" using isidore by blast
  have same: "\<forall>p q. nature p = nature q" using one by simp
  show ?thesis using same isidore by blast
qed

lemma isidores_saints_called_gods_do_not_supply_multiple_instances_of_the_one_divine_nature:
  fixes angel saint :: "'being"
    and deity :: "'nature"
    and nature :: "'being \<Rightarrow> 'nature"
    and merit :: "'being \<Rightarrow> 'merit"
    and calledGod :: "'being \<Rightarrow> bool"
    and divine :: "'nature \<Rightarrow> bool"
  assumes psalm: "calledGod angel \<and> calledGod saint"
    and unequal: "merit angel \<noteq> merit saint"
    and created: "nature angel \<noteq> deity \<and> nature saint \<noteq> deity"
    and unique: "\<forall>n. divine n \<longrightarrow> n = deity"
  shows "(\<exists>x y. x \<noteq> y \<and> calledGod x \<and> calledGod y) \<and> \<not> (\<forall>x. calledGod x \<longrightarrow> divine (nature x))"
proof -
  have diff: "angel \<noteq> saint" using unequal by auto
  have pair: "\<exists>x y. x \<noteq> y \<and> calledGod x \<and> calledGod y" by (intro exI[of _ angel] exI[of _ saint]) (use diff psalm in simp)
  show ?thesis using pair unique[rule_format, of "nature angel"] created psalm by blast
qed

lemma the_dilemma_about_plural_persons_depends_on_what_is_counted_and_what_the_singular_word_was_used_to_signify:
  fixes father son :: "'person"
    and godTerm personTerm nature :: "'person \<Rightarrow> 'nature"
    and deity :: "'nature"
    and plural :: "bool"
  assumes asGod: "\<forall>p. godTerm p = nature p"
    and asPerson: "\<forall>p. personTerm p = nature p"
    and one: "\<forall>p. nature p = deity"
    and subjects: "father \<noteq> son"
    and countsNatures: "plural \<longrightarrow> personTerm father \<noteq> personTerm son"
  shows "\<not> plural \<and> (\<exists>p q. p \<noteq> q \<and> personTerm p = personTerm q) \<and> godTerm father = personTerm father"
proof -
  note singular = two_singular_predicates_can_designate_one_essence_in_each_person[OF asGod asPerson one]
  have pair: "\<exists>p q. p \<noteq> q \<and> personTerm p = personTerm q" by (intro exI[of _ father] exI[of _ son]) (use subjects singular in blast)
  show ?thesis using singular pair countsNatures by blast
qed

lemma the_first_argument_for_an_essential_plural_requires_its_rule_transferring_the_sense_of_the_singular_premises_to_the_conclusion:
  fixes singular plural essence subsistence :: "'sense"
    and grounded :: "bool"
  assumes first: "singular = essence"
    and basis: "grounded"
    and pluralUse: "plural = subsistence"
    and different: "essence \<noteq> subsistence"
  shows "((grounded \<longrightarrow> plural = singular) \<longrightarrow> plural = essence) \<and> \<not> (grounded \<longrightarrow> plural = singular)"
using assms by auto

lemma hilarys_reading_of_moses_distinguishes_the_exclusion_of_idols_from_an_exclusion_of_the_sons_deity:
  fixes father son idol :: "'person"
    and divine prohibited :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes oneGod: "divine father \<and> divine son"
    and other: "son \<noteq> father"
    and oneNature: "nature son = nature father"
    and idolRule: "prohibited idol \<and> \<not> divine idol"
  shows "(\<exists>p. prohibited p \<and> \<not> divine p) \<and> (\<exists>p. p \<noteq> father \<and> divine p) \<and> \<not> (\<forall>p. divine p \<longrightarrow> p = father) \<and> nature father = nature son"
using assms by auto

lemma one_common_essence_and_three_actual_subsistents_allow_different_answers_to_the_two_questions_using_what:
  fixes father son spirit :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and witness :: "'person \<Rightarrow> bool"
  assumes persons: "witness father \<and> witness son \<and> witness spirit"
    and distinct: "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
    and one: "\<forall>p. nature p = deity"
  shows "(\<exists>p q r. witness p \<and> witness q \<and> witness r \<and> p \<noteq> q \<and> p \<noteq> r \<and> q \<noteq> r) \<and> (\<forall>n. (\<forall>p. nature p = n) \<longleftrightarrow> n = deity)"
proof -
  note counted = the_plural_of_person_counts_three_distinct_bearers_while_the_essential_description_is_true_on_one_reality[OF persons distinct one]
  have only: "\<forall>n. (\<forall>p. nature p = n) \<longleftrightarrow> n = deity" using one by metis
  show ?thesis using only counted by blast
qed

lemma the_greek_translation_and_the_common_reality_do_not_require_divine_persons_to_be_made_out_of_the_divinity:
  fixes father son :: "'person"
    and deity :: "'reality"
    and actual :: "'person \<Rightarrow> 'reality"
    and madeFrom :: "'person \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes one: "\<forall>p. actual p = deity"
    and material: "\<forall>p n. madeFrom p n \<longrightarrow> actual p \<noteq> n"
    and subjects: "father \<noteq> son"
  shows "(\<forall>p. \<not> madeFrom p deity) \<and> actual father = actual son \<and> \<not> (\<forall>p q. actual p = actual q \<longrightarrow> p = q)"
using assms by auto

lemma the_role_of_personal_properties_in_distinguishing_the_three_is_separate_from_the_role_of_hypostases_as_the_objects_counted:
  fixes father son spirit :: "'person"
    and mark :: "'person \<Rightarrow> 'property"
  assumes different: "mark father \<noteq> mark son \<and> mark father \<noteq> mark spirit \<and> mark son \<noteq> mark spirit"
  shows "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
proof -
  have fs: "mark father \<noteq> mark son" and ft: "mark father \<noteq> mark spirit" and st: "mark son \<noteq> mark spirit" using different by auto
  show ?thesis using different_personal_properties_require_distinct_bearers[where characteristic=mark and father=father and son=son, OF fs] different_personal_properties_require_distinct_bearers[where characteristic=mark and father=father and son=spirit, OF ft] different_personal_properties_require_distinct_bearers[where characteristic=mark and father=son and son=spirit, OF st] by blast
qed

lemma the_three_constructions_of_person_require_context_to_determine_whether_essence_subsistence_or_personal_property_is_intended:
  fixes singular plural adverbial :: "'context"
    and persona :: "'word"
    and essence hypostasis property :: "'sense"
    and senseIn :: "'context \<Rightarrow> 'word \<Rightarrow> 'sense"
  assumes one: "senseIn singular persona = essence"
    and many: "senseIn plural persona = hypostasis"
    and markedUse: "senseIn adverbial persona = property"
    and distinct: "essence \<noteq> hypostasis \<and> essence \<noteq> property \<and> hypostasis \<noteq> property"
  shows "(singular \<noteq> plural \<and> singular \<noteq> adverbial \<and> plural \<noteq> adverbial) \<and> \<not> (\<exists>lexicon::'word \<Rightarrow> 'sense. lexicon persona = senseIn singular persona \<and> lexicon persona = senseIn plural persona)"
proof -
  have separate: "essence \<noteq> hypostasis" using distinct by simp
  note casesOfUse = the_two_uses_of_person_cannot_be_interpreted_by_the_word_alone[where senseIn=senseIn and persona=persona and singular=singular and plural=plural, OF one many separate]
  have first: "singular \<noteq> adverbial" using one markedUse distinct by metis
  have second: "plural \<noteq> adverbial" using many markedUse distinct by metis
  show ?thesis using first second casesOfUse by blast
qed

lemma the_damascenes_count_of_three_actual_hypostases_preserves_distinctive_properties_without_dividing_the_one_divine_nature:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and mark :: "'person \<Rightarrow> 'property"
  assumes one: "nature father = nature son \<and> nature son = nature spirit"
    and different: "mark father \<noteq> mark son \<and> mark father \<noteq> mark spirit \<and> mark son \<noteq> mark spirit"
  shows "(father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit) \<and> \<not> (\<exists>readMark::'nature \<Rightarrow> 'property. \<forall>p. mark p = readMark (nature p)) \<and> nature father = nature spirit"
proof -
  have n: "nature father = nature son" and m: "mark father \<noteq> mark son" using one different by auto
  note subjects = the_role_of_personal_properties_in_distinguishing_the_three_is_separate_from_the_role_of_hypostases_as_the_objects_counted[where mark=mark and father=father and son=son and spirit=spirit, OF different]
  note marks = distinguishing_properties_cannot_be_read_off_essence[where essence=nature and mark=mark and father=father and son=son, OF n m]
  show ?thesis using subjects marks one by metis
qed

lemma the_two_negative_descriptions_of_origin_have_different_extensions_and_together_single_out_the_spirit_among_the_three:
  fixes father son spirit :: "'person"
    and born begets proceeds :: "'person \<Rightarrow> bool"
  assumes allThree: "\<forall>p. p = father \<or> p = son \<or> p = spirit"
    and fatherMark: "begets father \<and> \<not> born father"
    and sonMark: "born son \<and> \<not> begets son"
    and spiritMark: "\<not> born spirit \<and> \<not> begets spirit \<and> proceeds spirit"
  shows "(\<forall>p. (\<not> born p \<and> \<not> begets p) \<longleftrightarrow> p = spirit) \<and> (\<exists>p. \<not> born p \<and> p \<noteq> father) \<and> (\<exists>p. \<not> begets p \<and> p \<noteq> son) \<and> proceeds spirit"
proof -
  have notFather: "spirit \<noteq> father" using spiritMark fatherMark by auto
  have notSon: "spirit \<noteq> son" using spiritMark sonMark by auto
  have only: "\<forall>p. (\<not> born p \<and> \<not> begets p) \<longleftrightarrow> p = spirit"
  proof
    fix p
    from allThree have "p = father \<or> p = son \<or> p = spirit" by (rule spec)
    then show "(\<not> born p \<and> \<not> begets p) \<longleftrightarrow> p = spirit" using fatherMark sonMark spiritMark by auto
  qed
  have first: "\<exists>p. \<not> born p \<and> p \<noteq> father" by (intro exI[of _ spirit]) (use spiritMark notFather in auto)
  have second: "\<exists>p. \<not> begets p \<and> p \<noteq> son" by (intro exI[of _ spirit]) (use spiritMark notSon in auto)
  show ?thesis using only first second spiritMark by simp
qed

lemma fulgentiuss_counterfactual_about_the_fathers_birth_from_mary_gives_a_different_argument_from_the_positive_assignment_of_origins:
  fixes father son :: "'person"
    and bornOfGod bornOfMary :: "'person \<Rightarrow> bool"
  assumes testimony: "bornOfGod son \<and> bornOfMary son"
    and unborn: "\<not> bornOfGod father"
    and supposition: "bornOfMary father \<longrightarrow> father = son"
  shows "father \<noteq> son \<and> \<not> bornOfMary father \<and> (\<exists>p. bornOfGod p \<and> bornOfMary p)"
using assms by auto

lemma an_essential_predicate_common_to_both_and_a_changeable_accident_each_fail_to_explain_the_fathers_unchanging_relative_title:
  fixes now :: "'time"
    and fatherTitle sonTitle :: "'time \<Rightarrow> bool"
    and essential accidental :: "bool"
  assumes eternal: "\<forall>t. fatherTitle t"
    and personal: "\<not> sonTitle now"
    and commonRule: "essential \<longrightarrow> (\<forall>t. fatherTitle t \<longrightarrow> sonTitle t)"
    and loss: "accidental \<longrightarrow> (\<exists>s t. fatherTitle s \<and> \<not> fatherTitle t)"
  shows "\<not> essential \<and> \<not> accidental \<and> (\<forall>t. fatherTitle t)"
proof -
  note noLoss = everlasting_paternity_excludes_a_loss_of_the_personal_property[OF eternal]
  show ?thesis using noLoss eternal personal commonRule loss by blast
qed

lemma hilarys_correlation_of_begetting_and_being_begotten_distinguishes_the_father_always_begetting_from_a_parent_who_came_to_be_one:
  fixes first :: "'time"
    and paternal filial humanParent humanBegets :: "'time \<Rightarrow> bool"
  assumes alwaysFather: "\<forall>t. paternal t"
    and correlate: "\<forall>t. paternal t \<longleftrightarrow> filial t"
    and infancy: "\<not> humanParent first"
    and parenthood: "\<forall>t. humanBegets t \<longrightarrow> humanParent t"
  shows "(\<forall>t. filial t) \<and> \<not> (\<exists>a b. filial a \<and> \<not> filial b) \<and> \<not> (\<forall>t. humanBegets t)"
proof -
  have sons: "\<forall>t. filial t" using alwaysFather correlate by auto
  note continued = everlasting_paternity_excludes_a_loss_of_the_personal_property[OF sons]
  show ?thesis using sons continued infancy parenthood by blast
qed

lemma the_acquired_filiation_of_a_former_child_of_wrath_does_not_give_the_only_begotten_a_prior_state_without_filiation:
  fixes child word :: "'person"
    and before after :: "'time"
    and adopted natural :: "'person \<Rightarrow> bool"
    and existsAt childOfGod :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes earlier: "existsAt child before \<and> \<not> childOfGod child before"
    and later: "adopted child \<and> childOfGod child after"
    and distinct: "child \<noteq> word"
    and unique: "\<forall>p. natural p \<longrightarrow> p = word"
    and birth: "\<forall>t. existsAt word t \<longrightarrow> childOfGod word t"
  shows "(\<exists>p. adopted p \<and> \<not> natural p) \<and> before \<noteq> after \<and> \<not> (\<exists>t. existsAt word t \<and> \<not> childOfGod word t) \<and> (\<exists>t. existsAt child t \<and> \<not> childOfGod child t)"
proof -
  have ad: "adopted child" using later by simp
  note human = adopted_child_is_not_the_only_begotten[where creature=child and word=word and naturallyBorn=natural and adopted=adopted, OF ad distinct unique]
  show ?thesis using human earlier later birth by auto
qed

lemma the_trinitys_common_regeneration_of_a_child_and_the_fathers_proper_generation_of_the_son_answer_different_relative_questions:
  fixes father son spirit child :: "'person"
    and regenerates begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes joint: "regenerates father child \<and> regenerates son child \<and> regenerates spirit child"
    and generation: "begets father son"
    and sole: "\<forall>p. begets p son \<longrightarrow> p = father"
    and distinct: "son \<noteq> father"
  shows "(regenerates father child \<and> regenerates son child \<and> regenerates spirit child) \<and> begets father son \<and> \<not> begets son son \<and> \<not> (\<forall>p. regenerates p child \<longrightarrow> begets p son)"
proof -
  have self: "begets son son \<longrightarrow> son = father" using sole by (rule spec)
  have absent: "\<not> begets son son" using self distinct by blast
  have act: "regenerates son child" using joint by simp
  have some: "\<not> (\<forall>p. regenerates p child \<longrightarrow> begets p son)"
  proof
    assume universal: "\<forall>p. regenerates p child \<longrightarrow> begets p son"
    have "regenerates son child \<longrightarrow> begets son son" using universal by (rule spec)
    with act absent show False by blast
  qed
  show ?thesis using joint generation absent some by simp
qed

lemma hilarys_confession_of_the_son_in_the_faith_of_adoption_excludes_reducing_his_sonship_to_membership_in_the_company_of_adopted_sons:
  fixes believer word :: "'person"
    and adopted natural :: "'person \<Rightarrow> bool"
    and confesses loves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes faith: "adopted believer \<and> confesses believer word"
    and love: "\<forall>p. adopted p \<longrightarrow> loves p word"
    and distinct: "believer \<noteq> word"
    and unique: "\<forall>p. natural p \<longrightarrow> p = word"
  shows "confesses believer word \<and> loves believer word \<and> \<not> (\<forall>p. adopted p \<longleftrightarrow> natural p)"
proof -
  have ad: "adopted believer" using faith by simp
  note human = adopted_child_is_not_the_only_begotten[where creature=believer and word=word and naturallyBorn=natural and adopted=adopted, OF ad distinct unique]
  show ?thesis using human faith love by blast
qed

lemma augustines_two_scriptural_references_for_the_spirit_of_both_leave_the_master_to_state_procession_from_both_as_his_express_reason:
  fixes father son spirit :: "'person"
    and proceedsFrom spiritOf namedByPaul :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes gospel: "proceedsFrom spirit father"
    and epistle: "namedByPaul spirit son"
    and origin: "\<forall>p q. proceedsFrom p q \<longrightarrow> spiritOf p q"
    and pauline: "\<forall>p q. namedByPaul p q \<longrightarrow> spiritOf p q"
  shows "(spiritOf spirit father \<and> spiritOf spirit son) \<and> (proceedsFrom spirit son \<longrightarrow> (\<exists>p. proceedsFrom p son \<and> spiritOf p son))"
using assms by auto

lemma the_words_holy_and_spirit_in_an_essential_predication_can_hold_together_without_assigning_the_third_persons_relative_title_to_the_trinity:
  fixes father spirit :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and holy spiritual :: "'nature \<Rightarrow> bool"
    and personalTitle :: "'person \<Rightarrow> bool"
  assumes one: "\<forall>p. nature p = deity"
    and sanctity: "holy deity"
    and spirituality: "spiritual deity"
    and personal: "\<forall>p. personalTitle p \<longrightarrow> p = spirit"
    and distinct: "father \<noteq> spirit"
  shows "(\<forall>p. holy (nature p) \<and> spiritual (nature p)) \<and> (\<exists>p. holy (nature p) \<and> spiritual (nature p) \<and> \<not> personalTitle p) \<and> \<not> (\<forall>p. holy (nature p) \<and> spiritual (nature p) \<longrightarrow> personalTitle p)"
proof -
  note both = the_shared_essential_predicates_holy_and_spirit_do_not_distribute_the_proper_personal_designation[where father=father and spirit=spirit and holy=holy and spiritual=spiritual and properTitle=personalTitle and nature=nature, OF one sanctity spirituality personal distinct]
  have bothHere: "holy (nature father) \<and> spiritual (nature father)" using both by auto
  have absent: "\<not> personalTitle father" using both by simp
  have witness: "\<exists>p. holy (nature p) \<and> spiritual (nature p) \<and> \<not> personalTitle p" by (intro exI[of _ father]) (use bothHere absent in auto)
  show ?thesis using both bothHere absent witness by blast
qed

lemma the_eternal_gift_and_an_actually_giving_donor_are_related_to_different_terms_before_and_after_a_creatures_reception:
  fixes early later :: "'time"
    and child :: "'recipient"
    and proceeds gift donor :: "'time \<Rightarrow> bool"
    and given existsAt :: "'time \<Rightarrow> 'recipient \<Rightarrow> bool"
  assumes origin: "\<forall>t. proceeds t"
    and nameByOrigin: "\<forall>t. proceeds t \<longrightarrow> gift t"
    and empty: "\<forall>p. \<not> existsAt early p"
    and receives: "\<forall>t p. given t p \<longrightarrow> existsAt t p"
    and grant: "given later child"
    and actual: "\<forall>t. donor t \<longleftrightarrow> (\<exists>p. given t p)"
  shows "(\<forall>t. gift t) \<and> donor later \<and> \<not> (\<forall>t. gift t \<longrightarrow> donor t)"
proof -
  note before = eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature[where early=early and proceeds=proceeds and gift=gift and given=given and existsAt=existsAt, OF origin nameByOrigin empty receives]
  show ?thesis using before actual grant by blast
qed

end
