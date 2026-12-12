theory Lombard_Divine_Charity_Arguments
  imports Lombard_Eternal_Birth_Arguments
begin

lemma the_two_uses_of_law_differ_in_extension:
  fixes prophetic :: "'writing"
    and oldTestament mosaic wideLaw narrowLaw :: "'writing \<Rightarrow> bool"
  assumes prophet: "oldTestament prophetic"
    and outsidePentateuch: "\<not> mosaic prophetic"
    and wide: "\<forall>w. oldTestament w \<longrightarrow> wideLaw w"
    and narrow: "\<forall>w. narrowLaw w \<longrightarrow> mosaic w"
  shows "\<exists>w. wideLaw w \<and> \<not> narrowLaw w"
  using assms by metis

lemma charity_from_god_excludes_the_father_as_this_personal_referent:
  fixes father son spirit charity :: "'person"
    and fromGod :: "'person \<Rightarrow> bool"
  assumes names: "charity = father \<or> charity = son \<or> charity = spirit"
    and origin: "fromGod charity"
    and underived: "\<not> fromGod father"
  shows "charity = son \<or> charity = spirit"
  using assms by metis

lemma johns_identification_of_the_one_gift_connects_love_and_spirit:
  fixes love spirit :: "'gift"
    and designatedAsGiftOfAbiding :: "'gift \<Rightarrow> bool"
  assumes loveReading: "designatedAsGiftOfAbiding love"
    and spiritReading: "designatedAsGiftOfAbiding spirit"
    and sameGift: "\<forall>a b. designatedAsGiftOfAbiding a \<longrightarrow> designatedAsGiftOfAbiding b \<longrightarrow> a = b"
  shows "love = spirit"
  using assms by metis

lemma son_of_his_love_excludes_an_exclusively_spiritual_referent:
  fixes son spirit referent :: "'person"
    and divineLove :: "'person \<Rightarrow> bool"
    and sonOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes colossians: "sonOf son referent"
    and description: "divineLove referent"
    and personal: "\<not> sonOf son spirit"
  shows "\<not> (\<forall>p. divineLove p \<longrightarrow> p = spirit)"
  using assms by metis

lemma the_communion_named_charity_cannot_be_denied_substantial_reality_under_the_given_predications:
  fixes god communion :: "'reality"
    and substantial :: "'reality \<Rightarrow> bool"
  assumes godIsCharity: "god = communion"
    and godIsSubstance: "substantial god"
  shows "\<not> (\<forall>x. x = communion \<longrightarrow> \<not> substantial x)"
  using assms by metis

lemma the_spirit_of_two_distinct_persons_cannot_be_restricted_to_either_one_as_his_spirit_alone:
  fixes father son spirit :: "'person"
    and spiritOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and ofAlone :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes persons: "father \<noteq> son"
    and first: "spiritOf spirit father"
    and second: "spiritOf spirit son"
    and exclusive: "\<forall>x y z. ofAlone x y \<longrightarrow> spiritOf x z \<longrightarrow> z = y"
  shows "(\<exists>x y. x \<noteq> y \<and> spiritOf spirit x \<and> spiritOf spirit y) \<and> \<not> ofAlone spirit father \<and> \<not> ofAlone spirit son"
  using assms by metis

lemma pauls_naming_of_christ_identifies_a_person_while_johns_common_divine_subject_leaves_more_than_one_personal_reading_open:
  fixes father son christ :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and charity :: "'nature \<Rightarrow> bool"
    and namedInPaul :: "'person \<Rightarrow> bool"
  assumes paul: "\<forall>x. namedInPaul x \<longleftrightarrow> x = christ"
    and confession: "christ = son"
    and persons: "father \<noteq> son"
    and shared: "nature father = nature son"
    and essential: "charity (nature son)"
  shows "(namedInPaul son \<and> \<not> namedInPaul father) \<and> (charity (nature father) \<and> charity (nature son)) \<and> \<not> (\<forall>x y. charity (nature x) \<longrightarrow> charity (nature y) \<longrightarrow> x = y)"
  using assms by metis

lemma the_relative_names_in_the_psalms_address_distinguish_the_two_lovers_without_dividing_their_divine_power:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and power :: "'nature \<Rightarrow> 'power"
    and begottenOf addresses :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes birth: "begottenOf son father"
    and irreflexive: "\<forall>x. \<not> begottenOf x x"
    and vocative: "addresses son father"
    and oneNature: "nature son = nature father"
  shows "(addresses son father \<and> son \<noteq> father \<and> power (nature son) = power (nature father)) \<and> \<not> (\<forall>x y. addresses x y \<longrightarrow> x \<noteq> y \<longrightarrow> power (nature x) \<noteq> power (nature y))"
  using assms by metis

lemma the_two_lovers_can_both_be_charity_in_substance_while_personal_communion_is_distinguished_from_either_lover:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and charity :: "'nature \<Rightarrow> bool"
    and personalCommunion :: "'person \<Rightarrow> bool"
  assumes oneFather: "nature father = nature spirit"
    and oneSon: "nature son = nature spirit"
    and essential: "charity (nature spirit)"
    and personal: "personalCommunion spirit"
    and fatherDistinct: "father \<noteq> spirit"
    and sonDistinct: "son \<noteq> spirit"
    and proper: "\<forall>p. personalCommunion p \<longrightarrow> p = spirit"
  shows "(charity (nature father) \<and> charity (nature son) \<and> charity (nature spirit)) \<and> (personalCommunion spirit \<and> \<not> personalCommunion father \<and> \<not> personalCommunion son) \<and> \<not> (\<forall>p. charity (nature p) \<longrightarrow> personalCommunion p)"
proof -
 note paternal = charity_is_common_and_also_a_personal_name[where father=father and spirit=spirit and nature=nature and charity=charity and properLove=personalCommunion, OF oneFather essential personal fatherDistinct proper]
 note filial = charity_is_common_and_also_a_personal_name[where father=son and spirit=spirit and nature=nature and charity=charity and properLove=personalCommunion, OF oneSon essential personal sonDistinct proper]
 show ?thesis using paternal filial by blast
qed

lemma wisdom_and_charity_can_be_each_one_essential_reality_for_the_three_while_their_proper_personal_names_differ:
  fixes father son spirit :: "'person"
    and wisdom charity :: "'person \<Rightarrow> 'nature"
    and word bond :: "'person \<Rightarrow> bool"
  assumes one: "\<forall>p. wisdom p = wisdom father \<and> charity p = charity father"
    and personal: "word son \<and> bond spirit"
    and onlyWord: "\<forall>p. word p \<longrightarrow> p = son"
    and onlyBond: "\<forall>p. bond p \<longrightarrow> p = spirit"
    and distinct: "son \<noteq> spirit"
  shows "(wisdom son = wisdom spirit \<and> charity son = charity spirit) \<and> (word son \<and> \<not> bond son) \<and> (bond spirit \<and> \<not> word spirit)"
proof -
 note s = one[rule_format, of son]
 note h = one[rule_format, of spirit]
 have notSon: "\<not> bond son" using onlyBond[rule_format, of son] distinct by blast
 have notSpirit: "\<not> word spirit" using onlyWord[rule_format, of spirit] distinct by auto
 show ?thesis using s h notSon notSpirit personal by auto
qed

lemma the_apostles_prophet_and_the_lords_psalm_are_witnesses_to_the_broader_sense_of_law:
  fixes isaiah psalm :: "'writing"
    and old mosaic wideLaw narrowLaw broadProphets narrowProphets :: "'writing \<Rightarrow> bool"
  assumes witnesses: "old isaiah \<and> old psalm"
    and outside: "\<not> mosaic isaiah \<and> \<not> mosaic psalm"
    and wide: "\<forall>w. old w \<longrightarrow> wideLaw w"
    and narrow: "\<forall>w. narrowLaw w \<longrightarrow> mosaic w"
    and lists: "broadProphets psalm \<and> \<not> narrowProphets psalm"
  shows "(wideLaw isaiah \<and> \<not> narrowLaw isaiah) \<and> (wideLaw psalm \<and> \<not> narrowLaw psalm) \<and> (\<exists>w. broadProphets w \<and> \<not> narrowProphets w) \<and> (\<exists>w. wideLaw w \<and> \<not> narrowLaw w)"
proof -
 note general = the_two_uses_of_law_differ_in_extension[where prophetic=isaiah and oldTestament=old and mosaic=mosaic and wideLaw=wideLaw and narrowLaw=narrowLaw, OF witnesses[THEN conjunct1] outside[THEN conjunct1] wide narrow]
 show ?thesis using general witnesses outside wide narrow lists by blast
qed

lemma the_command_to_love_in_response_to_being_loved_does_not_make_the_recipients_the_prior_donors_of_divine_love:
  fixes god first second :: "'person"
    and firstLoves shouldLove :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes gift: "firstLoves god first \<and> firstLoves god second"
    and response: "\<forall>a b. firstLoves god a \<longrightarrow> firstLoves god b \<longrightarrow> shouldLove a b"
    and priority: "\<not> firstLoves first god"
  shows "(shouldLove first second \<and> shouldLove second first) \<and> \<not> (\<forall>a b. firstLoves a b \<longrightarrow> firstLoves b a)"
using assms by auto

lemma the_first_two_johannine_predications_do_not_choose_between_the_two_from_god_but_the_identified_gift_does:
  fixes father son spirit love :: "'person"
    and origin givenForAbiding :: "'person \<Rightarrow> bool"
  assumes candidates: "love = father \<or> love = son \<or> love = spirit"
    and source: "origin love"
    and underived: "\<not> origin father"
    and firstGift: "givenForAbiding love"
    and secondGift: "givenForAbiding spirit"
    and unity: "\<forall>x y. givenForAbiding x \<longrightarrow> givenForAbiding y \<longrightarrow> x = y"
    and different: "son \<noteq> spirit"
  shows "(love = son \<or> love = spirit) \<and> love = spirit \<and> love \<noteq> son"
proof -
 note firstStep = charity_from_god_excludes_the_father_as_this_personal_referent[where father=father and son=son and spirit=spirit and charity=love and fromGod=origin, OF candidates source underived]
 note secondStep = johns_identification_of_the_one_gift_connects_love_and_spirit[where love=love and spirit=spirit and designatedAsGiftOfAbiding=givenForAbiding, OF firstGift secondGift unity]
 show ?thesis using firstStep secondStep different by auto
qed

lemma mutual_divine_love_is_determined_without_yet_deciding_the_identity_of_the_humans_principle_of_loving:
  fixes spirit created :: "'love"
    and mutual :: "'love"
    and humanA humanB :: "'love"
  assumes inside: "mutual = spirit"
    and different: "created \<noteq> spirit"
    and first: "humanA = spirit"
    and second: "humanB = created"
  shows "(mutual = spirit \<and> humanA = mutual) \<and> (mutual = spirit \<and> humanB \<noteq> mutual) \<and> humanA \<noteq> humanB"
using assms by auto

lemma mutual_love_in_the_one_divine_nature_excludes_dependence_on_a_superior_donor_for_that_unity:
  fixes father son :: "'person"
    and love :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and essential borrowed :: "'person \<Rightarrow> bool"
    and givesFromAbove :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes mutual: "love father son \<and> love son father"
    and own: "essential father \<and> essential son"
    and opposition: "\<forall>p. essential p \<longrightarrow> \<not> borrowed p"
    and dependency: "\<forall>donor p. givesFromAbove donor p \<longrightarrow> borrowed p"
  shows "(love father son \<and> love son father) \<and> \<not> (\<exists>donor. givesFromAbove donor father \<or> givesFromAbove donor son)"
using assms by auto

lemma another_name_for_the_one_communion_does_not_add_a_fourth_person_to_the_two_lovers_and_their_love:
  fixes father son spirit :: "'person"
    and friendship charity :: "'title"
    and refers :: "'title \<Rightarrow> 'person"
    and counts :: "'person \<Rightarrow> bool"
  assumes descriptions: "refers friendship = spirit \<and> refers charity = spirit"
    and given: "counts father \<and> counts son \<and> counts spirit"
    and scope: "\<forall>p. counts p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
  shows "(counts (refers friendship) \<and> refers friendship = refers charity) \<and> \<not> (\<exists>p. counts p \<and> p \<noteq> father \<and> p \<noteq> son \<and> p \<noteq> refers charity)"
using assms by auto

lemma the_personal_title_holy_spirit_cannot_be_distributed_merely_from_the_common_predications_spirit_and_holy:
  fixes father son spirit :: "'person"
    and spiritual holy named :: "'person \<Rightarrow> bool"
  assumes common: "spiritual father \<and> holy father \<and> spiritual son \<and> holy son"
    and designation: "named spirit"
    and proper: "\<forall>p. named p \<longrightarrow> p = spirit"
    and different: "father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(\<not> named father \<and> \<not> named son \<and> named spirit) \<and> \<not> (\<forall>p. spiritual p \<longrightarrow> holy p \<longrightarrow> named p)"
proof -
 have nf: "\<not> named father" using proper[rule_format, of father] different by blast
 have ns: "\<not> named son" using proper[rule_format, of son] different by blast
 have prevent: "\<not> (\<forall>p. spiritual p \<longrightarrow> holy p \<longrightarrow> named p)" using nf common by blast
 show ?thesis using nf ns prevent designation by blast
qed

lemma the_fathers_essential_charity_in_colossians_is_consistent_with_naming_the_spirit_personally_and_excludes_the_spirits_paternity:
  fixes father son spirit :: "'person"
    and love nature :: "'person \<Rightarrow> 'reality"
    and fromReality :: "'person \<Rightarrow> 'reality \<Rightarrow> bool"
    and divineLove :: "'person \<Rightarrow> bool"
    and sonOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes simple: "love father = nature father"
    and source: "fromReality son (love father)"
    and paternity: "sonOf son father"
    and charity: "divineLove father"
    and noBirth: "\<not> sonOf son spirit"
  shows "fromReality son (nature father) \<and> \<not> (\<forall>p. divineLove p \<longrightarrow> p = spirit) \<and> father \<noteq> spirit"
proof -
 note reality = simplicity_allows_the_fathers_charity_and_substance_to_supply_the_same_essential_description_in_colossians[where father=father and son=son and love=love and nature=nature and fromReality=fromReality, OF simple source]
 note many = son_of_his_love_excludes_an_exclusively_spiritual_referent[where son=son and spirit=spirit and referent=father and divineLove=divineLove and sonOf=sonOf, OF paternity charity noBirth]
 show ?thesis using reality many noBirth paternity by auto
qed

end
