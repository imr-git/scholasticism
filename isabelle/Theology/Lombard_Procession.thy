theory Lombard_Procession
  imports Lombard_Generation
begin

lemma spirit_of_two_distinct_persons:
  fixes father son spirit :: "'person"
    and spiritOf proceedsFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes fatherTitle: "spiritOf spirit father"
    and sonTitle: "spiritOf spirit son"
    and originReading: "\<forall>p q. spiritOf p q \<longrightarrow> proceedsFrom p q"
    and personal: "father \<noteq> son"
  shows "\<exists>x y. x \<noteq> y \<and> proceedsFrom spirit x \<and> proceedsFrom spirit y"
  using assms by metis

lemma no_interval_between_spirations:
  fixes born fatherSpirates sonSpirates :: "'time \<Rightarrow> bool"
  assumes coeternal: "\<forall>t. born t"
    and communicated: "\<forall>t. born t \<longrightarrow> fatherSpirates t \<longrightarrow> sonSpirates t"
  shows "\<not> (\<exists>t. fatherSpirates t \<and> \<not> sonSpirates t)"
  using assms by metis

lemma one_entire_terminus_of_procession:
  fixes fromFather fromSon whole :: "'spirit"
    and possesses :: "'spirit \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes first: "fromFather = whole"
    and second: "fromSon = whole"
  shows "\<forall>a. possesses fromFather a \<longleftrightarrow> possesses fromSon a"
  using assms by metis

lemma unbegotten_has_two_readings:
  fixes father son spirit :: "'person"
    and begotten :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes onlySon: "\<forall>p. begotten p \<longrightarrow> p = son"
    and distinct: "spirit \<noteq> son"
    and procession: "fromPerson spirit father"
  shows "\<not> begotten spirit \<and> \<not> (\<forall>p. \<not> fromPerson spirit p)"
  using assms by metis

lemma minister_petitions_for_the_personal_gift:
  fixes minister recipient :: "'agent"
    and receivesSpirit divine :: "'agent \<Rightarrow> bool"
    and petitions bestows :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes prayer: "petitions minister recipient"
    and gift: "receivesSpirit recipient"
    and authority: "\<forall>p q. bestows p q \<longrightarrow> divine p"
    and humanMinister: "\<not> divine minister"
  shows "\<exists>p. petitions minister p \<and> receivesSpirit p \<and> \<not> bestows minister p"
  using assms by metis

lemma son_cooperates_in_his_own_mission:
  fixes son :: "'person"
    and mission :: "'work"
    and divine :: "'person \<Rightarrow> bool"
    and externalWork :: "'work \<Rightarrow> bool"
    and acts :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes deity: "divine son"
    and manifestation: "externalWork mission"
    and common: "\<forall>p w. divine p \<longrightarrow> externalWork w \<longrightarrow> acts p w"
    and origin: "\<forall>p. \<not> begets p p"
  shows "acts son mission \<and> \<not> begets son son"
  using assms by metis

lemma repeated_mission_and_unique_incarnation:
  fixes nativity later :: "'time"
    and incarnate knownInwardly sent :: "'time \<Rightarrow> bool"
  assumes uniqueBirth: "\<forall>t. incarnate t \<longrightarrow> t = nativity"
    and laterTime: "later \<noteq> nativity"
    and discovery: "knownInwardly later"
    and interior: "\<forall>t. knownInwardly t \<longrightarrow> sent t"
  shows "\<exists>t. sent t \<and> \<not> incarnate t"
  using assms by metis

lemma visible_spirit_sign_need_not_be_assumed:
  fixes dove humanity :: "'form"
    and appears assumed permanent :: "'form \<Rightarrow> bool"
  assumes visibleSign: "appears dove"
    and passes: "\<not> permanent dove"
    and union: "\<forall>f. assumed f \<longrightarrow> permanent f"
    and incarnation: "assumed humanity"
  shows "(\<exists>f. appears f \<and> \<not> assumed f) \<and> permanent humanity"
  using assms by metis

lemma comparison_in_two_natures:
  fixes humanity deity :: "'nature"
    and less :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes createdMeasure: "less humanity deity"
    and strict: "\<forall>n. \<not> less n n"
  shows "humanity \<noteq> deity \<and> \<not> less deity deity"
  using assms by metis

lemma same_charity_unequally_received:
  fixes first second :: "'recipient"
    and spirit :: "'gift"
    and gift :: "'recipient \<Rightarrow> 'gift"
    and measure :: "'recipient \<Rightarrow> 'measure"
  assumes oneGift: "\<forall>p. gift p = spirit"
    and participation: "measure first \<noteq> measure second"
  shows "gift first = gift second \<and> \<not> (\<forall>x y. gift x = gift y \<longrightarrow> measure x = measure y)"
  using assms by metis

lemma gift_can_precede_any_recipient:
  fixes early :: "'time"
    and gift :: "'time \<Rightarrow> bool"
    and given existsAt :: "'time \<Rightarrow> 'recipient \<Rightarrow> bool"
  assumes eternal: "\<forall>t. gift t"
    and noRecipient: "\<forall>p. \<not> existsAt early p"
    and actualGiving: "\<forall>t p. given t p \<longrightarrow> existsAt t p"
  shows "\<exists>t. gift t \<and> (\<forall>p. \<not> given t p)"
  using assms by metis

lemma beneficiary_is_not_the_begetter:
  fixes father recipient son :: "'person"
    and givenTo sonOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes bestowed: "givenTo son recipient"
    and distinct: "recipient \<noteq> father"
    and onlyFather: "\<forall>p. sonOf son p \<longrightarrow> p = father"
  shows "givenTo son recipient \<and> \<not> sonOf son recipient"
  using assms by metis

end
