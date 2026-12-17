theory Aquinas_UnrequitedGivingAndTheFirstGift
  imports Aquinas_TheGiftTheGiverAndTheCapacityToReceive Lombard_Eternal_Gift_Arguments
begin

lemma isaiahs_given_son_shows_why_being_bestowable_cannot_single_out_the_spirit:
  fixes son spirit :: "'person"
    and bestowable begotten :: "'person \<Rightarrow> bool"
  assumes "bestowable son \<and> begotten son"
    "bestowable spirit \<and> \<not> begotten spirit"
  shows "(\<exists> p. bestowable p \<and> begotten p) \<and> \<not> (\<forall> p. bestowable p \<longrightarrow> begotten p)"
  using being_bestowable_does_not_distinguish_the_personal_modes_of_origin[where son=son and spirit=spirit and bestowable=bestowable and begotten=begotten, OF assms] by blast

lemma a_denial_of_any_property_signified_by_gift_would_exclude_it_as_a_proper_title:
  fixes gift :: "'kind"
    and proper :: "'kind \<Rightarrow> bool"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. proper t \<longrightarrow> (\<exists> p. signifies t p)"
    "\<forall> p. \<not> signifies gift p"
  shows "\<not> proper gift"
  using assms by blast

lemma different_uses_of_the_genitive_would_count_against_identifying_two_titles_only_if_all_possessives_transferred:
  fixes spirit gift :: "'kind"
    and human :: "'person"
    and ofPerson :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "ofPerson spirit human"
    "\<not> ofPerson gift human"
  shows "\<not> (\<forall> p. ofPerson spirit p \<longrightarrow> ofPerson gift p)"
  using assms by blast

lemma augustines_first_parallel_identifies_the_gift_with_paternal_origin_while_mission_adds_its_becoming_known:
  fixes before later :: "'kind"
    and origin known gift sent :: "'kind \<Rightarrow> bool"
  assumes "origin before \<and> origin later"
    "\<forall> t. origin t \<longrightarrow> gift t"
    "\<forall> t. sent t \<longleftrightarrow> known t"
    "\<not> known before \<and> known later"
  shows "(gift before \<and> \<not> sent before) \<and> (gift later \<and> sent later)"
  using assms by blast

lemma the_sign_of_christ_breathing_adds_the_sons_origin_to_the_fathers_explicit_mention_in_augustines_gift_sentence:
  fixes father son spirit :: "'person"
    and breath :: "'kind"
    and signifies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and bodily :: "'kind \<Rightarrow> bool"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromSource spirit father"
    "bodily breath \<and> signifies breath son"
    "\<forall> g p. bodily g \<longrightarrow> signifies g p \<longrightarrow> fromSource spirit p"
    "father \<noteq> son"
  shows "(fromSource spirit father \<and> fromSource spirit son) \<and> (\<exists> x y. x \<noteq> y \<and> fromSource spirit x \<and> fromSource spirit y)"
  using assms by metis

lemma aristotles_nonreturnable_giving_is_an_instance_of_giving_and_supports_two_correlates:
  fixes act :: "'kind"
    and gives seeksReturn repaid gift :: "'kind \<Rightarrow> bool"
  assumes "gives act"
    "\<not> seeksReturn act"
    "repaid act"
    "\<forall> x. gift x \<longleftrightarrow> gives x \<and> \<not> seeksReturn x"
  shows "(gift act \<and> repaid act) \<and> \<not> (\<forall> a. gift a \<longrightarrow> \<not> repaid a)"
  using assms by blast

lemma goodwill_towards_the_recipient_supplies_the_reason_for_every_gratuitous_benefit_given_to_him:
  fixes first second :: "'kind"
    and recipient :: "'person"
    and freeGift willedFor :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and loves :: "'person \<Rightarrow> bool"
  assumes "freeGift first recipient \<and> freeGift second recipient"
    "\<forall> g r. freeGift g r \<longrightarrow> willedFor g r"
    "\<forall> g r. willedFor g r \<longrightarrow> loves r"
  shows "loves recipient \<and> (\<forall> g r. freeGift g r \<longrightarrow> loves r) \<and> willedFor second recipient"
  using assms by blast

lemma different_particular_graces_can_be_distributed_to_different_members_by_one_common_personal_gift:
  fixes first second :: "'person"
    and spirit :: "'kind"
    and common allotted :: "'person \<Rightarrow> 'kind"
  assumes "common first = spirit"
    "common second = spirit"
    "allotted first \<noteq> allotted second"
  shows "(\<exists> p q. common p = common q \<and> allotted p \<noteq> allotted q) \<and> \<not> (\<forall> p q. common p = common q \<longrightarrow> allotted p = allotted q)"
  using a_shared_personal_gift_need_not_make_individual_allotments_equal[where first=first and second=second and common=spirit and personalGift=common and allotment=allotted, OF assms] by blast

lemma the_person_proceeding_as_love_has_the_ratio_of_first_gift_which_later_benefits_presuppose:
  fixes spirit son recipient :: "'person"
    and first second :: "'kind"
    and freeGift willedFor :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and loves asLove firstGift given :: "'person \<Rightarrow> bool"
  assumes "freeGift first recipient \<and> freeGift second recipient"
    "\<forall> g r. freeGift g r \<longrightarrow> willedFor g r"
    "\<forall> g r. willedFor g r \<longrightarrow> loves r"
    "asLove spirit"
    "given son \<and> \<not> asLove son"
    "\<forall> p. firstGift p \<longleftrightarrow> (asLove p \<and> (\<forall> g r. freeGift g r \<longrightarrow> loves r))"
  shows "(firstGift spirit \<and> loves recipient) \<and> \<not> firstGift son \<and> \<not> (\<forall> p. given p \<longrightarrow> firstGift p)"
  using goodwill_towards_the_recipient_supplies_the_reason_for_every_gratuitous_benefit_given_to_him[where first=first and second=second and recipient=recipient and freeGift=freeGift and willedFor=willedFor and loves=loves, OF assms(1-3)] assms(4-6) by blast

lemma the_son_can_be_given_through_the_fathers_love_while_only_the_spirit_proceeds_as_love:
  fixes son spirit :: "'person"
    and given throughLove asLove :: "'person \<Rightarrow> bool"
  assumes "given son \<and> throughLove son"
    "asLove spirit \<and> \<not> asLove son"
    "given spirit"
  shows "(given son \<and> given spirit) \<and> \<not> (\<forall> p. given p \<longrightarrow> throughLove p \<longrightarrow> asLove p)"
  using assms by blast

lemma the_relation_of_the_gift_to_its_source_can_identify_a_personal_property_even_before_any_human_reception:
  fixes prior :: "'kind"
    and proceeds gift :: "'kind \<Rightarrow> bool"
    and given existsAt :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> t. proceeds t"
    "\<forall> t. proceeds t \<longrightarrow> gift t"
    "\<forall> p. \<not> existsAt prior p"
    "\<forall> t p. given t p \<longrightarrow> existsAt t p"
  shows "(proceeds prior \<and> gift prior) \<and> \<not> (\<forall> t. gift t \<longrightarrow> (\<exists> p. given t p))"
  using an_eternal_fitness_to_be_given_can_precede_every_temporal_act_of_reception[where prior=prior and proceeds=proceeds and gift=gift and given=given and existsAt=existsAt, OF assms] assms(1) by blast

lemma after_bestowal_the_same_gift_can_be_the_recipients_while_its_origin_still_belongs_to_the_donor:
  fixes prior later :: "'kind"
    and human :: "'person"
    and fit :: "'kind \<Rightarrow> bool"
    and received :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and humanSource :: "'person \<Rightarrow> bool"
  assumes "fit prior \<and> fit later"
    "\<not> received prior human \<and> received later human"
    "\<not> humanSource human"
  shows "(fit prior \<and> \<not> received prior human) \<and> (fit later \<and> received later human) \<and> \<not> (\<forall> t p. received t p \<longrightarrow> humanSource p)"
  using assms by blast

lemma the_spirits_personal_origin_is_not_identified_with_the_bodily_sign_or_multiplied_by_two_givings:
  fixes father son :: "'person"
    and easter pentecost spirit breath :: "'kind"
    and gift :: "bool"
    and fromSource :: "'person \<Rightarrow> bool"
    and makes means :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and givenAt :: "'kind \<Rightarrow> 'kind"
    and bodily :: "'kind \<Rightarrow> bool"
  assumes "gift"
    "gift \<longrightarrow> fromSource father"
    "makes son breath"
    "means son breath"
    "\<forall> p s. makes p s \<longrightarrow> means p s \<longrightarrow> fromSource p"
    "son \<noteq> father"
    "easter \<noteq> pentecost"
    "givenAt easter = spirit"
    "givenAt pentecost = spirit"
    "bodily breath"
    "\<not> bodily spirit"
  shows "(fromSource father \<and> fromSource son) \<and> breath \<noteq> givenAt easter \<and> (\<exists> a b. a \<noteq> b \<and> givenAt a = givenAt b) \<and> \<not> (\<forall> p. fromSource p \<longrightarrow> p = father)"
  using the_fathers_procession_clause_and_the_sons_breathing_supply_distinct_premises_for_the_two_source_names_in_the_gift_formula[where father=father and son=son and breathSign=breath and personalGift=gift and fromSource=fromSource and makes=makes and signifies=means] two_occasions_of_giving_the_same_spirit_do_not_make_the_physical_breath_the_personal_gift[where easter=easter and pentecost=pentecost and spirit=spirit and bodilyBreath=breath and givenAt=givenAt and bodily=bodily] assms by blast

end
