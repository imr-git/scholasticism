theory Lombard_Wisdom_And_Connected_Virtues_Arguments
  imports Lombard_Cardinal_Virtues_And_Fear_Arguments
begin

lemma two_accounts_of_one_christ_support_wisdom_and_knowledge_in_distinct_respects:
  fixes christ :: "'person"
    and divine human :: "'respect"
    and eternal temporal wisdom knowledge :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes god: "eternal christ divine"
    and man: "temporal christ human"
    and contemplation: "\<forall>p r. eternal p r \<longrightarrow> wisdom p r"
    and history: "\<forall>p r. temporal p r \<longrightarrow> knowledge p r"
    and different: "divine \<noteq> human"
  shows "(wisdom christ divine \<and> knowledge christ human) \<and> divine \<noteq> human"
  using assms by metis

lemma a_common_divine_source_does_not_identify_a_natural_capacity_with_an_infused_gift:
  fixes capacity gift :: "'endowment"
    and fromGod alreadyPresent :: "'endowment \<Rightarrow> bool"
  assumes creation: "fromGod capacity \<and> alreadyPresent capacity"
    and grace: "fromGod gift \<and> \<not> alreadyPresent gift"
  shows "(fromGod capacity \<and> fromGod gift) \<and> capacity \<noteq> gift"
  using assms by metis

lemma charity_as_a_necessary_and_fruitful_root_connects_the_virtues:
  fixes has :: "'person \<Rightarrow> 'virtue \<Rightarrow> bool"
    and charity :: "'person \<Rightarrow> bool"
  assumes necessary: "\<forall>p v. has p v \<longrightarrow> charity p"
    and fruitful: "\<forall>p. charity p \<longrightarrow> (\<forall>v. has p v)"
  shows "\<forall>p v w. has p v \<longrightarrow> has p w"
  using assms by metis

lemma the_reference_of_moral_and_figural_laws_to_charity_survives_cessation_of_a_figure:
  fixes figure :: "'rule"
    and charity :: "'end"
    and referred :: "'rule \<Rightarrow> 'command \<Rightarrow> bool"
    and ordered :: "'command \<Rightarrow> 'end \<Rightarrow> bool"
    and observed :: "'rule \<Rightarrow> bool"
  assumes middle: "\<exists>c. referred figure c"
    and synthesis: "\<forall>c. ordered c charity"
    and fulfilled: "\<not> observed figure"
  shows "(\<exists>c. referred figure c \<and> ordered c charity) \<and> \<not> observed figure"
  using assms by metis

lemma human_participation_in_divine_wisdom_is_distinct_from_gods_own_wisdom:
  fixes mind god :: "'subject"
    and wiseByParticipation wise :: "'subject \<Rightarrow> bool"
  assumes enlightened: "wiseByParticipation mind"
    and divine: "wise god"
    and underived: "\<not> wiseByParticipation god"
  shows "mind \<noteq> god \<and> \<not> (\<forall>p. wise p \<longrightarrow> wiseByParticipation p)"
  using assms by metis

lemma a_common_violation_of_charity_does_not_make_every_fault_equally_grave:
  fixes lighter graver :: "'act"
    and opposesCharity :: "'act \<Rightarrow> bool"
    and gravity :: "'act \<Rightarrow> nat"
  assumes common: "opposesCharity lighter \<and> opposesCharity graver"
    and unequal: "gravity lighter < gravity graver"
  shows "\<not> (\<forall>x y. opposesCharity x \<longrightarrow> opposesCharity y \<longrightarrow> gravity x = gravity y)"
  using common unequal by (metis less_irrefl)

lemma unequal_measures_of_other_virtues_are_compatible_with_charitys_exceeding_them_all:
  fixes charity patience humility :: "'virtue"
    and measure :: "'virtue \<Rightarrow> nat"
  assumes unequal: "measure humility < measure patience"
    and priority: "\<forall>v. measure v \<le> measure charity"
  shows "measure humility < measure charity \<and> measure patience \<le> measure charity \<and> \<not> (\<forall>x y. measure x = measure y)"
  using unequal priority by (metis less_le_trans less_irrefl)

lemma a_believer_may_know_what_to_believe_without_mastering_its_explanation_and_defense:
  fixes believer :: "'person"
    and strongFaith discerns teachingScience canInstruct canDefend :: "'person \<Rightarrow> bool"
  assumes faith: "strongFaith believer"
    and discernment: "discerns believer"
    and distribution: "\<not> teachingScience believer"
    and expertise: "\<forall>p. teachingScience p \<longleftrightarrow> canInstruct p \<and> canDefend p"
  shows "(strongFaith believer \<and> discerns believer \<and> \<not> (canInstruct believer \<and> canDefend believer)) \<and> \<not> (\<forall>p. strongFaith p \<and> discerns p \<longrightarrow> teachingScience p)"
  using assms by blast

lemma knowledge_of_human_things_in_general_extends_beyond_the_knowledge_which_serves_faith:
  fixes curiosity instruction :: "'subject"
    and human knowable nourishesFaith servesFaith specialized :: "'subject \<Rightarrow> bool"
  assumes idle: "human curiosity \<and> knowable curiosity"
    and irrelevant: "\<not> servesFaith curiosity"
    and teaching: "human instruction \<and> nourishesFaith instruction"
    and benefit: "\<forall>x. nourishesFaith x \<longrightarrow> servesFaith x"
    and restricted: "\<forall>x. specialized x \<longleftrightarrow> human x \<and> servesFaith x"
  shows "(human curiosity \<and> knowable curiosity \<and> \<not> specialized curiosity) \<and> specialized instruction \<and> \<not> (\<forall>x. human x \<and> knowable x \<longrightarrow> specialized x)"
  using assms by blast

lemma jobs_two_clauses_assign_divine_worship_and_prudent_temporal_conduct_to_distinct_gifts:
  fixes worship prudence :: "'act"
    and contemplatesImmutable avoidsEvil temporal affairOfWisdom affairOfKnowledge :: "'act \<Rightarrow> bool"
  assumes adoration: "contemplatesImmutable worship"
    and conduct: "avoidsEvil prudence \<and> temporal prudence"
    and first: "\<forall>x. contemplatesImmutable x \<longrightarrow> affairOfWisdom x"
    and second: "\<forall>x. avoidsEvil x \<and> temporal x \<longrightarrow> affairOfKnowledge x"
    and temporalCase: "\<not> contemplatesImmutable prudence"
  shows "(affairOfWisdom worship \<and> affairOfKnowledge prudence) \<and> worship \<noteq> prudence \<and> \<not> (\<forall>x. affairOfKnowledge x \<longrightarrow> contemplatesImmutable x)"
  using assms by metis

lemma pauls_partial_knowledge_of_the_eternal_can_be_knowledge_in_general_without_being_the_distinct_gift_concerning_temporal_things:
  fixes contemplation conduct :: "'act"
    and eternal practical broadKnowledge specialKnowledge wisdom :: "'act \<Rightarrow> bool"
  assumes sight: "eternal contemplation"
    and action: "practical conduct"
    and separate: "\<not> practical contemplation"
    and common: "\<forall>x. eternal x \<longrightarrow> broadKnowledge x"
    and contemplative: "\<forall>x. eternal x \<longrightarrow> wisdom x"
    and proper: "\<forall>x. specialKnowledge x \<longleftrightarrow> practical x"
  shows "(broadKnowledge contemplation \<and> wisdom contemplation \<and> \<not> specialKnowledge contemplation) \<and> specialKnowledge conduct \<and> \<not> (\<forall>x. broadKnowledge x \<longrightarrow> specialKnowledge x)"
  using assms by blast

lemma the_incarnate_word_is_one_subject_of_temporal_grace_and_eternal_truth_and_so_of_knowledge_and_wisdom:
  fixes christ :: "'person"
    and divine human :: "'respect"
    and eternal temporal wisdom knowledge graciousWorks eternalTruth :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes god: "eternal christ divine"
    and man: "temporal christ human"
    and contemplation: "\<forall>p r. eternal p r \<longrightarrow> wisdom p r"
    and history: "\<forall>p r. temporal p r \<longrightarrow> knowledge p r"
    and distinct: "divine \<noteq> human"
    and grace: "graciousWorks christ human"
    and truth: "eternalTruth christ divine"
  shows "(knowledge christ human \<and> graciousWorks christ human) \<and> (wisdom christ divine \<and> eternalTruth christ divine) \<and> human \<noteq> divine"
proof -
 have basis: "(wisdom christ divine \<and> knowledge christ human) \<and> divine \<noteq> human"
   by (rule two_accounts_of_one_christ_support_wisdom_and_knowledge_in_distinct_respects[where christ=christ and divine=divine and human=human and eternal=eternal and temporal=temporal and wisdom=wisdom and knowledge=knowledge, OF god man contemplation history distinct])
 show ?thesis using basis grace truth by blast
qed

lemma grasping_an_invisible_creature_and_delighting_in_eternal_truth_distinguish_understanding_from_wisdom:
  fixes creator angel :: "'object"
    and invisible eternal understood contemplatedByWisdom delightedIn :: "'object \<Rightarrow> bool"
  assumes spirit: "invisible angel"
    and creature: "\<not> eternal angel"
    and intellect: "\<forall>x. invisible x \<longrightarrow> understood x"
    and wisdom: "\<forall>x. contemplatedByWisdom x \<longrightarrow> eternal x"
    and contemplation: "contemplatedByWisdom creator"
    and grasp: "\<forall>x. contemplatedByWisdom x \<longrightarrow> understood x"
    and delight: "\<forall>x. contemplatedByWisdom x \<longrightarrow> delightedIn x"
  shows "(understood creator \<and> delightedIn creator) \<and> (\<exists>x. understood x \<and> \<not> contemplatedByWisdom x) \<and> \<not> (\<forall>x. understood x \<longrightarrow> contemplatedByWisdom x)"
proof -
 have wider: "\<exists>x. understood x \<and> \<not> contemplatedByWisdom x"
   by (rule understanding_extends_to_a_created_spirit[where angel=angel and invisibleSpirit=invisible and eternal=eternal and understood=understood and contemplatedByWisdom=contemplatedByWisdom, OF spirit creature intellect wisdom])
 show ?thesis using wider grasp delight contemplation by blast
qed

lemma a_minds_power_to_participate_does_not_by_itself_make_the_mind_wise_through_participation:
  fixes worshipper neglectful :: "'mind"
    and capable worships participates wiseByParticipation :: "'mind \<Rightarrow> bool"
  assumes capacity: "capable worshipper \<and> capable neglectful"
    and worship: "worships worshipper"
    and communion: "\<forall>m. capable m \<longrightarrow> worships m \<longrightarrow> participates m"
    and illumination: "\<forall>m. wiseByParticipation m \<longleftrightarrow> participates m"
    and neglect: "\<not> participates neglectful"
  shows "(capable worshipper \<and> wiseByParticipation worshipper) \<and> (capable neglectful \<and> \<not> wiseByParticipation neglectful) \<and> \<not> (\<forall>m. capable m \<longrightarrow> wiseByParticipation m)"
  using assms by blast

lemma equal_moral_fortitude_requires_equal_prudence_when_the_quality_of_courage_depends_on_its_prudence:
  fixes first second :: "'person"
    and prudence prudentCourage fortitude :: "'person \<Rightarrow> nat"
  assumes equal: "fortitude first = fortitude second"
    and informs: "\<forall>p q. prudence p < prudence q \<longrightarrow> prudentCourage p < prudentCourage q"
    and moral: "\<forall>p q. prudentCourage p < prudentCourage q \<longrightarrow> fortitude p < fortitude q"
  shows "prudence first = prudence second \<and> \<not> (prudence first < prudence second \<or> prudence second < prudence first)"
proof -
 have excluded: "\<And>p q. fortitude p = fortitude q \<Longrightarrow> \<not> prudence p < prudence q"
  using informs moral by (metis less_irrefl)
 show ?thesis using equal excluded[of first second] excluded[of second first] by linarith
qed

lemma the_connection_of_the_virtues_yields_copossession_without_fixing_their_relative_prominence:
  fixes first second :: "'virtue"
    and has :: "'virtue \<Rightarrow> bool"
    and prominence :: "'virtue \<Rightarrow> nat"
  assumes one: "has first"
    and connection: "\<forall>v. \<not> has v \<longrightarrow> (\<forall>w. \<not> has w)"
    and more: "prominence second < prominence first"
  shows "(\<forall>v. has v) \<and> (has second \<and> \<not> (\<forall>v w. has v \<longrightarrow> has w \<longrightarrow> prominence v = prominence w))"
  using assms by (metis less_irrefl)

lemma augustines_faithful_spouse_can_possess_conjugal_chastity_while_still_needing_remission:
  fixes spouse :: "'person"
    and chastity :: "'virtue"
    and has :: "'person \<Rightarrow> 'virtue \<Rightarrow> bool"
    and faithful sins hasVice :: "'person \<Rightarrow> bool"
  assumes vocation: "faithful spouse"
    and fidelity: "\<forall>p. faithful p \<longrightarrow> has p chastity"
    and confession: "sins spouse"
    and root: "\<forall>p. sins p \<longrightarrow> hasVice p"
    and total: "\<forall>p. (\<forall>v. has p v) \<longrightarrow> \<not> hasVice p"
  shows "(has spouse chastity \<and> hasVice spouse \<and> \<not> (\<forall>v. has spouse v)) \<and> \<not> (\<forall>p v. has p v \<longrightarrow> (\<forall>w. has p w))"
  using assms by metis

lemma lombards_married_example_distinguishes_having_the_habit_of_continence_from_exercising_it:
  fixes chastity continence :: "'virtue"
    and habit :: "'virtue \<Rightarrow> nat"
    and exercises :: "'virtue \<Rightarrow> bool"
  assumes ordered: "habit chastity = habit continence"
    and possesses: "0 < habit chastity"
    and marital: "exercises chastity"
    and noAbstention: "\<not> exercises continence"
  shows "(0 < habit continence \<and> exercises chastity \<and> \<not> exercises continence) \<and> chastity \<noteq> continence \<and> \<not> (\<forall>x y. habit x = habit y \<longrightarrow> exercises x = exercises y)"
proof -
 have different: "exercises chastity \<noteq> exercises continence" using marital noAbstention by blast
 note test = equal_habits_can_be_distinguished_in_their_outward_exercise[where first=chastity and second=continence and habit=habit and exercise=exercises, OF ordered different]
 show ?thesis using test ordered possesses marital noAbstention by metis
qed

lemma the_distinction_between_the_root_of_all_the_commandments_and_each_separate_deed_preserves_the_scope_of_jamess_conclusion:
  fixes lighter graver :: "'act"
    and adultery murder :: "'command"
    and violates :: "'act \<Rightarrow> 'command \<Rightarrow> bool"
    and opposesCharity :: "'act \<Rightarrow> bool"
    and gravity :: "'act \<Rightarrow> nat"
  assumes one: "violates lighter adultery"
    and another: "\<not> violates lighter murder"
    and grave: "violates graver murder"
    and root: "\<forall>a c. violates a c \<longrightarrow> opposesCharity a"
    and degree: "gravity lighter < gravity graver"
  shows "(opposesCharity lighter \<and> opposesCharity graver \<and> \<not> (\<forall>c. violates lighter c)) \<and> \<not> (\<forall>x y. opposesCharity x \<longrightarrow> opposesCharity y \<longrightarrow> gravity x = gravity y) \<and> \<not> (\<forall>a. opposesCharity a \<longrightarrow> (\<forall>c. violates a c))"
proof -
 have oneRoot: "opposesCharity lighter" using root one by blast
 have otherRoot: "opposesCharity graver" using root grave by blast
 have both: "opposesCharity lighter \<and> opposesCharity graver" using oneRoot otherRoot by blast
 note unequal = a_common_violation_of_charity_does_not_make_every_fault_equally_grave[where lighter=lighter and graver=graver and opposesCharity=opposesCharity and gravity=gravity, OF both degree]
 show ?thesis using both unequal another by blast
qed

lemma the_drowning_and_illumination_comparisons_differ_on_whether_a_real_degree_can_precede_completion:
  fixes deep near full :: "'stage"
    and light :: "'stage \<Rightarrow> nat"
    and emerged breathes :: "'stage \<Rightarrow> bool"
  assumes first: "light deep < light near"
    and second: "light near < light full"
    and submerged: "\<not> emerged near"
    and needsAir: "\<forall>s. breathes s \<longrightarrow> emerged s"
    and surface: "emerged full \<and> breathes full"
  shows "(0 < light near \<and> light near < light full \<and> \<not> breathes near \<and> breathes full) \<and> \<not> (\<forall>s. 0 < light s \<longrightarrow> light s = light full) \<and> \<not> (\<forall>s. 0 < light s \<longrightarrow> breathes s)"
proof -
 have lit: "0 < light near" using first by simp
 have noAir: "\<not> breathes near" using submerged needsAir by blast
 have different: "light near \<noteq> light full" using second by simp
 show ?thesis using lit second noAir surface different by blast
qed

end
