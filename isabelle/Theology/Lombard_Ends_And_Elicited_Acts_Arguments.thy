theory Lombard_Ends_And_Elicited_Acts_Arguments
  imports Lombard_Fault_Punishment_And_Authorship_Arguments
begin

lemma an_act_of_neighbor_love_ordered_to_charity_reaches_god_as_its_end:
  fixes alms :: "'act"
    and neighbor charity god :: "'object"
    and directed :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
  assumes neighborLove: "directed alms neighbor"
    and charityRule: "\<forall>a. directed a neighbor \<longrightarrow> directed a charity"
    and identity: "charity = god"
  shows "directed alms neighbor \<and> directed alms god"
proof (rule conjI)
  show "directed alms neighbor" by (rule neighborLove)
  show "directed alms god" by (rule loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading[where lover=alms and neighbor=neighbor and charity=charity and god=god and loves=directed, OF neighborLove charityRule identity])
qed

lemma eating_for_preaching_is_compatible_with_a_single_ultimate_end:
  fixes eating preaching kingdom :: "'end"
    and forSake :: "'end \<Rightarrow> 'end \<Rightarrow> bool"
    and ultimate :: "'end \<Rightarrow> bool"
  assumes food: "forSake eating preaching"
    and mission: "forSake preaching kingdom"
    and different: "preaching \<noteq> kingdom"
    and order: "\<forall>x y z. forSake x y \<longrightarrow> forSake y z \<longrightarrow> forSake x z"
    and terminal: "\<forall>x y. ultimate x \<longrightarrow> forSake x y \<longrightarrow> x = y"
  shows "forSake eating kingdom \<and> \<not> ultimate preaching"
  using assms by metis

lemma directing_one_act_to_two_objects_does_not_by_itself_exhibit_two_acts:
  fixes alms :: "'act"
    and relief life :: "'object"
    and wills :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
  assumes neighbor: "wills alms relief"
    and hope: "wills alms life"
    and distinct: "relief \<noteq> life"
  shows "\<not> (\<forall>a x y. wills a x \<longrightarrow> wills a y \<longrightarrow> x = y)"
  using assms by metis

lemma the_natural_power_to_will_does_not_make_each_willing_naturally_upright:
  fixes will :: "'faculty"
    and choice :: "'act"
    and elicits :: "'faculty \<Rightarrow> 'act \<Rightarrow> bool"
    and goodFaculty :: "'faculty \<Rightarrow> bool"
    and disordered upright :: "'act \<Rightarrow> bool"
  assumes natural: "goodFaculty will"
    and exercise: "elicits will choice"
    and misuse: "disordered choice"
    and fault: "\<forall>a. disordered a \<longrightarrow> \<not> upright a"
  shows "\<not> (\<forall>f a. goodFaculty f \<longrightarrow> elicits f a \<longrightarrow> upright a)"
  using assms by metis

lemma wanting_good_in_one_respect_can_coexist_with_a_disordered_desire:
  fixes movement :: "'motion"
    and good forbidden :: "'object"
    and aims :: "'motion \<Rightarrow> 'object \<Rightarrow> bool"
    and right :: "'object \<Rightarrow> bool"
  assumes natural: "aims movement good"
    and attraction: "aims movement forbidden"
    and ordered: "right good"
    and disorder: "\<not> right forbidden"
  shows "good \<noteq> forbidden \<and> (\<exists>m. aims m good \<and> aims m forbidden)"
  using assms by metis

lemma distinct_immediate_ends_distinguish_volitions_on_the_two_act_reading:
  fixes almsgiving hope :: "'volition"
    and relief life :: "'end"
    and direct ultimate :: "'volition \<Rightarrow> 'end"
  assumes neighbor: "direct almsgiving = relief"
    and homeland: "direct hope = life"
    and different: "relief \<noteq> life"
    and ordered: "ultimate almsgiving = life"
    and rest: "ultimate hope = life"
  shows "almsgiving \<noteq> hope \<and> ultimate almsgiving = ultimate hope"
  using assms by metis

lemma relief_of_the_hungry_can_be_the_immediate_object_of_willing_with_life_as_the_ulterior_object_of_intention:
  fixes relief life :: "'end"
    and willed intended :: "'end \<Rightarrow> bool"
    and forSakeOf :: "'end \<Rightarrow> 'end \<Rightarrow> bool"
  assumes action: "willed relief"
    and ordering: "forSakeOf relief life"
    and intention: "\<forall>x y. willed x \<longrightarrow> forSakeOf x y \<longrightarrow> intended y"
    and different: "relief \<noteq> life"
  shows "intended life \<and> (\<exists>x y. willed x \<and> intended y \<and> x \<noteq> y)"
  using assms by metis

lemma the_two_gospel_instructions_about_visible_works_differ_by_the_end_of_being_seen:
  fixes display witness :: "'act"
    and seen seeksPraise directsToGod :: "'act \<Rightarrow> bool"
  assumes appearance: "seen display \<and> seen witness"
    and reputation: "seeksPraise display"
    and differentAim: "\<not> directsToGod display"
    and glorification: "directsToGod witness"
    and humility: "\<not> seeksPraise witness"
  shows "(seen display \<and> seeksPraise display \<and> \<not> directsToGod display) \<and> (seen witness \<and> directsToGod witness \<and> \<not> seeksPraise witness) \<and> \<not> (\<forall>a. seen a \<longrightarrow> seeksPraise a)"
  using assms by metis

lemma the_visible_work_does_not_determine_the_hidden_aim_toward_which_the_agent_directs_it:
  fixes first second :: "'act"
    and outward :: "'act \<Rightarrow> 'appearance"
    and aim :: "'act \<Rightarrow> 'end"
  assumes similar: "outward first = outward second"
    and differ: "aim first \<noteq> aim second"
  shows "first \<noteq> second \<and> \<not> (\<exists>judge::'appearance \<Rightarrow> 'end. \<forall>a. judge (outward a) = aim a)"
  using assms by metis

lemma approving_what_the_law_commands_does_not_identify_the_good_that_is_actually_carried_out:
  fixes servant :: "'person"
    and good evil :: "'act"
    and approves performs :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and assisted :: "'person \<Rightarrow> bool"
  assumes natural: "approves servant good"
    and doing: "performs servant evil"
    and unaided: "\<not> assisted servant"
    and effect: "\<forall>p. approves p good \<longrightarrow> performs p good \<longrightarrow> assisted p"
  shows "(approves servant good \<and> \<not> performs servant good) \<and> (performs servant evil \<and> good \<noteq> evil) \<and> \<not> (\<forall>p x. approves p x \<longrightarrow> performs p x)"
  using assms by metis

lemma original_rectitude_and_the_ability_to_obey_leave_the_first_transgression_a_voluntary_misuse:
  fixes will :: "'faculty"
    and obedience transgression :: "'act"
    and resolves can elicits :: "'faculty \<Rightarrow> 'act \<Rightarrow> bool"
    and goodFaculty :: "'faculty \<Rightarrow> bool"
    and disordered upright :: "'act \<Rightarrow> bool"
  assumes natural: "goodFaculty will"
    and alternative: "can will obedience"
    and opportunity: "can will transgression"
    and decision: "resolves will transgression"
    and chosen: "\<forall>f x. resolves f x \<longrightarrow> elicits f x"
    and obedient: "upright obedience"
    and sin: "disordered transgression"
    and fault: "\<forall>x. disordered x \<longrightarrow> \<not> upright x"
  shows "(can will obedience \<and> can will transgression \<and> obedience \<noteq> transgression) \<and> (resolves will transgression \<and> elicits will transgression) \<and> \<not> (\<forall>f x. goodFaculty f \<longrightarrow> elicits f x \<longrightarrow> upright x)"
proof -
 have actual: "elicits will transgression" using chosen decision by blast
 note noTransfer = the_natural_power_to_will_does_not_make_each_willing_naturally_upright[where will=will and choice=transgression and elicits=elicits and goodFaculty=goodFaculty and disordered=disordered and upright=upright, OF natural actual sin fault]
 show ?thesis using alternative opportunity obedient sin fault decision actual noTransfer by blast
qed

lemma cains_surviving_spark_in_the_reported_two_motion_account_can_will_good_before_it_effectively_directs_conduct:
  fixes spark rival :: "'motion"
    and before after :: "'stage"
    and inclines governs effective :: "'motion \<Rightarrow> 'stage \<Rightarrow> bool"
    and aided :: "'stage \<Rightarrow> bool"
  assumes survives: "\<forall>t. inclines spark t"
    and prior: "governs rival before"
    and obstruction: "\<forall>t. governs rival t \<longrightarrow> \<not> effective spark t"
    and aid: "aided after"
    and release: "\<forall>t. aided t \<longrightarrow> effective spark t"
    and overcome: "\<forall>t. aided t \<longrightarrow> \<not> effective rival t"
  shows "(inclines spark before \<and> \<not> effective spark before) \<and> (effective spark after \<and> \<not> effective rival after) \<and> (spark \<noteq> rival \<and> before \<noteq> after) \<and> \<not> (\<forall>m t. inclines m t \<longrightarrow> effective m t)"
  using assms by metis

lemma the_agreement_that_good_and_evil_attract_the_agent_does_not_determine_whether_one_movement_or_two_bears_these_descriptions:
  fixes one natural vicious :: "'motion"
    and good evil :: "'object"
    and first second :: "'motion \<Rightarrow> 'object \<Rightarrow> bool"
    and right :: "'object \<Rightarrow> bool"
  assumes common: "second one good \<and> second one evil"
    and ordered: "right good"
    and disorder: "\<not> right evil"
    and two: "first natural good \<and> first vicious evil"
    and separate: "\<forall>m. first m good \<longrightarrow> \<not> first m evil"
  shows "(good \<noteq> evil \<and> (\<exists>m. second m good \<and> second m evil)) \<and> ((\<exists>m. first m good) \<and> (\<exists>m. first m evil) \<and> natural \<noteq> vicious \<and> \<not> (\<exists>m. first m good \<and> first m evil))"
proof -
 have g: "second one good" and e: "second one evil" using common by blast+
 note oneMovement = wanting_good_in_one_respect_can_coexist_with_a_disordered_desire[where movement=one and good=good and forbidden=evil and aims=second and right=right, OF g e ordered disorder]
 show ?thesis using oneMovement two separate by blast
qed

end
