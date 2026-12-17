theory Lombard_Pride_And_Initial_Knowledge_Arguments
  imports Lombard_Growth_And_Temptation_Arguments
begin

lemma pride_can_precede_the_outward_act_without_preceding_the_suggestion:
  fixes suggestion pride deed :: "nat"
  assumes tempted: "suggestion < pride"
    and willing: "pride < deed"
  shows "suggestion < deed \<and> \<not> pride < suggestion"
  using assms by linarith

lemma belief_in_leniency_and_belief_in_the_serpents_promise_are_distinct_errors:
  fixes adam eve :: "'person"
    and equality leniency :: "'claim"
    and believes :: "'person \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes eveBelieves: "believes eve equality"
    and rejects: "\<not> believes adam equality"
    and presumes: "believes adam leniency"
  shows "equality \<noteq> leniency \<and> \<not> (\<forall>statement. believes eve statement \<longrightarrow> believes adam statement)"
  using assms by metis

lemma equal_pride_in_excusing_does_not_equate_every_aspect_of_the_fault:
  fixes adam eve :: "'person"
    and excuse ambition :: "'regard"
    and degree :: "'person \<Rightarrow> 'regard \<Rightarrow> nat"
  assumes equal: "degree adam excuse = degree eve excuse"
    and more: "degree adam ambition < degree eve ambition"
  shows "excuse \<noteq> ambition \<and> \<not> (\<forall>r. degree adam r = degree eve r)"
using assms by (metis less_irrefl)

lemma a_known_precept_blocks_an_excuse_for_ignorance_of_that_precept:
  fixes eve :: "'person"
    and command promise :: "'claim"
    and knows misjudges excusedForIgnorance :: "'person \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes known: "knows eve command"
    and error: "misjudges eve promise"
    and ground: "\<forall>p q. excusedForIgnorance p q \<longrightarrow> \<not> knows p q"
  shows "misjudges eve promise \<and> \<not> excusedForIgnorance eve command"
  using assms by metis

lemma a_higher_fixed_good_does_not_make_a_freely_sustainable_good_nature_evil:
  fixes free fixed :: "'nature"
    and better :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and canStand good :: "'nature \<Rightarrow> bool"
  assumes ability: "canStand free"
    and goodness: "\<forall>n. canStand n \<longrightarrow> good n"
    and exceeds: "better fixed free"
  shows "good free \<and> \<not> (\<forall>x y. better x y \<longrightarrow> \<not> good y)"
  using assms by metis

lemma naming_the_animals_and_answering_for_a_command_require_different_knowledge:
  fixes adam :: "'person"
    and living :: "'animal \<Rightarrow> bool"
    and names knows :: "'person \<Rightarrow> 'animal \<Rightarrow> bool"
    and liable awareOfDuty :: "'person \<Rightarrow> bool"
  assumes naming: "\<forall>x. living x \<longrightarrow> names adam x"
    and discerns: "\<forall>p x. names p x \<longrightarrow> knows p x"
    and fault: "liable adam"
    and responsibility: "\<forall>p. liable p \<longrightarrow> awareOfDuty p"
  shows "(\<forall>x. living x \<longrightarrow> knows adam x) \<and> awareOfDuty adam"
  using assms by metis

lemma innocence_excludes_adams_foreknowledge_of_the_fall_even_when_he_knows_the_command:
  fixes foresees frustrated acquiesces miserable guilty knowsCommand :: "bool"
  assumes alternatives: "foresees \<longrightarrow> frustrated \<or> acquiesces"
    and unhappy: "frustrated \<longrightarrow> miserable"
    and fault: "acquiesces \<longrightarrow> guilty"
    and withoutMisery: "\<not> miserable"
    and innocent: "\<not> guilty"
    and precept: "knowsCommand"
  shows "knowsCommand \<and> \<not> foresees"
proof (rule conjI)
  show knowsCommand by (rule precept)
  show "\<not> foresees" by (rule innocence_excludes_the_fallen_angels_foreseeing_their_fall[where foresees=foresees and frustrated=frustrated and acquiesces=acquiesces and miserable=miserable and guilty=guilty, OF alternatives unhappy fault withoutMisery innocent])
qed

lemma the_goodness_of_a_faculty_does_not_transfer_to_every_consent_it_produces:
  fixes faculty consent :: "'item"
    and good :: "'item \<Rightarrow> bool"
    and produces :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes choice: "good faculty"
    and exercise: "produces faculty consent"
    and moralFault: "\<not> good consent"
  shows "\<not> (\<forall>x y. good x \<longrightarrow> produces x y \<longrightarrow> good y)"
  using assms by metis

lemma creating_a_good_nature_can_be_justified_in_the_presence_of_its_foreseen_fault:
  fixes person :: "'creature"
    and fault :: "'act"
    and fruit :: "'benefit"
    and madeGood :: "'creature \<Rightarrow> bool"
    and owns :: "'creature \<Rightarrow> 'act \<Rightarrow> bool"
    and occasions :: "'act \<Rightarrow> 'benefit \<Rightarrow> bool"
    and goodFruit :: "'benefit \<Rightarrow> bool"
    and goodInItself :: "'act \<Rightarrow> bool"
  assumes nature: "madeGood person"
    and voluntary: "owns person fault"
    and occasion: "occasions fault fruit"
    and profit: "goodFruit fruit"
    and evil: "\<not> goodInItself fault"
  shows "(\<exists>p a. madeGood p \<and> owns p a \<and> \<not> goodInItself a) \<and> (\<exists>b. occasions fault b \<and> goodFruit b)"
  using a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself[where occasions=occasions and fault=fault and fruit=fruit and goodFruit=goodFruit and goodInItself=goodInItself, OF occasion profit evil] nature voluntary by blast

lemma faced_with_a_suggestion_the_capacity_to_refuse_with_aid_is_a_different_ground_of_praise_from_being_untemptable:
  fixes person :: "'agent"
    and canBeTempted canResist withHelp freedomForResistance :: "'agent \<Rightarrow> bool"
  assumes temptable: "canBeTempted person"
    and capacity: "canResist person"
    and divineAid: "withHelp person"
    and praise: "\<forall>x. canBeTempted x \<longrightarrow> canResist x \<longrightarrow> withHelp x \<longrightarrow> freedomForResistance x"
  shows "freedomForResistance person \<and> \<not> (\<forall>x. freedomForResistance x \<longrightarrow> \<not> canBeTempted x)"
  using assms by blast

lemma the_granted_power_to_convert_a_particular_will_does_not_imply_that_its_conversion_was_chosen:
  fixes conversion :: "'work"
    and possible chosen performed :: "'work \<Rightarrow> bool"
  assumes power: "possible conversion"
    and didNot: "\<not> performed conversion"
    and efficacy: "\<forall>w. chosen w \<longrightarrow> performed w"
    and actuality: "\<forall>w. performed w \<longrightarrow> possible w"
  shows "(possible conversion \<and> \<not> chosen conversion) \<and> (\<forall>w. chosen w \<longrightarrow> possible w) \<and> \<not> (\<forall>w. possible w \<longrightarrow> chosen w)"
proof -
 have notChosen: "\<not> chosen conversion" using didNot efficacy by blast
 have comparison: "(\<forall>w. chosen w \<longrightarrow> possible w) \<and> \<not> (\<forall>w. possible w \<longrightarrow> chosen w)"
  by (rule the_works_willed_form_a_proper_part_of_the_works_within_power_under_lombards_unperformed_alternative[where alternative=conversion and willed=chosen and possible=possible and performed=performed, OF efficacy actuality power notChosen])
 show ?thesis using power notChosen comparison by blast
qed

lemma the_knowledge_given_at_the_outset_cannot_have_been_first_acquired_by_a_later_course_of_study:
  fixes truth :: "'subject"
    and givenAtCreation laterFirstAcquiredByStudy :: "'subject \<Rightarrow> bool"
    and firstPossession :: "'subject \<Rightarrow> nat"
    and beginning :: "nat"
  assumes gift: "givenAtCreation truth"
    and atOutset: "\<forall>x. givenAtCreation x \<longrightarrow> firstPossession x = beginning"
    and delay: "\<forall>x. laterFirstAcquiredByStudy x \<longrightarrow> beginning < firstPossession x"
  shows "firstPossession truth = beginning \<and> \<not> laterFirstAcquiredByStudy truth \<and> \<not> (\<forall>x. givenAtCreation x \<longrightarrow> laterFirstAcquiredByStudy x)"
  using assms by (metis less_irrefl)

lemma the_difference_between_retained_practical_knowledge_and_lost_knowledge_of_the_soul_explains_the_scope_of_restorative_teaching:
  fixes husbandry bodilyCare knowledgeOfSoul :: "'knowledge"
    and retained lost requiresRestorativeTeaching :: "'knowledge \<Rightarrow> bool"
  assumes practical: "retained husbandry \<and> retained bodilyCare"
    and spiritual: "lost knowledgeOfSoul"
    and loss: "\<forall>x. lost x \<longrightarrow> requiresRestorativeTeaching x"
    and retention: "\<forall>x. retained x \<longrightarrow> \<not> requiresRestorativeTeaching x"
  shows "(requiresRestorativeTeaching knowledgeOfSoul \<and> \<not> requiresRestorativeTeaching husbandry \<and> \<not> requiresRestorativeTeaching bodilyCare) \<and> knowledgeOfSoul \<noteq> husbandry"
  using assms by blast

lemma adams_inward_apprehension_of_the_creator_has_a_mode_distinct_from_hearing_alone_and_from_the_saints_final_vision:
  fixes present innocence finalState :: "'state"
    and inwardPresent finalExcellence :: "'state \<Rightarrow> bool"
  assumes ordinary: "\<not> inwardPresent present"
    and adam: "inwardPresent innocence"
    and limited: "\<not> finalExcellence innocence"
    and saints: "finalExcellence finalState"
  shows "(innocence \<noteq> present \<and> innocence \<noteq> finalState) \<and> \<not> (\<forall>s. inwardPresent s \<longrightarrow> finalExcellence s)"
  using assms by blast

lemma original_knowledge_of_duty_can_extend_to_every_assigned_relation_without_revealing_the_future_failure_to_observe_it:
  fixes assigned knowsDuty :: "'relation \<Rightarrow> bool"
    and foresees frustrated acquiesces miserable guilty knowsCommand :: "bool"
  assumes office: "\<forall>r. assigned r \<longrightarrow> knowsDuty r"
    and alternatives: "foresees \<longrightarrow> frustrated \<or> acquiesces"
    and unhappy: "frustrated \<longrightarrow> miserable"
    and fault: "acquiesces \<longrightarrow> guilty"
    and withoutMisery: "\<not> miserable"
    and innocent: "\<not> guilty"
    and precept: "knowsCommand"
  shows "((\<forall>r. assigned r \<longrightarrow> knowsDuty r) \<and> knowsCommand) \<and> \<not> foresees \<and> \<not> (((\<forall>r. assigned r \<longrightarrow> knowsDuty r) \<and> knowsCommand) \<longrightarrow> foresees)"
proof -
 have result: "knowsCommand \<and> \<not> foresees"
  by (rule innocence_excludes_adams_foreknowledge_of_the_fall_even_when_he_knows_the_command[OF alternatives unhappy fault withoutMisery innocent precept])
 show ?thesis using result office by blast
qed

lemma the_choice_to_leave_the_outcome_to_the_creatures_willing_is_compatible_with_reward_and_just_punishment:
  fixes upright wicked :: "'person"
    and choosesGood choosesEvil bearsFruit facesPunishment :: "'person \<Rightarrow> bool"
    and willsEveryPersonGood :: "bool"
  assumes condition: "willsEveryPersonGood \<longrightarrow> (\<forall>p. choosesGood p)"
    and first: "choosesGood upright"
    and second: "choosesEvil wicked"
    and opposed: "\<forall>p. choosesEvil p \<longrightarrow> \<not> choosesGood p"
    and reward: "\<forall>p. choosesGood p \<longrightarrow> bearsFruit p"
    and justice: "\<forall>p. choosesEvil p \<longrightarrow> facesPunishment p"
  shows "(bearsFruit upright \<and> facesPunishment wicked) \<and> upright \<noteq> wicked \<and> \<not> willsEveryPersonGood"
  using assms by blast

lemma pauls_denial_of_robbery_tests_whether_the_equality_claimed_belongs_to_the_claimant:
  fixes christ claimant :: "'person"
    and claims rightful usurps :: "'person \<Rightarrow> bool"
  assumes equalByNature: "rightful christ"
    and profession: "claims christ"
    and usurper: "claims claimant \<and> \<not> rightful claimant"
    and criterion: "\<forall>p. usurps p \<longleftrightarrow> claims p \<and> \<not> rightful p"
  shows "(claims christ \<and> \<not> usurps christ) \<and> usurps claimant \<and> \<not> (\<forall>p. claims p \<longrightarrow> usurps p)"
  using assms by metis

lemma the_innocent_payment_in_the_psalm_blocks_an_inference_from_bearing_the_penalty_to_having_usurped_divinity:
  fixes christ adam eve :: "'person"
    and claims rightful usurps bearsPenalty :: "'person \<Rightarrow> bool"
  assumes nativeTitle: "rightful christ"
    and profession: "claims christ"
    and adamCase: "claims adam \<and> \<not> rightful adam"
    and eveCase: "claims eve \<and> \<not> rightful eve"
    and criterion: "\<forall>p. usurps p \<longleftrightarrow> claims p \<and> \<not> rightful p"
    and innocentPayment: "bearsPenalty christ"
    and humanLoss: "bearsPenalty adam \<and> bearsPenalty eve"
  shows "(bearsPenalty christ \<and> \<not> usurps christ) \<and> (bearsPenalty adam \<and> usurps adam) \<and> (bearsPenalty eve \<and> usurps eve) \<and> \<not> (\<forall>p. bearsPenalty p \<longrightarrow> usurps p)"
proof -
 note first = pauls_denial_of_robbery_tests_whether_the_equality_claimed_belongs_to_the_claimant[where christ=christ and claimant=adam and claims=claims and rightful=rightful and usurps=usurps, OF nativeTitle profession adamCase criterion]
 show ?thesis using first eveCase criterion innocentPayment humanLoss by blast
qed

lemma imitation_by_obedience_and_imitation_by_refusing_a_ruler_yield_opposite_judgments_about_likeness:
  fixes lovingEnemies selfRule :: "'act"
    and imitates obeys preservesImage rejectsRule :: "'act \<Rightarrow> bool"
  assumes gospel: "imitates lovingEnemies \<and> obeys lovingEnemies"
    and aspiration: "imitates selfRule \<and> rejectsRule selfRule"
    and gift: "\<forall>x. obeys x \<longrightarrow> preservesImage x"
    and loss: "\<forall>x. rejectsRule x \<longrightarrow> \<not> preservesImage x"
  shows "(imitates lovingEnemies \<and> preservesImage lovingEnemies) \<and> (imitates selfRule \<and> \<not> preservesImage selfRule) \<and> lovingEnemies \<noteq> selfRule \<and> \<not> (\<forall>x. imitates x \<longrightarrow> preservesImage x)"
  using assms by metis

lemma on_the_first_reply_adam_can_desire_the_promised_excellence_without_believing_it_possible:
  fixes adam eve :: "'person"
    and equality leniency :: "'claim"
    and believes wishes :: "'person \<Rightarrow> 'claim \<Rightarrow> bool"
    and intensity :: "'person \<Rightarrow> nat"
  assumes eveBelieves: "believes eve equality"
    and adamRejects: "\<not> believes adam equality"
    and presumes: "believes adam leniency"
    and firstDesire: "wishes adam equality"
    and secondDesire: "wishes eve equality"
    and ranking: "intensity adam < intensity eve"
  shows "equality \<noteq> leniency \<and> (wishes adam equality \<and> \<not> believes adam equality) \<and> (wishes eve equality \<and> believes eve equality) \<and> intensity adam < intensity eve \<and> \<not> (\<forall>p q. wishes p q \<longrightarrow> believes p q)"
proof -
 note distinction = belief_in_leniency_and_belief_in_the_serpents_promise_are_distinct_errors[where adam=adam and eve=eve and equality=equality and leniency=leniency and believes=believes, OF eveBelieves adamRejects presumes]
 show ?thesis using distinction firstDesire secondDesire eveBelieves adamRejects ranking by blast
qed

lemma a_wish_ascribed_by_origin_does_not_by_itself_ascribe_the_wish_as_a_personal_act_to_the_one_named:
  fixes adam eve :: "'person"
    and fromOrigin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and wishes attributed :: "'person \<Rightarrow> bool"
  assumes origin: "fromOrigin eve adam"
    and herWill: "wishes eve"
    and usage: "\<forall>x y. fromOrigin x y \<longrightarrow> wishes x \<longrightarrow> attributed y"
    and testReading: "\<not> wishes adam"
  shows "(wishes eve \<and> attributed adam) \<and> \<not> (\<forall>p. attributed p \<longrightarrow> wishes p) \<and> adam \<noteq> eve"
  using assms by metis

lemma the_first_person_to_sin_and_the_necessary_condition_for_the_fall_of_posterity_are_different_roles_in_the_reported_answer:
  fixes onlyWoman actual :: "'case"
    and womanSins manSins posterityCorrupt :: "'case \<Rightarrow> bool"
    and womanFirst :: "bool"
  assumes chronology: "womanFirst"
    and hypothesis: "womanSins onlyWoman \<and> \<not> manSins onlyWoman"
    and transmission: "\<forall>c. posterityCorrupt c \<longrightarrow> manSins c"
    and actualFall: "posterityCorrupt actual"
  shows "womanFirst \<and> (womanSins onlyWoman \<and> \<not> posterityCorrupt onlyWoman) \<and> manSins actual \<and> \<not> (\<forall>c. womanSins c \<longrightarrow> posterityCorrupt c)"
  using assms by metis

lemma the_higher_good_of_the_holy_angels_does_not_exhaust_the_reasons_for_praising_the_creation_of_free_natures:
  fixes free fixed :: "'nature"
    and better :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and canStand good groundOfPraise :: "'nature \<Rightarrow> bool"
  assumes ability: "canStand free"
    and goodness: "\<forall>n. canStand n \<longrightarrow> good n"
    and ranking: "better fixed free"
    and strict: "\<forall>n. \<not> better n n"
    and angelic: "good fixed"
    and acknowledge: "\<forall>n. good n \<longrightarrow> groundOfPraise n"
  shows "(groundOfPraise fixed \<and> groundOfPraise free \<and> free \<noteq> fixed) \<and> \<not> (\<forall>n. groundOfPraise n \<longrightarrow> n = fixed)"
proof -
 note lower = a_higher_fixed_good_does_not_make_a_freely_sustainable_good_nature_evil[where free=free and fixed=fixed and better=better and canStand=canStand and good=good, OF ability goodness ranking]
 show ?thesis using lower ranking strict angelic acknowledge by metis
qed

lemma delegating_the_care_of_the_ox_to_a_rational_keeper_leaves_the_ox_within_divine_providence:
  fixes keeper ox :: "'being"
    and creature governed lawReceiver rational :: "'being \<Rightarrow> bool"
    and assigned receivesBenefit owesProvision :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes beast: "creature ox"
    and care: "\<forall>x. creature x \<longrightarrow> governed x"
    and irrational: "\<not> rational ox"
    and precepts: "\<forall>x. lawReceiver x \<longrightarrow> rational x"
    and entrusted: "assigned keeper ox"
    and service: "receivesBenefit keeper ox"
    and duty: "\<forall>x y. assigned x y \<longrightarrow> receivesBenefit x y \<longrightarrow> owesProvision x y"
    and recipient: "lawReceiver keeper"
  shows "(governed ox \<and> owesProvision keeper ox) \<and> (lawReceiver keeper \<and> \<not> lawReceiver ox) \<and> keeper \<noteq> ox"
proof -
 note positions = universal_care_can_include_oxen_without_giving_them_the_rational_law[where ox=ox and creature=creature and governed=governed and lawReceiver=lawReceiver and rational=rational, OF beast care irrational precepts]
 show ?thesis using positions entrusted service duty recipient by blast
qed

lemma knowledge_of_the_animal_kinds_one_must_govern_does_not_require_knowledge_of_every_singular_fact:
  fixes names caresFor :: "'kind \<Rightarrow> bool"
    and natureOf :: "'kind \<Rightarrow> 'fact"
    and knows :: "'fact \<Rightarrow> bool"
    and countInRiver :: "'fact"
  assumes steward: "\<forall>k. caresFor k \<longrightarrow> names k"
    and suitable: "\<forall>k. names k \<longrightarrow> knows (natureOf k)"
    and omitted: "\<not> knows countInRiver"
  shows "(\<forall>k. caresFor k \<longrightarrow> knows (natureOf k)) \<and> (\<forall>k. caresFor k \<longrightarrow> natureOf k \<noteq> countInRiver) \<and> \<not> (\<forall>f. knows f)"
  using assms by metis

lemma the_higher_end_calls_for_knowledge_of_the_creator_without_conferring_the_final_mode_of_vision_at_creation:
  fixes present innocence finalState :: "'state"
    and temporal eternal :: "'end"
    and greater :: "'end \<Rightarrow> 'end \<Rightarrow> bool"
    and provided :: "'end \<Rightarrow> bool"
    and inwardPresent finalExcellence :: "'state \<Rightarrow> bool"
  assumes lesser: "provided temporal"
    and rank: "greater eternal temporal"
    and fitting: "\<forall>x y. greater x y \<longrightarrow> provided y \<longrightarrow> provided x"
    and ordinary: "\<not> inwardPresent present"
    and adam: "inwardPresent innocence"
    and limited: "\<not> finalExcellence innocence"
    and saints: "finalExcellence finalState"
  shows "(provided eternal \<and> inwardPresent innocence) \<and> (innocence \<noteq> present \<and> innocence \<noteq> finalState) \<and> \<not> (\<forall>s. inwardPresent s \<longrightarrow> finalExcellence s)"
proof -
 note modes = adams_inward_apprehension_of_the_creator_has_a_mode_distinct_from_hearing_alone_and_from_the_saints_final_vision[where present=present and innocence=innocence and finalState=finalState and inwardPresent=inwardPresent and finalExcellence=finalExcellence, OF ordinary adam limited saints]
 show ?thesis using modes fitting rank lesser adam by blast
qed

lemma exemption_from_the_obscurity_of_sin_does_not_remove_every_created_medium_of_contemplation:
  fixes innocence present :: "'state"
    and throughEffect distracted :: "'state \<Rightarrow> bool"
  assumes createdMedium: "throughEffect innocence"
    and unimpeded: "\<not> distracted innocence"
    and presentBurden: "distracted present"
  shows "(throughEffect innocence \<and> \<not> distracted innocence) \<and> present \<noteq> innocence \<and> \<not> (\<forall>s. throughEffect s \<longrightarrow> distracted s) \<and> \<not> (\<forall>s. \<not> distracted s \<longrightarrow> \<not> throughEffect s)"
  using assms by metis

lemma the_same_word_for_prior_pride_can_precede_the_deed_without_making_pride_prior_to_the_external_occasion:
  fixes occasion interior eating :: "'moment"
    and atTime :: "'moment \<Rightarrow> nat"
  assumes suggested: "atTime occasion < atTime interior"
    and choice: "atTime interior < atTime eating"
  shows "(atTime interior < atTime eating \<and> \<not> atTime interior < atTime occasion) \<and> (occasion \<noteq> eating \<and> interior \<noteq> eating) \<and> \<not> (\<forall>x. atTime x < atTime eating \<longrightarrow> atTime x < atTime occasion)"
proof -
 note prior = pride_can_precede_the_outward_act_without_preceding_the_suggestion[where suggestion="atTime occasion" and pride="atTime interior" and deed="atTime eating", OF suggested choice]
 show ?thesis using prior choice by fastforce
qed

lemma the_masters_antecedent_for_the_relative_in_augustines_sentence_leaves_the_woman_in_place_before_her_proud_response:
  fixes woman disposition :: "'referent"
    and designates :: "'referent \<Rightarrow> bool"
    and existsBeforeTest :: "'referent \<Rightarrow> bool"
    and suggestion pride eating :: "nat"
  assumes relative: "designates woman"
    and single: "\<forall>x y. designates x \<longrightarrow> designates y \<longrightarrow> x = y"
    and personBefore: "existsBeforeTest woman"
    and later: "\<not> existsBeforeTest disposition"
    and occasion: "suggestion < pride"
    and assent: "pride < eating"
  shows "(designates woman \<and> \<not> designates disposition \<and> woman \<noteq> disposition) \<and> (pride < eating \<and> \<not> pride < suggestion) \<and> \<not> (\<forall>x y. designates x \<longrightarrow> existsBeforeTest x \<longrightarrow> existsBeforeTest y)"
proof -
 note prior = pride_can_precede_the_outward_act_without_preceding_the_suggestion[where suggestion=suggestion and pride=pride and deed=eating, OF occasion assent]
 show ?thesis using prior assent relative single personBefore later by metis
qed

lemma a_rational_hearer_can_pass_on_a_suggestion_in_her_own_speech_without_becoming_an_instrument_in_the_serpents_sense:
  fixes enemy serpent woman :: "'being"
    and speaksThrough persuades :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and rational authors speaksHerself :: "'being \<Rightarrow> bool"
  assumes organ: "speaksThrough enemy serpent"
    and animal: "\<not> rational serpent"
    and authorship: "\<forall>x. authors x \<longrightarrow> rational x"
    and human: "rational woman"
    and influence: "persuades enemy woman"
    and own: "speaksHerself woman"
    and speaker: "\<forall>x. speaksHerself x \<longrightarrow> authors x"
  shows "(speaksThrough enemy serpent \<and> \<not> authors serpent) \<and> (persuades enemy woman \<and> authors woman \<and> woman \<noteq> serpent) \<and> \<not> (\<forall>x y. persuades x y \<longrightarrow> \<not> authors y)"
proof -
 note tool = the_permitted_instrument_of_a_temptation_need_not_be_its_rational_author[where devil=enemy and serpent=serpent and speaksThrough=speaksThrough and rational=rational and authors=authors, OF organ animal authorship]
 show ?thesis using tool influence own human animal speaker by metis
qed

lemma the_good_power_of_choice_and_the_evil_consent_have_different_moral_predicates_while_the_external_speaker_supplies_the_occasion:
  fixes agent resisting :: "'person"
    and suggested consents guiltyOfAssent hasGoodPower :: "'person \<Rightarrow> bool"
  assumes external: "suggested agent"
    and choice: "consents agent"
    and wrong: "\<forall>p. consents p \<longrightarrow> guiltyOfAssent p"
    and power: "hasGoodPower agent"
    and second: "suggested resisting"
    and resists: "\<not> consents resisting"
    and requires: "\<forall>p. guiltyOfAssent p \<longrightarrow> consents p"
  shows "(suggested agent \<and> hasGoodPower agent \<and> guiltyOfAssent agent) \<and> (suggested resisting \<and> \<not> guiltyOfAssent resisting \<and> agent \<noteq> resisting) \<and> \<not> (\<forall>p. suggested p \<longrightarrow> guiltyOfAssent p) \<and> \<not> (\<forall>p. hasGoodPower p \<longrightarrow> \<not> guiltyOfAssent p)"
proof -
 note limit = an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=resisting and suggested=suggested and consents=consents and guiltyOfAssent=guiltyOfAssent, OF second resists requires]
 show ?thesis using limit external choice wrong power second resists by metis
qed

end
