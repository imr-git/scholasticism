theory Lombard_Ancestral_Disorder_Arguments
  imports Lombard_Avoidability_And_Original_Virtue_Arguments
begin

lemma inherited_fault_as_a_disposition_can_be_present_before_any_act_of_desiring:
  fixes infant :: "'person"
    and inherited desires actualSin :: "'person \<Rightarrow> bool"
  assumes fault: "inherited infant"
    and unacting: "\<not> actualSin infant"
    and motion: "\<forall>p. desires p \<longrightarrow> actualSin p"
  shows "inherited infant \<and> \<not> (\<forall>p. inherited p \<longrightarrow> desires p)"
  using assms by metis

lemma the_deed_causing_an_inherited_fault_is_distinct_from_the_fault_in_the_child:
  fixes adam child :: "'person"
    and didDeed affected :: "'person \<Rightarrow> bool"
    and descends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "didDeed adam"
    and origin: "descends child adam"
    and transmission: "\<forall>p q. descends q p \<longrightarrow> didDeed p \<longrightarrow> affected q"
    and infancy: "\<not> didDeed child"
  shows "affected child \<and> \<not> (\<forall>p. affected p \<longrightarrow> didDeed p)"
  using assms by metis

lemma material_and_causal_origin_do_not_require_prior_possession_of_the_complete_form:
  fixes child :: "'person"
    and material causal formed :: "'person \<Rightarrow> bool"
  assumes descent: "material child"
    and principle: "causal child"
    and later: "\<not> formed child"
  shows "(material child \<and> causal child) \<and> \<not> (\<forall>p. material p \<longrightarrow> formed p)"
  using assms by metis

lemma the_child_resurrection_example_excludes_food_as_a_universal_condition_of_full_stature:
  fixes infant :: "'child"
    and rises fullStature fedToMaturity :: "'child \<Rightarrow> bool"
  assumes resurrection: "rises infant"
    and restored: "\<forall>p. rises p \<longrightarrow> fullStature p"
    and earlyDeath: "\<not> fedToMaturity infant"
  shows "\<not> (\<forall>p. fullStature p \<longrightarrow> fedToMaturity p)"
  using assms by metis

lemma bodily_transmission_of_the_disorder_does_not_require_a_parentally_derived_soul:
  fixes child :: "'human"
    and derivedBody derivedSoul immediate bodilyDisorder :: "'human \<Rightarrow> bool"
  assumes generation: "derivedBody child"
    and creation: "immediate child"
    and fresh: "\<forall>p. immediate p \<longrightarrow> \<not> derivedSoul p"
    and condition: "bodilyDisorder child"
  shows "bodilyDisorder child \<and> \<not> (\<forall>p. derivedBody p \<longrightarrow> derivedSoul p)"
proof (rule conjI)
  show "bodilyDisorder child" by (rule condition)
  show "\<not> (\<forall>p. derivedBody p \<longrightarrow> derivedSoul p)" by (rule derivation_of_the_body_does_not_entail_derivation_of_the_soul[where eve=child and derivedBody=derivedBody and derivedSoul=derivedSoul and immediate=immediate, OF generation creation fresh])
qed

lemma a_condition_in_the_body_can_precede_the_fault_attributed_to_the_ensouled_person:
  fixes bodily :: "'stage"
    and condition rational fault :: "'stage \<Rightarrow> bool"
  assumes prior: "condition bodily"
    and preSoul: "\<not> rational bodily"
    and subject: "\<forall>s. fault s \<longrightarrow> rational s"
  shows "condition bodily \<and> \<not> (\<forall>s. condition s \<longrightarrow> fault s)"
  using assms by metis

lemma christs_descent_defeats_an_unqualified_inference_from_adamic_flesh_to_inherited_fault:
  fixes christ :: "'person"
    and adamic disorderedMode inherited :: "'person \<Rightarrow> bool"
  assumes flesh: "adamic christ"
    and exception: "\<not> disorderedMode christ"
    and law: "\<forall>p. inherited p \<longrightarrow> disorderedMode p"
  shows "\<not> inherited christ \<and> \<not> (\<forall>p. adamic p \<longrightarrow> inherited p)"
  using assms by metis

lemma inherited_liability_and_its_desert_imply_fault_under_lombards_penal_premise:
  fixes bornByGeneration bearsPenalty bearsDesert inheritsFault :: "'person \<Rightarrow> bool"
  assumes inheritance: "\<forall>p. bornByGeneration p \<longrightarrow> bearsPenalty p \<and> bearsDesert p"
    and penalDesert: "\<forall>p. bearsDesert p \<longrightarrow> inheritsFault p"
  shows "\<forall>p. bornByGeneration p \<longrightarrow> bearsPenalty p \<and> inheritsFault p"
  using assms by metis

lemma purification_in_regeneration_does_not_transmit_itself_by_carnal_generation:
  fixes seed harvest :: "'grain"
    and clean :: "'grain \<Rightarrow> bool"
    and givesRiseTo :: "'grain \<Rightarrow> 'grain \<Rightarrow> bool"
  assumes winnowed: "clean seed"
    and newEar: "givesRiseTo seed harvest"
    and chaff: "\<not> clean harvest"
  shows "\<not> (\<forall>p q. givesRiseTo p q \<longrightarrow> clean p \<longrightarrow> clean q)"
  using assms by metis

lemma pauls_choice_of_adam_conflicts_with_the_prince_augustine_expects_on_an_imitation_only_reading:
  fixes adam devil :: "'person"
    and namedPrince :: "'person \<Rightarrow> bool"
    and imitationOnly :: "bool"
  assumes paul: "namedPrince adam"
    and wisdom: "imitationOnly \<longrightarrow> namedPrince devil"
    and unique: "\<forall>p q. namedPrince p \<longrightarrow> namedPrince q \<longrightarrow> p = q"
    and different: "adam \<noteq> devil"
  shows "\<not> imitationOnly"
  using assms by metis

lemma the_parent_can_be_renewed_by_baptism_without_passing_that_renewal_on_by_bodily_generation:
  fixes seed harvest :: "'grain"
    and clean :: "'grain \<Rightarrow> bool"
    and comesFrom :: "'grain \<Rightarrow> 'grain \<Rightarrow> bool"
    and parent child :: "'person"
    and renewed carriesOldCondition :: "'person \<Rightarrow> bool"
    and bodilyGeneration :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes winnowed: "clean seed"
    and newEar: "comesFrom seed harvest"
    and chaff: "\<not> clean harvest"
    and cleansed: "renewed parent"
    and old: "carriesOldCondition parent"
    and birth: "bodilyGeneration parent child"
    and accordingToOld: "\<forall>p q. bodilyGeneration p q \<longrightarrow> carriesOldCondition p \<longrightarrow> carriesOldCondition q"
  shows "(renewed parent \<and> carriesOldCondition child) \<and> \<not> (\<forall>p q. comesFrom p q \<longrightarrow> clean p \<longrightarrow> clean q)"
proof -
  have grain_case: "\<not> (\<forall>p q. comesFrom p q \<longrightarrow> clean p \<longrightarrow> clean q)"
    by (rule purification_in_regeneration_does_not_transmit_itself_by_carnal_generation[where seed=seed and harvest=harvest and clean=clean and givesRiseTo=comesFrom, OF winnowed newEar chaff])
  show ?thesis using grain_case cleansed old birth accordingToOld by blast
qed

lemma davids_inherited_bond_does_not_impute_his_parents_adultery_or_make_mortality_alone_a_proof_of_fault:
  fixes david christ :: "'person"
    and ordinary bearsPenalty bearsDesert inheritsFault parentalAdultery :: "'person \<Rightarrow> bool"
  assumes generation: "ordinary david"
    and inheritance: "\<forall>p. ordinary p \<longrightarrow> bearsPenalty p \<and> bearsDesert p"
    and desert: "\<forall>p. bearsDesert p \<longrightarrow> inheritsFault p"
    and parents: "\<not> parentalAdultery david"
    and passion: "bearsPenalty christ \<and> \<not> inheritsFault christ"
  shows "(bearsPenalty david \<and> inheritsFault david) \<and> \<not> (\<forall>p. inheritsFault p \<longrightarrow> parentalAdultery p) \<and> \<not> (\<forall>p. bearsPenalty p \<longrightarrow> inheritsFault p) \<and> david \<noteq> christ"
proof -
 have general: "\<forall>p. ordinary p \<longrightarrow> bearsPenalty p \<and> inheritsFault p"
   by (rule inherited_liability_and_its_desert_imply_fault_under_lombards_penal_premise[where bornByGeneration=ordinary and bearsPenalty=bearsPenalty and bearsDesert=bearsDesert and inheritsFault=inheritsFault, OF inheritance desert])
 show ?thesis using general generation parents passion by metis
qed

lemma the_rule_on_generation_and_the_necessary_remedy_do_not_make_the_mediator_an_instance_of_inherited_fault:
  fixes descendant mediator :: "'person"
    and ordinary bornWithFault liableToDeath underWrath releasedFromWrath :: "'person \<Rightarrow> bool"
    and faithThrough :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes birth: "ordinary descendant"
    and ruleOfBirth: "\<forall>p. ordinary p \<longrightarrow> bornWithFault p \<and> liableToDeath p \<and> underWrath p"
    and remedy: "\<forall>p. underWrath p \<longrightarrow> releasedFromWrath p \<longrightarrow> faithThrough p mediator"
    and freed: "releasedFromWrath descendant"
    and mediatorSinless: "\<not> bornWithFault mediator"
  shows "(bornWithFault descendant \<and> liableToDeath descendant \<and> faithThrough descendant mediator) \<and> \<not> ordinary mediator \<and> descendant \<noteq> mediator"
  using assms by metis

lemma identification_with_a_debt_of_punishment_excludes_identification_with_the_punishment_on_the_reported_school_account:
  fixes original debt penalty :: "'condition"
    and countsAsFault :: "'condition \<Rightarrow> bool"
  assumes identification: "original = debt"
    and distinct: "debt \<noteq> penalty"
    and concession: "\<not> countsAsFault original"
  shows "(\<not> countsAsFault original \<and> original \<noteq> penalty) \<and> \<not> (original = debt \<longrightarrow> original = penalty)"
  using assms by metis

lemma exile_of_a_child_for_a_parents_deed_illustrates_the_distinction_between_bearing_a_sanction_and_committing_the_deed:
  fixes parent child :: "'person"
    and transgression :: "'deed"
    and author :: "'deed \<Rightarrow> 'person"
    and banishedFor :: "'person \<Rightarrow> 'deed \<Rightarrow> bool"
  assumes deed: "author transgression = parent"
    and distinct: "child \<noteq> parent"
    and exile: "banishedFor child transgression"
  shows "(banishedFor child transgression \<and> author transgression \<noteq> child) \<and> \<not> (\<forall>p a. banishedFor p a \<longrightarrow> author a = p)"
  using assms by metis

lemma the_gregorian_gloss_uses_an_inherited_fault_and_a_later_voluntary_fault_in_different_senses_of_origin:
  fixes infant adult :: "'person"
    and inherited desires personalFault :: "'person \<Rightarrow> bool"
  assumes origin: "inherited infant"
    and noDeed: "\<not> personalFault infant"
    and voluntaryMotion: "\<forall>p. desires p \<longrightarrow> personalFault p"
    and later: "desires adult"
    and retained: "inherited adult"
  shows "(inherited infant \<and> \<not> personalFault infant) \<and> (inherited adult \<and> personalFault adult) \<and> \<not> (\<forall>p. inherited p \<longrightarrow> desires p)"
proof -
 have disposition: "inherited infant \<and> \<not> (\<forall>p. inherited p \<longrightarrow> desires p)"
   by (rule inherited_fault_as_a_disposition_can_be_present_before_any_act_of_desiring[where infant=infant and inherited=inherited and desires=desires and actualSin=personalFault, OF origin noDeed voluntaryMotion])
 from disposition noDeed retained voluntaryMotion later show ?thesis by blast
qed

lemma the_exchange_of_the_firstborn_ass_for_a_lamb_figures_a_change_of_life_in_the_same_person:
  fixes person :: "'person"
    and before after :: "'stage"
    and impureLife preservesInnocence :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes former: "impureLife person before"
    and renewal: "preservesInnocence person after"
    and incompatible: "\<forall>p t. preservesInnocence p t \<longrightarrow> \<not> impureLife p t"
  shows "(impureLife person before \<and> \<not> impureLife person after) \<and> before \<noteq> after \<and> \<not> (\<forall>p s t. impureLife p s \<longrightarrow> impureLife p t)"
  using assms by metis

lemma the_blind_eye_in_darkness_distinguishes_the_presence_of_a_defect_from_its_becoming_observable:
  fixes blind seeing :: "'eye"
    and night day :: "'stage"
    and hasSight :: "'eye \<Rightarrow> bool"
    and discerns :: "'stage \<Rightarrow> 'eye \<Rightarrow> bool"
  assumes conditions: "\<not> hasSight blind \<and> hasSight seeing"
    and darkness: "\<not> discerns night blind \<and> \<not> discerns night seeing"
    and illumination: "\<forall>eye. discerns day eye \<longleftrightarrow> hasSight eye"
  shows "(\<not> discerns night blind \<and> \<not> discerns night seeing) \<and> (\<not> discerns day blind \<and> discerns day seeing) \<and> blind \<noteq> seeing \<and> \<not> (\<forall>x y. (discerns night x \<longleftrightarrow> discerns night y) \<longrightarrow> (hasSight x \<longleftrightarrow> hasSight y))"
  using assms by metis

lemma the_two_antecedents_of_in_quo_can_agree_on_inherited_fault_without_making_each_person_the_author_of_adams_deed:
  fixes adam child :: "'person"
    and firstDeed :: "'deed"
    and author :: "'deed \<Rightarrow> 'person"
    and descendsFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and contractsFrom :: "'person \<Rightarrow> 'deed \<Rightarrow> bool"
    and countsAsAffected :: "'person \<Rightarrow> bool"
  assumes original: "author firstDeed = adam"
    and distinct: "child \<noteq> adam"
    and descent: "descendsFrom child adam"
    and propagation: "\<forall>p. descendsFrom p adam \<longrightarrow> contractsFrom p firstDeed"
    and effect: "\<forall>p. contractsFrom p firstDeed \<longrightarrow> countsAsAffected p"
  shows "(descendsFrom child adam \<and> contractsFrom child firstDeed \<and> countsAsAffected child) \<and> author firstDeed \<noteq> child \<and> \<not> (\<forall>p. countsAsAffected p \<longrightarrow> author firstDeed = p)"
proof -
 have other: "author firstDeed \<noteq> child" using original distinct by auto
 have transmission: "\<forall>p q. descendsFrom q p \<longrightarrow> author firstDeed = p \<longrightarrow> countsAsAffected q" using original propagation effect by metis
 have comparison: "countsAsAffected child \<and> \<not> (\<forall>p. countsAsAffected p \<longrightarrow> author firstDeed = p)"
   by (rule the_deed_causing_an_inherited_fault_is_distinct_from_the_fault_in_the_child[where adam=adam and child=child and didDeed="\<lambda>p. author firstDeed = p" and affected=countsAsAffected and descends=descendsFrom, OF original descent transmission other])
 show ?thesis using comparison descent propagation other by blast
qed

lemma reading_the_second_verse_as_naming_the_very_referent_of_the_first_yields_an_actual_deed:
  fixes entered namedDisobedience deed inherited :: "'referent"
    and actual :: "'referent \<Rightarrow> bool"
  assumes naming: "namedDisobedience = deed"
    and action: "actual deed"
    and disposition: "\<not> actual inherited"
    and sameReference: "entered = namedDisobedience"
  shows "(entered = deed \<and> actual entered) \<and> entered \<noteq> inherited"
  using assms by metis

lemma reading_pauls_disobedience_as_a_cause_leaves_the_descendant_affected_without_performing_adams_deed:
  fixes adam infant :: "'person"
    and deed inherited :: "'referent"
    and did :: "'person \<Rightarrow> 'referent \<Rightarrow> bool"
    and affected :: "'person \<Rightarrow> bool"
    and descends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and causes :: "'referent \<Rightarrow> 'referent \<Rightarrow> bool"
  assumes paul: "causes deed inherited"
    and disobedience: "did adam deed"
    and lineage: "descends infant adam"
    and transfer: "\<forall>p q. descends q p \<longrightarrow> did p deed \<longrightarrow> affected q"
    and childhood: "\<not> did infant deed"
    and distinctKinds: "\<forall>r. causes r r \<longrightarrow> False"
  shows "(causes deed inherited \<and> deed \<noteq> inherited) \<and> (affected infant \<and> \<not> did infant deed) \<and> \<not> (\<forall>p. affected p \<longrightarrow> did p deed)"
proof -
 have earlier: "affected infant \<and> \<not> (\<forall>p. affected p \<longrightarrow> did p deed)"
  using the_deed_causing_an_inherited_fault_is_distinct_from_the_fault_in_the_child[where adam=adam and child=infant and didDeed="\<lambda>p. did p deed" and affected=affected and descends=descends, OF disobedience lineage transfer childhood] .
 show ?thesis using earlier paul childhood distinctKinds by blast
qed

lemma julians_three_innocent_agents_exclude_an_ancestral_cause_only_if_the_present_agents_exhaust_the_causes:
  fixes infant parent creator adam :: "'person"
    and responsible :: "'person \<Rightarrow> bool"
  assumes present: "\<not> responsible infant \<and> \<not> responsible parent \<and> \<not> responsible creator"
    and ancestral: "responsible adam"
  shows "(adam \<noteq> infant \<and> adam \<noteq> parent \<and> adam \<noteq> creator) \<and> \<not> (\<forall>p. responsible p \<longrightarrow> p = infant \<or> p = parent \<or> p = creator)"
  using assms by metis

lemma the_will_to_which_augustine_traces_the_inherited_fault_belongs_to_an_ancestor_rather_than_to_the_infant:
  fixes adam infant :: "'person"
    and willed affected goodByCreation :: "'person \<Rightarrow> bool"
    and descends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes history: "willed adam"
    and origin: "descends infant adam"
    and propagation: "\<forall>p q. descends q p \<longrightarrow> willed p \<longrightarrow> affected q"
    and unexercised: "\<not> willed infant"
    and created: "goodByCreation infant"
  shows "(\<exists>p. descends infant p \<and> willed p \<and> p \<noteq> infant) \<and> (affected infant \<and> goodByCreation infant) \<and> \<not> (\<forall>p. affected p \<longrightarrow> willed p)"
proof -
 have earlier: "affected infant \<and> \<not> (\<forall>p. affected p \<longrightarrow> willed p)"
  using the_deed_causing_an_inherited_fault_is_distinct_from_the_fault_in_the_child[where adam=adam and child=infant and didDeed=willed and affected=affected and descends=descends, OF history origin propagation unexercised] .
 show ?thesis using earlier history origin unexercised created by blast
qed

lemma excluding_food_from_the_transmitted_substance_by_matthew_requires_the_exclusion_to_reach_each_part:
  fixes partOf :: "'portion \<Rightarrow> 'food \<Rightarrow> bool"
    and swallowed :: "'food \<Rightarrow> bool"
    and discharged incorporated :: "'portion \<Rightarrow> bool"
  assumes wholeReading: "\<forall>f p. swallowed f \<longrightarrow> partOf p f \<longrightarrow> discharged p"
    and exclusion: "\<forall>p. discharged p \<longrightarrow> \<not> incorporated p"
  shows "(\<forall>f p. swallowed f \<longrightarrow> partOf p f \<longrightarrow> \<not> incorporated p) \<and> \<not> (\<exists>f p. swallowed f \<and> partOf p f \<and> incorporated p)"
  using assms by metis

lemma a_discharged_part_of_each_food_can_coexist_with_the_incorporation_of_another_part:
  fixes meal :: "'food"
    and retained :: "'portion"
    and partOf :: "'portion \<Rightarrow> 'food \<Rightarrow> bool"
    and swallowed :: "'food \<Rightarrow> bool"
    and discharged incorporated :: "'portion \<Rightarrow> bool"
  assumes portionReading: "\<forall>f. swallowed f \<longrightarrow> (\<exists>p. partOf p f \<and> discharged p)"
    and exampleMeal: "swallowed meal"
    and member: "partOf retained meal"
    and nourishment: "incorporated retained"
    and exclusion: "\<forall>p. discharged p \<longrightarrow> \<not> incorporated p"
  shows "(\<exists>p. partOf p meal \<and> discharged p \<and> p \<noteq> retained) \<and> \<not> (\<forall>f p. swallowed f \<longrightarrow> partOf p f \<longrightarrow> discharged p) \<and> \<not> (\<forall>f p. swallowed f \<longrightarrow> partOf p f \<longrightarrow> \<not> incorporated p)"
  using assms by metis

lemma lombards_resurrection_criterion_distinguishes_flesh_formed_from_food_from_the_substance_transmitted_by_descent:
  fixes ancestral dietary :: "'matter"
    and flesh throughDescent rises :: "'matter \<Rightarrow> bool"
  assumes inherited: "throughDescent ancestral"
    and formed: "flesh dietary"
    and external: "\<not> throughDescent dietary"
    and continuity: "\<forall>p. rises p \<longleftrightarrow> throughDescent p"
  shows "(rises ancestral \<and> \<not> rises dietary \<and> ancestral \<noteq> dietary) \<and> \<not> (\<forall>p. flesh p \<longrightarrow> rises p)"
  using assms by metis

lemma an_extraordinary_attainment_of_full_stature_decides_natural_growth_only_given_a_further_rule:
  fixes infant growing :: "'person"
    and rises fullStature fedToMaturity fromDiet :: "'person \<Rightarrow> bool"
  assumes resurrection: "rises infant"
    and restoration: "\<forall>p. rises p \<longrightarrow> fullStature p"
    and diedYoung: "\<not> fedToMaturity infant"
    and ordinary: "fedToMaturity growing"
    and assimilates: "fromDiet growing"
    and requiresFeeding: "\<forall>p. fromDiet p \<longrightarrow> fedToMaturity p"
  shows "(fullStature infant \<and> \<not> fromDiet infant) \<and> (fedToMaturity growing \<and> fromDiet growing) \<and> \<not> (\<forall>p. fullStature p \<longrightarrow> fedToMaturity p) \<and> \<not> (\<forall>p. \<not> fromDiet p)"
proof -
 have earlier: "\<not> (\<forall>p. fullStature p \<longrightarrow> fedToMaturity p)"
  using the_child_resurrection_example_excludes_food_as_a_universal_condition_of_full_stature[where infant=infant and rises=rises and fullStature=fullStature and fedToMaturity=fedToMaturity, OF resurrection restoration diedYoung] .
 show ?thesis using earlier resurrection restoration diedYoung ordinary assimilates requiresFeeding by blast
qed

end
