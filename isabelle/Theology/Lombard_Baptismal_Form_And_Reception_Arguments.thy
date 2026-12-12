theory Lombard_Baptismal_Form_And_Reception_Arguments
  imports Lombard_Institution_And_Prefiguration_Arguments
begin

lemma the_absence_of_baptismal_ornament_does_not_entail_the_absence_of_baptism:
  fixes plain :: "'rite"
    and water words valid ornament :: "'rite \<Rightarrow> bool"
  assumes matter: "water plain"
    and form: "words plain"
    and unadorned: "\<not> ornament plain"
    and sufficient: "\<forall>x. water x \<longrightarrow> words x \<longrightarrow> valid x"
  shows "valid plain \<and> \<not> (\<forall>x. valid x \<longrightarrow> ornament x)"
  using assms by metis

lemma the_name_of_the_anointed_can_indicate_three_distinct_personal_roles:
  fixes son father spirit :: "'person"
    and indicated anointed anointer instrument :: "'person \<Rightarrow> bool"
  assumes sonMeaning: "anointed son"
    and fatherMeaning: "anointer father"
    and spiritMeaning: "instrument spirit"
    and subjectRule: "\<forall>x. anointed x \<longrightarrow> indicated x"
    and agentRule: "\<forall>x. anointer x \<longrightarrow> indicated x"
    and meansRule: "\<forall>x. instrument x \<longrightarrow> indicated x"
  shows "indicated son \<and> indicated father \<and> indicated spirit"
  using assms by metis

lemma apostolic_baptism_before_the_passion_excludes_first_institution_after_the_resurrection:
  fixes judea :: "'stage"
    and operative instituted :: "'stage \<Rightarrow> bool"
    and firstAtCommission :: "bool"
  assumes ministry: "operative judea"
    and presupposition: "\<forall>t. operative t \<longrightarrow> instituted t"
    and lateDating: "firstAtCommission \<longrightarrow> \<not> instituted judea"
  shows "instituted judea \<and> \<not> firstAtCommission"
  using assms by metis

lemma christs_observance_of_passover_excludes_the_expiry_of_all_legal_observances_before_the_passion:
  fixes eve :: "'stage"
    and christObserved lawful :: "'stage \<Rightarrow> bool"
    and expiredBeforePassion :: "bool"
  assumes passover: "christObserved eve"
    and rightAction: "\<forall>t. christObserved t \<longrightarrow> lawful t"
    and priorAbolition: "expiredBeforePassion \<longrightarrow> \<not> lawful eve"
  shows "lawful eve \<and> \<not> expiredBeforePassion"
  using assms by metis

lemma present_remission_does_not_entail_final_salvation_from_the_universality_of_infant_baptism:
  fixes child :: "'person"
    and baptizedInfant remitted finallySaved :: "'person \<Rightarrow> bool"
  assumes recipient: "baptizedInfant child"
    and universality: "\<forall>p. baptizedInfant p \<longrightarrow> remitted p"
    and finalLoss: "\<not> finallySaved child"
  shows "remitted child \<and> \<not> (\<forall>p. remitted p \<longrightarrow> finallySaved p)"
  using assms by metis

lemma a_recipient_may_retain_the_outward_baptism_while_its_saving_fruit_is_delayed:
  fixes reception confession :: "'stage"
    and sign feigns fruitful :: "'stage \<Rightarrow> bool"
  assumes outward: "sign reception"
    and pretence: "feigns reception"
    and barrier: "\<forall>t. feigns t \<longrightarrow> \<not> fruitful t"
    and laterGift: "fruitful confession"
  shows "sign reception \<and> \<not> fruitful reception \<and> fruitful confession"
  using assms by metis

lemma necessity_and_the_desire_for_baptism_instantiate_the_freedom_of_the_giver:
  fixes catechumen :: "'case"
    and water willing unable grace :: "'case \<Rightarrow> bool"
    and instituted :: "bool"
  assumes ordinance: "instituted"
    and desire: "willing catechumen"
    and prevented: "unable catechumen"
    and gift: "\<forall>x. willing x \<longrightarrow> unable x \<longrightarrow> grace x"
    and absence: "\<forall>x. unable x \<longrightarrow> \<not> water x"
  shows "instituted \<and> \<not> (\<forall>x. grace x \<longrightarrow> water x)"
proof -
  have given: "grace catechumen" using gift desire prevented by blast
  have absent: "\<not> water catechumen" using absence prevented by blast
  show ?thesis by (rule a_divinely_instituted_means_of_grace_does_not_limit_the_giver_to_that_means[where extraordinary=catechumen and grace=grace and usesMeans=water and instituted=instituted, OF ordinance given absent])
qed

lemma uncertainty_about_the_thiefs_baptism_does_not_remove_the_independent_case_of_valentinian:
  fixes valentinian :: "'person"
    and desired prevented receivedGrace baptized :: "'person \<Rightarrow> bool"
  assumes intention: "desired valentinian"
    and unfulfilled: "prevented valentinian"
    and testimony: "\<forall>p. desired p \<longrightarrow> prevented p \<longrightarrow> receivedGrace p"
    and absence: "\<forall>p. prevented p \<longrightarrow> \<not> baptized p"
  shows "\<exists>p. receivedGrace p \<and> \<not> baptized p"
  using assms by metis

lemma new_baptismal_benefits_are_possible_for_one_whose_guilt_was_already_remitted:
  fixes before after :: "'stage"
    and remitted owesSatisfaction :: "'stage \<Rightarrow> bool"
  assumes already: "remitted before"
    and debt: "owesSatisfaction before"
    and release: "\<not> owesSatisfaction after"
  shows "remitted before \<and> before \<noteq> after"
  using assms by metis

lemma possession_of_a_gift_in_infancy_can_precede_its_free_exercise:
  fixes child :: "'person"
    and gift mature exercises :: "'person \<Rightarrow> bool"
  assumes endowment: "gift child"
    and infancy: "\<not> mature child"
    and agency: "\<forall>p. exercises p \<longrightarrow> mature p"
  shows "gift child \<and> \<not> (\<forall>p. gift p \<longrightarrow> exercises p)"
  using assms by metis

lemma the_same_offering_can_open_heaven_for_recipients_of_either_rite:
  fixes old newEra :: "'history"
    and offering :: "'event"
    and openedBy :: "'history \<Rightarrow> 'event \<Rightarrow> bool"
    and rite :: "'history \<Rightarrow> 'event"
  assumes oldRite: "rite old \<noteq> offering"
    and newRite: "rite newEra \<noteq> offering"
    and counterfactual: "openedBy old offering"
    and passion: "openedBy newEra offering"
  shows "\<exists>e. openedBy old e \<and> openedBy newEra e \<and> rite old \<noteq> e \<and> rite newEra \<noteq> e"
  using assms by metis

lemma the_sacramental_name_faithful_does_not_entail_the_infants_present_act_of_believing:
  fixes infant :: "'person"
    and baptized calledFaithful assents :: "'person \<Rightarrow> bool"
  assumes reception: "baptized infant"
    and usage: "\<forall>p. baptized p \<longrightarrow> calledFaithful p"
    and noAct: "\<not> assents infant"
  shows "calledFaithful infant \<and> \<not> (\<forall>p. calledFaithful p \<longrightarrow> assents p)"
  using assms by metis

lemma the_choice_of_a_common_baptismal_matter_can_avoid_a_barrier_at_a_particular_place:
  fixes place :: "'place"
    and water wine :: "'liquid"
    and available :: "'place \<Rightarrow> 'liquid \<Rightarrow> bool"
    and validMatter :: "'liquid \<Rightarrow> bool"
  assumes waterSupply: "available place water"
    and shortage: "\<not> available place wine"
    and institution: "validMatter water"
    and onlyWater: "\<forall>l. validMatter l \<longrightarrow> l = water"
  shows "(\<exists>l. available place l \<and> validMatter l) \<and> water \<noteq> wine \<and> \<not> validMatter wine"
  using assms by metis

lemma the_enduring_punishment_in_the_baptismal_citation_does_not_entail_the_penalty_of_material_fire:
  fixes child :: "'person"
    and loss fire remorse :: "'penalty"
    and ownConsent actual inherited unbaptized :: "'person \<Rightarrow> bool"
    and imposed :: "'person \<Rightarrow> 'penalty \<Rightarrow> bool"
    and perpetual :: "'penalty \<Rightarrow> bool"
  assumes caseData: "unbaptized child \<and> inherited child \<and> \<not> actual child"
    and action: "\<forall>p. ownConsent p \<longrightarrow> actual p"
    and lossImposed: "imposed child loss"
    and enduring: "perpetual loss"
    and alone: "\<forall>mode. imposed child mode \<longrightarrow> mode = loss \<or> actual child"
    and fireSeparate: "fire \<noteq> loss"
    and remorseSeparate: "remorse \<noteq> loss"
  shows "(\<exists>p. unbaptized p \<and> inherited p \<and> \<not> ownConsent p \<and> (\<exists>mode. imposed p mode \<and> perpetual mode) \<and> \<not> imposed p fire) \<and> \<not> (\<forall>p. (\<exists>mode. imposed p mode \<and> perpetual mode) \<longrightarrow> imposed p fire)"
proof -
 have reading: "\<not> ownConsent child \<and> (\<forall>mode. imposed child mode \<longleftrightarrow> mode = loss) \<and> (\<exists>mode. imposed child mode \<and> perpetual mode) \<and> \<not> imposed child fire \<and> \<not> imposed child remorse"
   by (rule where_original_fault_alone_is_charged_the_loss_of_vision_excludes_material_fire_and_remorse[where child=child and loss=loss and fire=fire and remorse=remorse and ownConsent=ownConsent and actual=actual and inherited=inherited and imposed=imposed and perpetual=perpetual]; use assms in blast)
 show ?thesis using reading caseData by blast
qed

lemma the_two_customs_of_immersion_allow_one_baptism_to_express_more_than_one_mystery:
  fixes single tripleRite :: "'rite"
    and unity persons burial :: "'mystery"
    and baptism triple followsCustom :: "'rite \<Rightarrow> bool"
    and signifies :: "'rite \<Rightarrow> 'mystery \<Rightarrow> bool"
  assumes rites: "baptism single \<and> baptism tripleRite"
    and once: "\<not> triple single"
    and three: "triple tripleRite"
    and localRule: "\<forall>r. followsCustom r \<longrightarrow> triple r"
    and oneSign: "\<forall>r. baptism r \<longrightarrow> \<not> triple r \<longrightarrow> signifies r unity"
    and threeSigns: "\<forall>r. baptism r \<longrightarrow> triple r \<longrightarrow> signifies r persons \<and> signifies r burial"
    and differentMysteries: "persons \<noteq> burial"
  shows "(signifies single unity \<and> signifies tripleRite persons \<and> signifies tripleRite burial) \<and> (\<exists>r. baptism r \<and> \<not> followsCustom r) \<and> \<not> (\<forall>r x y. signifies r x \<longrightarrow> signifies r y \<longrightarrow> x = y)"
proof -
 have localCase: "\<exists>r. baptism r \<and> \<not> followsCustom r"
  by (rule valid_single_immersion_and_local_custom[where single=single and baptism=baptism and followsCustom=followsCustom and triple=triple]; use rites once localRule in blast)
 show ?thesis using localCase rites once three oneSign threeSigns differentMysteries by blast
qed

lemma both_branches_of_the_baptismal_dilemma_require_a_remedy_without_a_second_baptism:
  fixes recipient :: "'case"
    and instantPardon oldDebtReturns debtPersists needsRemedy hasBaptism repeatRite :: "'case \<Rightarrow> bool"
  assumes cases: "instantPardon recipient \<or> \<not> instantPardon recipient"
    and onPardon: "\<forall>p. instantPardon p \<longrightarrow> oldDebtReturns p"
    and onDelay: "\<forall>p. \<not> instantPardon p \<longrightarrow> debtPersists p"
    and returnedDebt: "\<forall>p. oldDebtReturns p \<longrightarrow> needsRemedy p"
    and unforgivenDebt: "\<forall>p. debtPersists p \<longrightarrow> needsRemedy p"
    and givenRite: "hasBaptism recipient"
    and unrepeatable: "\<forall>p. hasBaptism p \<longrightarrow> \<not> repeatRite p"
  shows "(oldDebtReturns recipient \<or> debtPersists recipient) \<and> (needsRemedy recipient \<and> \<not> repeatRite recipient)"
  using assms by blast

lemma on_the_instantaneous_pardon_hypothesis_an_old_debt_can_be_counted_again_after_the_rite:
  fixes priorDeed :: "'deed"
    and instant subsequent :: "'stage"
    and inPast :: "'deed \<Rightarrow> bool"
    and remitted chargeable :: "'deed \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes pastDeed: "inPast priorDeed"
    and breadth: "\<forall>x. inPast x \<longrightarrow> remitted x instant"
    and pardon: "\<forall>x t. remitted x t \<longrightarrow> \<not> chargeable x t"
    and returnUnderHatred: "\<forall>x. remitted x instant \<longrightarrow> chargeable x subsequent"
  shows "(remitted priorDeed instant \<and> \<not> chargeable priorDeed instant \<and> chargeable priorDeed subsequent) \<and> instant \<noteq> subsequent \<and> \<not> (\<forall>x. chargeable x subsequent \<longrightarrow> \<not> inPast x)"
  using assms by metis

lemma when_sincerity_removes_the_impediment_the_same_baptism_can_bear_its_fruit_without_repetition:
  fixes reception conversion :: "'stage"
    and firstRite :: "'rite"
    and held :: "'stage \<Rightarrow> 'rite \<Rightarrow> bool"
    and feigns sincere :: "'stage \<Rightarrow> bool"
    and bearsFruit :: "'stage \<Rightarrow> 'rite \<Rightarrow> bool"
    and repeated :: "'stage \<Rightarrow> bool"
  assumes original: "held reception firstRite"
    and retained: "held conversion firstRite"
    and pretence: "feigns reception"
    and barrier: "\<forall>t. feigns t \<longrightarrow> \<not> bearsFruit t firstRite"
    and reform: "sincere conversion"
    and released: "\<forall>t. held t firstRite \<longrightarrow> sincere t \<longrightarrow> bearsFruit t firstRite"
    and oneRite: "\<forall>t. held t firstRite \<longrightarrow> \<not> repeated t"
  shows "(held reception firstRite \<and> \<not> bearsFruit reception firstRite) \<and> (held conversion firstRite \<and> bearsFruit conversion firstRite \<and> \<not> repeated conversion) \<and> reception \<noteq> conversion"
proof -
 have later: "bearsFruit conversion firstRite" using released retained reform by blast
 have stages: "held reception firstRite \<and> \<not> bearsFruit reception firstRite \<and> bearsFruit conversion firstRite"
   by (rule a_recipient_may_retain_the_outward_baptism_while_its_saving_fruit_is_delayed[where reception=reception and confession=conversion and sign="\<lambda>t. held t firstRite" and feigns=feigns and fruitful="\<lambda>t. bearsFruit t firstRite", OF original pretence barrier later])
 show ?thesis using stages retained oneRite by metis
qed

lemma the_two_readings_of_putting_on_christ_distinguish_conformity_in_grace_and_reception_of_the_sign:
  fixes insincere :: "'person"
    and baptized conforms indwelt outwardClothing :: "'person \<Rightarrow> bool"
  assumes external: "baptized insincere"
    and obstacle: "\<not> indwelt insincere"
    and sign: "\<forall>p. baptized p \<longrightarrow> outwardClothing p"
    and grace: "\<forall>p. conforms p \<longrightarrow> indwelt p"
  shows "(\<forall>p. baptized p \<and> conforms p \<longrightarrow> indwelt p) \<and> (outwardClothing insincere \<and> \<not> conforms insincere) \<and> \<not> (\<forall>p. baptized p \<longrightarrow> indwelt p)"
  using assms by blast

lemma an_impeded_baptism_can_signify_the_good_it_would_bring_in_an_unimpeded_reception:
  fixes blocked unobstructed :: "'case"
    and remission :: "'good"
    and sameRite :: "'case \<Rightarrow> 'case \<Rightarrow> bool"
    and alwaysFeigns :: "'case \<Rightarrow> bool"
    and produces signifies :: "'case \<Rightarrow> 'good \<Rightarrow> bool"
  assumes comparison: "sameRite blocked unobstructed"
    and pretence: "alwaysFeigns blocked"
    and obstruction: "\<forall>s. alwaysFeigns s \<longrightarrow> \<not> produces s remission"
    and normalEffect: "produces unobstructed remission"
    and reading: "\<forall>s t x. sameRite s t \<longrightarrow> produces t x \<longrightarrow> signifies s x"
  shows "(signifies blocked remission \<and> \<not> produces blocked remission) \<and> blocked \<noteq> unobstructed \<and> \<not> (\<forall>s x. signifies s x \<longrightarrow> produces s x)"
  using assms by metis

lemma immediate_immortality_at_baptism_would_remove_the_mortal_contest_and_its_possible_victory:
  fixes present immediateImmortality :: "'state"
    and immortal hasContest wins :: "'state \<Rightarrow> bool"
  assumes mortalCombat: "hasContest present"
    and glorified: "immortal immediateImmortality"
    and absence: "\<forall>s. immortal s \<longrightarrow> \<not> hasContest s"
    and victory: "\<forall>s. wins s \<longrightarrow> hasContest s"
  shows "(\<not> hasContest immediateImmortality \<and> \<not> wins immediateImmortality) \<and> \<not> immortal present \<and> present \<noteq> immediateImmortality"
  using assms by metis

lemma the_motive_to_receive_baptism_for_immediate_ease_differs_from_its_promised_good:
  fixes temporalEase eternalLife :: "'good"
    and perishes promisedUltimate :: "'good \<Rightarrow> bool"
    and takenAsPrice :: "'good \<Rightarrow> bool"
  assumes earthly: "perishes temporalEase"
    and kingdom: "promisedUltimate eternalLife"
    and lasting: "\<forall>g. promisedUltimate g \<longrightarrow> \<not> perishes g"
    and mistakenExpectation: "takenAsPrice temporalEase"
  shows "(takenAsPrice temporalEase \<and> \<not> promisedUltimate temporalEase) \<and> temporalEase \<noteq> eternalLife \<and> \<not> (\<forall>g. takenAsPrice g \<longrightarrow> promisedUltimate g)"
  using assms by metis

lemma the_same_water_can_be_used_in_a_sacramental_washing_and_in_one_without_the_prescribed_words:
  fixes spoken silent :: "'case"
    and liquid :: "'case \<Rightarrow> 'water"
    and washed words sacrament :: "'case \<Rightarrow> bool"
  assumes sameWater: "liquid spoken = liquid silent"
    and twoWashings: "washed spoken \<and> washed silent"
    and difference: "words spoken \<and> \<not> words silent"
    and constitution: "\<forall>x. sacrament x \<longleftrightarrow> washed x \<and> words x"
  shows "(sacrament spoken \<and> \<not> sacrament silent) \<and> \<not> (\<forall>x y. liquid x = liquid y \<longrightarrow> washed x \<longrightarrow> washed y \<longrightarrow> (sacrament x \<longleftrightarrow> sacrament y))"
  using assms by blast

lemma accepting_either_baptismal_invocation_in_nicholass_case_excludes_a_second_baptism_on_either_ground:
  fixes recipient :: "'person"
    and namedTrinity namedChrist received mayRepeat :: "'person \<Rightarrow> bool"
  assumes report: "namedTrinity recipient \<or> namedChrist recipient"
    and firstForm: "\<forall>p. namedTrinity p \<longrightarrow> received p"
    and secondForm: "\<forall>p. namedChrist p \<longrightarrow> received p"
    and oneBaptism: "\<forall>p. received p \<longrightarrow> \<not> mayRepeat p"
  shows "received recipient \<and> \<not> mayRepeat recipient \<and> \<not> (namedChrist recipient \<and> mayRepeat recipient)"
  using assms by blast

lemma naming_the_anointed_can_signify_each_person_without_pronouncing_each_personal_name:
  fixes son father spirit :: "'person"
    and spoken indicated anointed anointer instrument :: "'person \<Rightarrow> bool"
  assumes utterance: "\<forall>p. spoken p \<longleftrightarrow> p = son"
    and distinct: "father \<noteq> son \<and> spirit \<noteq> son"
    and subject: "anointed son"
    and agent: "anointer father"
    and unction: "instrument spirit"
    and subjectRule: "\<forall>x. anointed x \<longrightarrow> indicated x"
    and agentRule: "\<forall>x. anointer x \<longrightarrow> indicated x"
    and meansRule: "\<forall>x. instrument x \<longrightarrow> indicated x"
  shows "(indicated son \<and> indicated father \<and> indicated spirit) \<and> (spoken son \<and> \<not> spoken father \<and> \<not> spoken spirit) \<and> \<not> (\<forall>p. indicated p \<longrightarrow> spoken p)"
proof -
 note three = the_name_of_the_anointed_can_indicate_three_distinct_personal_roles[where son=son and father=father and spirit=spirit and indicated=indicated and anointed=anointed and anointer=anointer and instrument=instrument, OF subject agent unction subjectRule agentRule meansRule]
 show ?thesis using three utterance distinct by blast
qed

lemma ambroses_warning_about_three_names_is_restricted_by_lombard_to_absence_of_baptismal_intention:
  fixes empty sincere :: "'act"
    and fullExterior mistaken intendsBaptism valid :: "'act \<Rightarrow> bool"
  assumes forms: "fullExterior empty \<and> fullExterior sincere"
    and error: "mistaken empty \<and> mistaken sincere"
    and intentions: "\<not> intendsBaptism empty \<and> intendsBaptism sincere"
    and necessary: "\<forall>x. valid x \<longrightarrow> intendsBaptism x"
    and sufficient: "\<forall>x. fullExterior x \<longrightarrow> intendsBaptism x \<longrightarrow> valid x"
  shows "(mistaken empty \<and> \<not> valid empty) \<and> (mistaken sincere \<and> valid sincere) \<and> \<not> (\<forall>x. mistaken x \<longrightarrow> \<not> valid x) \<and> \<not> (\<forall>x. fullExterior x \<longrightarrow> valid x)"
  using assms by blast

lemma the_singular_invocation_can_name_each_person_while_the_plural_departs_from_the_prescribed_form:
  fixes singular plural :: "'rite"
    and threePersonalNames oneInvocation preservesForm valid :: "'rite \<Rightarrow> bool"
  assumes persons: "threePersonalNames singular \<and> threePersonalNames plural"
    and number: "oneInvocation singular \<and> \<not> oneInvocation plural"
    and ritualForm: "\<forall>x. threePersonalNames x \<longrightarrow> (preservesForm x \<longleftrightarrow> oneInvocation x)"
    and essential: "\<forall>x. valid x \<longrightarrow> preservesForm x"
  shows "(preservesForm singular \<and> \<not> preservesForm plural) \<and> \<not> valid plural \<and> \<not> (\<forall>x. threePersonalNames x \<longrightarrow> preservesForm x)"
  using assms by blast

lemma naming_father_or_spirit_can_designate_all_three_persons_through_their_distinct_relations:
  fixes father son spirit :: "'person"
    and indicates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and sonOf breathOf proceedsFrom spiritOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes selfName: "\<forall>p. indicates p p"
    and generation: "sonOf son father"
    and breath: "breathOf spirit father"
    and procession: "proceedsFrom spirit father"
    and belonging: "spiritOf spirit son"
    and fatherMeaning: "\<forall>p q. sonOf q p \<or> breathOf q p \<longrightarrow> indicates p q"
    and spiritMeaning: "\<forall>p q. proceedsFrom p q \<or> spiritOf p q \<longrightarrow> indicates p q"
  shows "(indicates father father \<and> indicates father son \<and> indicates father spirit) \<and> (indicates spirit father \<and> indicates spirit son \<and> indicates spirit spirit)"
  using assms by blast

lemma the_thiefs_confession_during_punishment_can_reach_the_measure_of_witness_without_becoming_the_cause_of_his_sentence:
  fixes thief :: "'person"
    and punishedForCrime punishedForChrist confessesDuring witnessMeasure :: "'person \<Rightarrow> bool"
  assumes crime: "punishedForCrime thief"
    and causeRule: "\<forall>p. punishedForCrime p \<longrightarrow> \<not> punishedForChrist p"
    and confession: "confessesDuring thief"
    and weight: "witnessMeasure thief"
  shows "(confessesDuring thief \<and> \<not> punishedForChrist thief) \<and> \<not> (\<forall>p. witnessMeasure p \<longrightarrow> punishedForChrist p)"
  using assms by metis

lemma the_promised_paradise_and_the_cause_of_the_thiefs_execution_leave_his_prior_water_baptism_undetermined:
  fixes thief :: "'person"
    and punishedForCrime punishedForChrist confessesDuring witnessMeasure :: "'person \<Rightarrow> bool"
    and valentinian :: "'person"
    and desired prevented receivedGrace baptized :: "'person \<Rightarrow> bool"
  assumes crime: "punishedForCrime thief"
    and causeRule: "\<forall>p. punishedForCrime p \<longrightarrow> \<not> punishedForChrist p"
    and confession: "confessesDuring thief"
    and weight: "witnessMeasure thief"
    and promise: "receivedGrace thief"
    and different: "thief \<noteq> valentinian"
    and intention: "desired valentinian"
    and blocked: "prevented valentinian"
    and testimony: "\<forall>p. desired p \<longrightarrow> prevented p \<longrightarrow> receivedGrace p"
    and absence: "\<forall>p. prevented p \<longrightarrow> \<not> baptized p"
  shows "(receivedGrace thief \<and> confessesDuring thief \<and> \<not> punishedForChrist thief) \<and> (\<exists>recorded::'person \<Rightarrow> bool. \<exists>unrecorded::'person \<Rightarrow> bool. recorded thief \<and> \<not> unrecorded thief \<and> (\<forall>p. p \<noteq> thief \<longrightarrow> (recorded p \<longleftrightarrow> unrecorded p)) \<and> \<not> recorded valentinian \<and> \<not> unrecorded valentinian) \<and> (\<exists>p. receivedGrace p \<and> \<not> baptized p)"
proof -
 note cause = the_thiefs_confession_during_punishment_can_reach_the_measure_of_witness_without_becoming_the_cause_of_his_sentence[where thief=thief and punishedForCrime=punishedForCrime and punishedForChrist=punishedForChrist and confessesDuring=confessesDuring and witnessMeasure=witnessMeasure, OF crime causeRule confession weight]
 note witness = uncertainty_about_the_thiefs_baptism_does_not_remove_the_independent_case_of_valentinian[where valentinian=valentinian and desired=desired and prevented=prevented and receivedGrace=receivedGrace and baptized=baptized, OF intention blocked testimony absence]
 have missing: "\<not> baptized valentinian" using absence blocked by blast
 have histories: "\<exists>f g. f thief \<and> \<not> g thief \<and> (\<forall>p. p \<noteq> thief \<longrightarrow> (f p \<longleftrightarrow> g p)) \<and> \<not> f valentinian \<and> \<not> g valentinian"
  apply (rule exI[of _ "\<lambda>p. p = thief \<or> baptized p"])
  apply (rule exI[of _ "\<lambda>p. p \<noteq> thief \<and> baptized p"])
  using different missing by auto
 show ?thesis using cause promise histories witness by blast
qed

lemma the_martyr_exception_refutes_a_universal_water_requirement_while_further_evidence_is_needed_for_the_prevented_nonmartyr:
  fixes martyr prevented :: "'person"
    and water diesForFaith devotion :: "'person \<Rightarrow> bool"
  assumes noWater: "\<not> water martyr \<and> \<not> water prevented"
    and blood: "diesForFaith martyr"
    and other: "\<not> diesForFaith prevented"
    and will: "devotion prevented"
  shows "\<exists>narrower::'person \<Rightarrow> bool. \<exists>extended::'person \<Rightarrow> bool. (narrower martyr \<and> extended martyr) \<and> (\<not> (\<forall>p. narrower p \<longrightarrow> water p) \<and> \<not> (\<forall>p. extended p \<longrightarrow> water p)) \<and> (\<not> narrower prevented \<and> extended prevented)"
proof -
 let ?narrow = "\<lambda>p. water p \<or> diesForFaith p"
 let ?extended = "\<lambda>p. ?narrow p \<or> devotion p"
 show ?thesis
  apply (rule exI[of _ ?narrow])
  apply (rule exI[of _ ?extended])
  using assms by blast
qed

lemma the_masters_time_qualification_to_the_catechumen_rule_changes_its_verdict_on_the_willing_adult_prevented_without_martyrdom:
  fixes martyr prevented :: "'person"
    and water diesForFaith devotion catechumen able saved :: "'person \<Rightarrow> bool"
  assumes noWater: "\<not> water martyr \<and> \<not> water prevented"
    and blood: "diesForFaith martyr"
    and other: "\<not> diesForFaith prevented"
    and will: "devotion prevented"
    and preparation: "catechumen prevented"
    and unable: "\<not> able prevented"
    and gift: "\<forall>p. catechumen p \<longrightarrow> devotion p \<longrightarrow> \<not> able p \<longrightarrow> saved p"
  shows "(saved prevented \<and> \<not> (\<forall>p. catechumen p \<longrightarrow> \<not> water p \<longrightarrow> saved p \<longrightarrow> diesForFaith p)) \<and> (\<exists>narrower::'person \<Rightarrow> bool. \<exists>extended::'person \<Rightarrow> bool. (narrower martyr \<and> extended martyr) \<and> (\<not> (\<forall>p. narrower p \<longrightarrow> water p) \<and> \<not> (\<forall>p. extended p \<longrightarrow> water p)) \<and> (\<not> narrower prevented \<and> extended prevented))"
proof -
 note comparison = the_martyr_exception_refutes_a_universal_water_requirement_while_further_evidence_is_needed_for_the_prevented_nonmartyr[where martyr=martyr and prevented=prevented and water=water and diesForFaith=diesForFaith and devotion=devotion, OF noWater blood other will]
 have savedHere: "saved prevented" using preparation will unable gift by blast
 show ?thesis using savedHere preparation noWater other comparison by blast
qed

lemma the_two_readings_of_rebirth_in_john_distinguish_the_despisers_opportunity_and_the_prevented_persons_regeneration:
  fixes prevented despiser :: "'person"
    and water willing unable contempt reborn enters :: "'person \<Rightarrow> bool"
    and instituted :: "bool"
  assumes ordinance: "instituted"
    and desire: "willing prevented"
    and blocked: "unable prevented"
    and grace: "\<forall>p. willing p \<longrightarrow> unable p \<longrightarrow> enters p"
    and absence: "\<forall>p. unable p \<longrightarrow> \<not> water p"
    and refusal: "contempt despiser \<and> \<not> unable despiser"
    and precept: "\<forall>p. contempt p \<longrightarrow> \<not> unable p \<longrightarrow> \<not> enters p"
    and regeneration: "\<forall>p. enters p \<longrightarrow> reborn p"
  shows "(\<not> enters despiser \<and> (enters prevented \<and> reborn prevented \<and> \<not> water prevented)) \<and> (instituted \<and> \<not> (\<forall>p. enters p \<longrightarrow> water p)) \<and> prevented \<noteq> despiser"
proof -
 note counter = necessity_and_the_desire_for_baptism_instantiate_the_freedom_of_the_giver[where catechumen=prevented and water=water and willing=willing and unable=unable and grace=enters and instituted=instituted, OF ordinance desire blocked grace absence]
 have admitted: "enters prevented" using desire blocked grace by blast
 have excluded: "\<not> enters despiser" using precept refusal by blast
 show ?thesis using admitted excluded regeneration blocked absence counter by blast
qed

lemma calling_water_blood_and_penance_baptisms_for_a_common_effect_does_not_make_three_celebrations_of_the_water_rite:
  fixes washing martyrdom penance :: "'mode"
    and hasWater hasWords cleanses namedBaptism strictRite :: "'mode \<Rightarrow> bool"
  assumes washingSign: "strictRite washing"
    and matter: "\<forall>m. strictRite m \<longrightarrow> hasWater m \<and> hasWords m"
    and differentMeans: "\<not> hasWater martyrdom \<and> \<not> hasWater penance"
    and gifts: "cleanses washing \<and> cleanses martyrdom \<and> cleanses penance"
    and extended: "\<forall>m. cleanses m \<longrightarrow> namedBaptism m"
  shows "(namedBaptism washing \<and> namedBaptism martyrdom \<and> namedBaptism penance) \<and> (strictRite washing \<and> \<not> strictRite martyrdom \<and> \<not> strictRite penance) \<and> \<not> (\<forall>m. namedBaptism m \<longrightarrow> strictRite m)"
  using assms by metis

lemma cornelius_and_simon_witness_opposite_directions_of_separation_between_the_visible_rite_and_the_inward_gift:
  fixes corneliusBefore corneliusAfter simon :: "'stage"
    and washed inner profits commanded :: "'stage \<Rightarrow> bool"
  assumes priorGift: "inner corneliusBefore \<and> \<not> washed corneliusBefore"
    and precedes: "washed corneliusAfter \<and> commanded corneliusAfter"
    and simonCase: "washed simon \<and> \<not> inner simon"
    and fruit: "\<forall>s. profits s \<longrightarrow> inner s"
    and gift: "\<forall>s. inner s \<longrightarrow> profits s"
  shows "(profits corneliusBefore \<and> \<not> washed corneliusBefore \<and> washed corneliusAfter \<and> commanded corneliusAfter) \<and> (washed simon \<and> \<not> profits simon) \<and> (\<not> (\<forall>s. washed s \<longrightarrow> inner s) \<and> \<not> (\<forall>s. inner s \<longrightarrow> washed s))"
  using assms by blast

lemma the_exemption_from_exterior_lament_does_not_remove_the_hearts_profession_or_the_masters_requirement_of_interior_sorrow:
  fixes convert :: "'person"
    and adult renewed publicLament inwardSorrow heartfeltProfession :: "'person \<Rightarrow> bool"
  assumes caseGiven: "adult convert \<and> renewed convert \<and> \<not> publicLament convert"
    and profession: "\<forall>p. adult p \<longrightarrow> renewed p \<longrightarrow> heartfeltProfession p"
    and interior: "\<forall>p. adult p \<longrightarrow> renewed p \<longrightarrow> inwardSorrow p"
  shows "(heartfeltProfession convert \<and> inwardSorrow convert \<and> \<not> publicLament convert) \<and> \<not> (\<forall>p. adult p \<longrightarrow> \<not> publicLament p \<longrightarrow> \<not> renewed p) \<and> \<not> (\<forall>p. inwardSorrow p \<longrightarrow> publicLament p)"
  using assms by metis

lemma ecclesial_recognition_after_baptism_can_be_new_while_the_already_justified_person_was_inside_in_the_divine_judgment:
  fixes before after :: "'stage"
    and justified washed divineRecognition churchRecognition :: "'stage \<Rightarrow> bool"
  assumes faith: "justified before \<and> justified after"
    and difference: "\<not> washed before \<and> washed after"
    and divine: "\<forall>s. justified s \<longrightarrow> divineRecognition s"
    and rite: "\<forall>s. washed s \<longrightarrow> churchRecognition s"
    and publicBoundary: "\<not> churchRecognition before"
  shows "(divineRecognition before \<and> \<not> churchRecognition before) \<and> (divineRecognition after \<and> churchRecognition after) \<and> before \<noteq> after \<and> \<not> (\<forall>s. divineRecognition s \<longrightarrow> churchRecognition s)"
  using assms by metis

lemma the_same_washing_can_signify_a_prior_remission_and_cause_the_release_of_a_still_outstanding_debt:
  fixes before after :: "'stage"
    and priorPardon release :: "'good"
    and remitted owesSatisfaction :: "'stage \<Rightarrow> bool"
    and signifies newlyGives :: "'good \<Rightarrow> bool"
  assumes past: "remitted before"
    and debt: "owesSatisfaction before"
    and waived: "\<not> owesSatisfaction after"
    and previousSign: "signifies priorPardon"
    and priorGood: "remitted before \<longrightarrow> \<not> newlyGives priorPardon"
    and releaseRule: "owesSatisfaction before \<longrightarrow> \<not> owesSatisfaction after \<longrightarrow> newlyGives release"
    and effectRule: "\<forall>g. newlyGives g \<longrightarrow> signifies g"
  shows "(signifies priorPardon \<and> \<not> newlyGives priorPardon) \<and> (signifies release \<and> newlyGives release) \<and> priorPardon \<noteq> release \<and> before \<noteq> after \<and> \<not> (\<forall>g. signifies g \<longrightarrow> newlyGives g)"
proof -
 note stages = new_baptismal_benefits_are_possible_for_one_whose_guilt_was_already_remitted[where before=before and after=after and remitted=remitted and owesSatisfaction=owesSatisfaction, OF past debt waived]
 have prior: "\<not> newlyGives priorPardon" using priorGood stages by blast
 have present: "newlyGives release" using releaseRule debt waived by blast
 show ?thesis using stages prior present previousSign effectRule by auto
qed

lemma even_with_the_same_words_and_the_same_water_the_washing_still_distinguishes_a_baptism_from_merely_naming_its_material:
  fixes baptism silent noWashing :: "'case"
    and liquid :: "'case \<Rightarrow> 'water"
    and washed words sacrament :: "'case \<Rightarrow> bool"
  assumes shared: "liquid baptism = liquid silent"
    and again: "liquid baptism = liquid noWashing"
    and washedTwice: "washed baptism \<and> washed silent"
    and spoke: "words baptism \<and> \<not> words silent"
    and spokenAgain: "words noWashing"
    and noAct: "\<not> washed noWashing"
    and constitution: "\<forall>x. sacrament x \<longleftrightarrow> (washed x \<and> words x)"
  shows "(sacrament baptism \<and> \<not> sacrament silent \<and> \<not> sacrament noWashing) \<and> \<not> (\<forall>x y. liquid x = liquid y \<longrightarrow> washed x \<longrightarrow> washed y \<longrightarrow> (sacrament x \<longleftrightarrow> sacrament y)) \<and> \<not> (\<forall>x y. liquid x = liquid y \<longrightarrow> words x \<longrightarrow> words y \<longrightarrow> (sacrament x \<longleftrightarrow> sacrament y))"
proof -
 note wordCase = the_same_water_can_be_used_in_a_sacramental_washing_and_in_one_without_the_prescribed_words[where spoken=baptism and silent=silent and liquid=liquid and washed=washed and words=words and sacrament=sacrament, OF shared washedTwice spoke constitution]
 have absent: "\<not> sacrament noWashing" using noAct constitution by blast
 show ?thesis using wordCase absent again spoke spokenAgain by blast
qed

lemma augustines_infant_example_assigns_belief_to_the_churchs_act_of_presentation_without_requiring_the_child_to_make_that_confession:
  fixes infant presenter :: "'person"
    and baptized calledFaithful believes professes :: "'person \<Rightarrow> bool"
    and presentsFor :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and cleansed :: "'person \<Rightarrow> bool"
  assumes reception: "baptized infant"
    and usage: "\<forall>p. baptized p \<longrightarrow> calledFaithful p"
    and noAssent: "\<not> believes infant"
    and noProfession: "\<not> professes infant"
    and presentation: "presentsFor presenter infant"
    and faith: "believes presenter"
    and promised: "\<forall>x y. believes x \<longrightarrow> presentsFor x y \<longrightarrow> baptized y \<longrightarrow> cleansed y"
  shows "(calledFaithful infant \<and> cleansed infant \<and> \<not> believes infant \<and> \<not> professes infant) \<and> (\<exists>p. presentsFor p infant \<and> believes p \<and> p \<noteq> infant) \<and> \<not> (\<forall>p. cleansed p \<longrightarrow> professes p)"
proof -
 note title = the_sacramental_name_faithful_does_not_entail_the_infants_present_act_of_believing[where infant=infant and baptized=baptized and calledFaithful=calledFaithful and assents=believes, OF reception usage noAssent]
 have wash: "cleansed infant" using promised faith presentation reception by blast
 show ?thesis using title wash noAssent noProfession faith presentation by blast
qed

end
