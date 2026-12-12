theory Lombard_Growth_And_Temptation_Arguments
  imports Lombard_Rib_And_Immortality_Arguments
begin

lemma the_unused_power_to_generate_is_compatible_with_either_reason_for_delay:
  fixes garden :: "'course"
    and capable used expelled waits :: "'course \<Rightarrow> bool"
  assumes power: "capable garden"
    and reasons: "expelled garden \<or> waits garden"
    and ends: "\<forall>c. expelled c \<longrightarrow> \<not> used c"
    and delay: "\<forall>c. waits c \<longrightarrow> \<not> used c"
  shows "capable garden \<and> \<not> used garden"
  using assms by metis

lemma experience_of_painful_hunger_is_unnecessary_for_a_natural_need_for_food:
  fixes innocence :: "'state"
    and moderate needsFood timely distress :: "'state \<Rightarrow> bool"
  assumes appetite: "moderate innocence"
    and need: "\<forall>s. moderate s \<longrightarrow> needsFood s"
    and obedience: "timely innocence"
    and prevention: "\<forall>s. timely s \<longrightarrow> \<not> distress s"
  shows "needsFood innocence \<and> \<not> (\<forall>s. needsFood s \<longrightarrow> distress s)"
  using assms by metis

lemma ignorance_as_a_penalty_requires_lack_of_knowledge_that_is_due:
  fixes child :: "'subject"
    and lesson :: "'truth"
    and knows due penal :: "'subject \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes unlearned: "\<not> knows child lesson"
    and development: "\<not> due child lesson"
    and privation: "\<forall>p t. penal p t \<longrightarrow> due p t \<and> \<not> knows p t"
  shows "\<not> penal child lesson \<and> \<not> (\<forall>p t. \<not> knows p t \<longrightarrow> penal p t)"
  using assms by metis

lemma the_permitted_instrument_of_a_temptation_need_not_be_its_rational_author:
  fixes devil serpent :: "'being"
    and speaksThrough :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and rational authors :: "'being \<Rightarrow> bool"
  assumes instrument: "speaksThrough devil serpent"
    and animal: "\<not> rational serpent"
    and authorship: "\<forall>x. authors x \<longrightarrow> rational x"
  shows "speaksThrough devil serpent \<and> \<not> authors serpent"
  using assms by metis

lemma an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted:
  fixes hearer :: "'person"
    and suggested consents guiltyOfAssent :: "'person \<Rightarrow> bool"
  assumes enemy: "suggested hearer"
    and resists: "\<not> consents hearer"
    and rule: "\<forall>p. guiltyOfAssent p \<longrightarrow> consents p"
  shows "\<not> guiltyOfAssent hearer \<and> \<not> (\<forall>p. suggested p \<longrightarrow> guiltyOfAssent p)"
  using assms by metis

lemma an_unassisted_fall_without_either_mode_of_recovery_is_irremediable:
  fixes devil :: "'being"
    and repaired selfRepair aided :: "'being \<Rightarrow> bool"
  assumes ways: "\<forall>x. repaired x \<longrightarrow> selfRepair x \<or> aided x"
    and powerless: "\<not> selfRepair devil"
    and unaided: "\<not> aided devil"
  shows "\<not> repaired devil"
  using assms by metis

lemma an_obedient_choice_unites_preservation_of_a_present_good_with_attainment_of_a_promised_good:
  fixes present future :: "'good"
    and possessed retained attained :: "'good \<Rightarrow> bool"
    and obeys :: "bool"
  assumes given: "possessed present"
    and promised: "\<not> possessed future"
    and keeping: "obeys \<longrightarrow> retained present"
    and reward: "obeys \<longrightarrow> attained future"
  shows "present \<noteq> future \<and> (obeys \<longrightarrow> retained present \<and> attained future)"
  using assms by metis

lemma surviving_angels_and_universal_human_loss_give_different_conditions_for_restoration:
  fixes standing :: "'creature"
    and angel human lost :: "'creature \<Rightarrow> bool"
  assumes persevered: "angel standing \<and> \<not> lost standing"
    and fallenRace: "\<forall>p. human p \<longrightarrow> lost p"
  shows "\<not> (\<forall>p. angel p \<longrightarrow> lost p) \<and> \<not> (\<exists>p. human p \<and> \<not> lost p)"
  using assms by metis

lemma doubting_the_divine_warning_relinquishes_assent_before_explicit_denial:
  fixes warning hesitation denial :: "'utterance"
    and affirms rejects :: "'utterance \<Rightarrow> bool"
  assumes divine: "affirms warning"
    and doubts: "\<not> affirms hesitation"
    and openQuestion: "\<not> rejects hesitation"
    and serpent: "rejects denial"
  shows "warning \<noteq> hesitation \<and> hesitation \<noteq> denial \<and> (\<exists>u. \<not> affirms u \<and> \<not> rejects u)"
  using assms by metis

lemma small_newborn_animals_with_immediate_use_of_limbs_defeat_an_inference_from_size_alone:
  fixes young :: "'creature"
    and small walksAtBirth :: "'creature \<Rightarrow> bool"
  assumes size: "small young"
    and motion: "walksAtBirth young"
  shows "(\<exists>x. small x \<and> walksAtBirth x) \<and> \<not> (\<forall>x. small x \<longrightarrow> \<not> walksAtBirth x)"
  using assms by metis

lemma the_womans_belief_in_a_created_power_of_speech_does_not_identify_the_serpents_actual_speaker:
  fixes createdVoice tempter :: "'cause"
    and considered actual :: "'cause \<Rightarrow> bool"
  assumes expectation: "considered createdVoice"
    and account: "actual tempter"
    and different: "createdVoice \<noteq> tempter"
    and unique: "\<forall>a b. actual a \<longrightarrow> actual b \<longrightarrow> a = b"
  shows "\<not> actual createdVoice \<and> \<not> (\<forall>a. considered a \<longrightarrow> actual a)"
  using assms by metis

lemma the_first_human_speakers_can_learn_without_having_first_learned_from_a_human_teacher:
  fixes first :: "'person"
    and hasSpeech canSpeak :: "'person \<Rightarrow> bool"
    and alreadyTaught teacherAvailable canLearn :: "'person \<Rightarrow> bool"
  assumes created: "hasSpeech first"
    and expression: "\<forall>p. hasSpeech p \<longrightarrow> canSpeak p"
    and education: "\<forall>p. hasSpeech p \<longrightarrow> teacherAvailable p \<longrightarrow> canLearn p"
    and firstPair: "\<not> alreadyTaught first"
  shows "canSpeak first \<and> (teacherAvailable first \<longrightarrow> canLearn first) \<and> \<not> (\<forall>p. canSpeak p \<longrightarrow> alreadyTaught p)"
  using assms by blast

lemma translation_by_change_without_death_leaves_successive_and_simultaneous_dates_open:
  fixes parentReady childReady :: "nat"
    and parentChange childChange diesParent diesChild :: "nat \<Rightarrow> bool"
  assumes maturity: "parentReady < childReady"
    and early: "parentChange parentReady"
    and waiting: "parentChange childReady"
    and children: "childChange childReady"
    and parentLife: "\<forall>n. parentChange n \<longrightarrow> \<not> diesParent n"
    and childLife: "\<forall>n. childChange n \<longrightarrow> \<not> diesChild n"
  shows "(\<exists>m n. m < n \<and> parentChange m \<and> childChange n \<and> \<not> diesParent m \<and> \<not> diesChild n) \<and> (\<exists>n. parentChange n \<and> childChange n \<and> \<not> diesParent n \<and> \<not> diesChild n)"
  using assms by blast

lemma the_good_envied_in_humanity_is_an_attainable_good_even_before_its_attainment:
  fixes endState :: "'good"
    and attainable alreadyHeld envied lostByPride :: "'good \<Rightarrow> bool"
  assumes ascent: "attainable endState"
    and prospect: "\<not> alreadyHeld endState"
    and fall: "lostByPride endState"
    and comparison: "\<forall>g. lostByPride g \<longrightarrow> attainable g \<longrightarrow> envied g"
  shows "(lostByPride endState \<and> envied endState \<and> \<not> alreadyHeld endState) \<and> \<not> (\<forall>g. envied g \<longrightarrow> alreadyHeld g)"
  using assms by blast

lemma the_womans_qualified_warning_is_an_occasion_for_the_serpents_denial_without_itself_making_the_denial:
  fixes warning hesitation denial :: "'utterance"
    and affirms rejects heard givesOccasion :: "'utterance \<Rightarrow> bool"
  assumes divine: "affirms warning"
    and hesitant: "\<not> affirms hesitation"
    and undecided: "\<not> rejects hesitation"
    and negation: "rejects denial"
    and response: "heard hesitation"
    and premise: "\<forall>u. heard u \<longrightarrow> \<not> affirms u \<longrightarrow> givesOccasion u"
  shows "(givesOccasion hesitation \<and> \<not> rejects hesitation) \<and> warning \<noteq> hesitation \<and> hesitation \<noteq> denial \<and> \<not> (\<forall>u. givesOccasion u \<longrightarrow> rejects u)"
proof -
 have voices: "warning \<noteq> hesitation \<and> hesitation \<noteq> denial \<and> (\<exists>u. \<not> affirms u \<and> \<not> rejects u)"
   by (rule doubting_the_divine_warning_relinquishes_assent_before_explicit_denial[where warning=warning and hesitation=hesitation and denial=denial and affirms=affirms and rejects=rejects, OF divine hesitant undecided negation])
 show ?thesis using voices hesitant undecided response premise by blast
qed

lemma the_denial_of_the_threat_and_the_two_promises_concern_three_different_claims_about_one_eating:
  fixes eating :: "'act"
    and death likeness knowledge :: "'outcome"
    and denied promised :: "'act \<Rightarrow> 'outcome \<Rightarrow> bool"
  assumes threat: "denied eating death"
    and first: "promised eating likeness"
    and second: "promised eating knowledge"
    and different: "likeness \<noteq> knowledge"
    and contrary: "\<forall>act item. denied act item \<longrightarrow> \<not> promised act item"
  shows "(death \<noteq> likeness \<and> death \<noteq> knowledge \<and> likeness \<noteq> knowledge) \<and> (\<exists>x y. x \<noteq> y \<and> promised eating x \<and> promised eating y) \<and> \<not> promised eating death"
  using assms by metis

lemma the_three_inducements_at_genesis_do_not_require_three_outward_acts_or_a_monetary_object_for_avarice:
  fixes eating :: "'act"
    and food rank knowledge :: "'object"
    and proposed :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
    and gluttonous vainglorious excessiveAcquisition avaricious monetary :: "'object \<Rightarrow> bool"
  assumes three: "proposed eating food \<and> proposed eating rank \<and> proposed eating knowledge"
    and appetite: "gluttonous food"
    and glory: "vainglorious rank"
    and acquisition: "excessiveAcquisition knowledge"
    and wide: "\<forall>item. excessiveAcquisition item \<longrightarrow> avaricious item"
    and immaterial: "\<not> monetary knowledge"
  shows "(\<exists>x. proposed eating x \<and> gluttonous x) \<and> (\<exists>x. proposed eating x \<and> vainglorious x) \<and> (\<exists>x. proposed eating x \<and> avaricious x \<and> \<not> monetary x) \<and> \<not> (\<forall>x. avaricious x \<longrightarrow> monetary x)"
  using assms by blast

lemma the_lightness_of_the_external_impulse_is_consistent_with_a_fittingness_for_aid_from_another:
  fixes first other :: "'person"
    and severity :: "'person \<Rightarrow> nat"
    and slighter :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and externallyPrompted fittingAid :: "'person \<Rightarrow> bool"
  assumes lesser: "slighter first other"
    and comparison: "\<forall>p q. slighter p q \<longrightarrow> severity q < severity p"
    and occasion: "externallyPrompted first"
    and remedy: "\<forall>p. externallyPrompted p \<longrightarrow> fittingAid p"
  shows "(severity other < severity first \<and> fittingAid first) \<and> \<not> (\<forall>p q. severity q < severity p \<longrightarrow> \<not> fittingAid p)"
  using assms by blast

lemma restoration_of_some_humans_can_replenish_the_company_of_angels_without_restoring_the_fallen_angels:
  fixes standing restored fallen :: "'creature"
    and angel human lost repaired joinsCompany :: "'creature \<Rightarrow> bool"
  assumes faithful: "angel standing \<and> \<not> lost standing"
    and humanFall: "\<forall>x. human x \<longrightarrow> lost x"
    and recipient: "human restored \<and> repaired restored"
    and desertion: "angel fallen \<and> lost fallen"
    and sentence: "\<forall>x. angel x \<longrightarrow> lost x \<longrightarrow> \<not> repaired x"
    and promise: "\<forall>x. human x \<longrightarrow> repaired x \<longrightarrow> joinsCompany x"
  shows "(\<not> (\<forall>x. angel x \<longrightarrow> lost x) \<and> \<not> (\<exists>x. human x \<and> \<not> lost x)) \<and> (lost restored \<and> joinsCompany restored \<and> \<not> repaired fallen) \<and> restored \<noteq> fallen"
proof -
 have populations: "\<not> (\<forall>x. angel x \<longrightarrow> lost x) \<and> \<not> (\<exists>x. human x \<and> \<not> lost x)"
   by (rule surviving_angels_and_universal_human_loss_give_different_conditions_for_restoration[where standing=standing and angel=angel and human=human and lost=lost, OF faithful humanFall])
 show ?thesis using populations humanFall recipient desertion sentence promise by metis
qed

lemma the_objection_to_innocent_generation_requires_that_disorder_accompany_every_possible_exercise_of_the_power:
  fixes garden :: "'course"
    and generation ordered disordered stain :: "'course \<Rightarrow> bool"
  assumes proposed: "generation garden \<and> ordered garden"
    and obedience: "\<forall>c. ordered c \<longrightarrow> \<not> disordered c"
    and stainRequires: "\<forall>c. stain c \<longrightarrow> disordered c"
  shows "(generation garden \<and> \<not> disordered garden \<and> \<not> stain garden) \<and> \<not> (\<forall>c. generation c \<longrightarrow> stain c)"
  using assms by metis

lemma smallness_at_birth_does_not_choose_between_immediate_function_and_later_development:
  fixes rapid smallActive gradual :: "'course"
    and young :: "'creature"
    and small uses :: "'creature \<Rightarrow> bool"
    and adultSoon functionalSoon :: "'course \<Rightarrow> bool"
  assumes youngSize: "small young"
    and motion: "uses young"
    and firstReading: "adultSoon rapid \<and> functionalSoon rapid"
    and secondReading: "\<not> adultSoon smallActive \<and> functionalSoon smallActive"
    and thirdReading: "\<not> adultSoon gradual \<and> \<not> functionalSoon gradual"
  shows "(rapid \<noteq> smallActive \<and> smallActive \<noteq> gradual \<and> rapid \<noteq> gradual) \<and> \<not> (\<forall>c. \<not> adultSoon c \<longrightarrow> \<not> functionalSoon c) \<and> \<not> (\<forall>x. small x \<longrightarrow> \<not> uses x)"
proof -
 note animal = small_newborn_animals_with_immediate_use_of_limbs_defeat_an_inference_from_size_alone[where young=young and small=small and walksAtBirth=uses, OF youngSize motion]
 show ?thesis using animal firstReading secondReading thirdReading by blast
qed

lemma an_age_appropriate_action_can_be_available_to_a_newborn_without_unrestricted_use_of_its_limbs:
  fixes feeding adultTask :: "'act"
    and fitting ordered feasible :: "'act \<Rightarrow> bool"
  assumes sustenance: "fitting feeding"
    and willing: "\<forall>x. fitting x \<longrightarrow> ordered x"
    and rectitude: "\<forall>x. ordered x \<longrightarrow> feasible x"
    and laterTask: "\<not> feasible adultTask"
  shows "(feasible feeding \<and> \<not> feasible adultTask) \<and> \<not> fitting adultTask \<and> feeding \<noteq> adultTask \<and> \<not> (\<forall>x. feasible x)"
  using assms by metis

lemma the_earlier_stage_can_lack_a_later_lesson_without_the_obscuration_of_knowledge_due_at_its_own_time:
  fixes infant later :: "'stage"
    and lesson :: "'truth"
    and knows due penal :: "'stage \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes newborn: "\<not> knows infant lesson"
    and measure: "\<not> due infant lesson"
    and laterLearning: "knows later lesson"
    and demand: "due later lesson"
    and privation: "\<forall>p t. penal p t \<longrightarrow> due p t \<and> \<not> knows p t"
  shows "(\<not> penal infant lesson \<and> \<not> penal later lesson) \<and> infant \<noteq> later \<and> (\<exists>t. \<not> due infant t \<and> due later t) \<and> \<not> (\<forall>p t. \<not> knows p t \<longrightarrow> penal p t)"
proof -
 note early = ignorance_as_a_penalty_requires_lack_of_knowledge_that_is_due[where child=infant and lesson=lesson and knows=knows and due=due and penal=penal, OF newborn measure privation]
 show ?thesis using early newborn measure laterLearning demand privation by blast
qed

lemma the_care_of_a_received_good_and_the_obedient_pursuit_of_a_promised_good_have_distinct_objects:
  fixes present promised :: "'good"
    and possessed retained attained :: "'good \<Rightarrow> bool"
    and obeys prudentOnly :: "bool"
  assumes gift: "possessed present"
    and promise: "\<not> possessed promised"
    and care: "obeys \<longrightarrow> retained present"
    and reward: "obeys \<longrightarrow> attained promised"
    and naturalCare: "prudentOnly \<longrightarrow> retained present"
    and limit: "prudentOnly \<longrightarrow> \<not> attained promised"
  shows "present \<noteq> promised \<and> (obeys \<longrightarrow> retained present \<and> attained promised) \<and> (prudentOnly \<longrightarrow> retained present \<and> \<not> attained promised) \<and> (prudentOnly \<longrightarrow> \<not> obeys)"
proof -
 note two = an_obedient_choice_unites_preservation_of_a_present_good_with_attainment_of_a_promised_good[where present=present and future=promised and possessed=possessed and retained=retained and attained=attained and obeys=obeys, OF gift promise care reward]
 show ?thesis using two naturalCare limit by blast
qed

lemma the_plan_to_approach_the_second_person_through_the_first_requires_more_than_finding_the_first_person_alone:
  fixes first second :: "'person"
    and alone initiallyAddressed :: "'person \<Rightarrow> bool"
    and confidenceForLater successAtFirst :: "bool"
  assumes solitude: "alone first"
    and attempt: "initiallyAddressed first"
    and notYet: "\<not> initiallyAddressed second"
    and success: "successAtFirst"
    and confidence: "successAtFirst \<longrightarrow> confidenceForLater"
  shows "(first \<noteq> second \<and> alone first \<and> initiallyAddressed first \<and> \<not> initiallyAddressed second) \<and> confidenceForLater \<and> \<not> (confidenceForLater \<longrightarrow> initiallyAddressed second)"
  using assms by metis

lemma the_question_before_the_denial_distinguishes_learning_the_hearers_stance_from_having_already_obtained_her_assent:
  fixes inquiry warning hesitation denial :: "'utterance"
    and affirms rejects heard givesOccasion asks :: "'utterance \<Rightarrow> bool"
    and time :: "'utterance \<Rightarrow> nat"
  assumes divine: "affirms warning"
    and uncertain: "\<not> affirms hesitation"
    and uncommitted: "\<not> rejects hesitation"
    and negation: "rejects denial"
    and answer: "heard hesitation"
    and occasion: "\<forall>u. heard u \<longrightarrow> \<not> affirms u \<longrightarrow> givesOccasion u"
    and probe: "asks inquiry"
    and first: "time inquiry < time hesitation"
    and afterReply: "time hesitation < time denial"
  shows "(asks inquiry \<and> time inquiry < time denial \<and> givesOccasion hesitation \<and> \<not> rejects hesitation) \<and> hesitation \<noteq> denial \<and> \<not> (\<forall>u. givesOccasion u \<longrightarrow> rejects u)"
proof -
 note response = the_womans_qualified_warning_is_an_occasion_for_the_serpents_denial_without_itself_making_the_denial[where warning=warning and hesitation=hesitation and denial=denial and affirms=affirms and rejects=rejects and heard=heard and givesOccasion=givesOccasion, OF divine uncertain uncommitted negation answer occasion]
 have sequence: "time inquiry < time denial" using first afterReply by simp
 show ?thesis using response probe sequence by blast
qed

end
