import Scholasticism.Aquinas.OneEndMoralInstructionAndDeterminationsOfWorship

namespace Aquinas.JudicialDeterminationTheLanguageOfCommandsAndTemporalPromises

/-- I-II.99.4, arg. 1. The argument from Against Faustus treats the classes of living and signifying as exhaustive, then identifies each with only one technical kind of precept. -/
theorem augustines_pair_of_conduct_and_signification_excludes_a_distinct_judicial_kind_only_if_each_member_is_already_a_single_kind
    {P : Type}
    (conduct signifies moral ceremonial : P → Prop)
    (division : ∀ p, conduct p ∨ signifies p)
    (first : ∀ p, conduct p → moral p)
    (second : ∀ p, signifies p → ceremonial p) :
    ∀ p, moral p ∨ ceremonial p := fun p => (division p).elim (fun h => Or.inl (first p h)) (fun h => Or.inr (second p h))

/-- I-II.99.4, ad 1. Aquinas places both judicial and moral requirements in the category of guiding life. One judicial provision and one moral directive can therefore fall under the same Augustinian heading. -/
theorem the_two_categories_of_direction_and_signification_can_leave_room_for_a_judicial_kind_within_direction
    {P : Type}
    (rule principle : P)
    (judicial moral directsLife : P → Prop)
    (instances : judicial rule ∧ moral principle)
    (difference : ¬ moral rule)
    (common : ∀ p, judicial p ∨ moral p → directsLife p) :
    (directsLife rule ∧ directsLife principle) ∧ ¬ (∀ p, directsLife p → moral p) := by
  have j := common rule (Or.inl instances.1)
  exact ⟨⟨j,common principle (Or.inr instances.2)⟩,fun all => difference (all rule j)⟩

/-- I-II.99.4, arg. 2. The gloss on Psalm 118 describes the divine judgments as rules of life. The objector reads this broad description as the technical class of moral precepts. -/
theorem taking_every_rule_of_life_to_be_moral_in_the_technical_sense_would_include_judicial_rules_under_that_class
    {P : Type}
    (judicialRule ruleOfLife technicallyMoral : P → Prop)
    (gloss : ∀ p, judicialRule p → ruleOfLife p)
    (reading : ∀ p, ruleOfLife p → technicallyMoral p) :
    ∀ p, judicialRule p → technicallyMoral p := fun p h => reading p (gloss p h)

/-- I-II.99.4, ad 2. Aquinas explains why Deuteronomy 5 and Leviticus 18 can use judgments in different ranges. The comparison makes judicial determinations overlap with moral rules in their rational derivation and with ceremonies in their particularity. -/
theorem judicial_determination_shares_its_rational_ground_with_moral_law_and_its_specificity_with_ceremony
    {P : Type}
    (justice moral rite : P)
    (fromReason determines : P → Prop)
    (civil : fromReason justice ∧ determines justice)
    (moralGround : fromReason moral)
    (ritual : determines rite) :
    (fromReason justice ∧ fromReason moral) ∧ (determines justice ∧ determines rite) := ⟨⟨civil.1,moralGround⟩,civil.2,ritual⟩

/-- I-II.99.4, arg. 3. The objection appeals to Psalm 93 and counts every act of justice among the acts of virtue. It assumes this suffices to settle the technical status of each specification. -/
theorem a_judgment_executing_justice_would_be_wholly_moral_if_every_determination_of_a_virtuous_act_had_the_status_of_its_general_duty
    {P : Type}
    (judicialRule executesJustice actOfVirtue moral : P → Prop)
    (verdict : ∀ p, judicialRule p → executesJustice p)
    (virtue : ∀ p, executesJustice p → actOfVirtue p)
    (classification : ∀ p, actOfVirtue p → moral p) :
    ∀ p, judicialRule p → moral p := fun p h => classification p (virtue p (verdict p h))

/-- I-II.99.4, ad 3. The reply distinguishes a general requirement of justice from its particular determination. The judicial classification presupposes the more general duty to which the detail belongs. -/
theorem a_general_duty_of_justice_and_the_rule_that_determines_it_fall_under_distinct_grounds_of_classification
    {P : Type}
    (general civil : P)
    (natural moral judicial : P → Prop)
    (determines : P → P → Prop)
    (duty : natural general)
    (relation : determines civil general)
    (common : ∀ p, natural p → moral p)
    (application : ∀ x p, natural p → determines x p → judicial x) :
    moral general ∧ judicial civil ∧ determines civil general := ⟨common general duty,application civil general duty relation,relation⟩

/-- I-II.99.4, s. c.. The proof distinguishes the three terms reported in Deuteronomy 6:1 and the interpretation of the first. The verse alone does not fix every other occurrence of the word judgments. -/
theorem the_three_terms_in_deuteronomy_six_support_three_kinds_only_under_a_reading_of_precepts_as_moral_in_this_context
    {P : Type}
    (first second third : P)
    (termedPrecept termedCeremony termedJudgment moral ceremonial judicial : P → Prop)
    (deuteronomy : termedPrecept first ∧ termedCeremony second ∧ termedJudgment third)
    (reading : ∀ p, termedPrecept p → moral p)
    (secondReading : ∀ p, termedCeremony p → ceremonial p)
    (thirdReading : ∀ p, termedJudgment p → judicial p) :
    (∃ p, moral p) ∧ (∃ p, ceremonial p) ∧ (∃ p, judicial p) := ⟨⟨first,reading first deuteronomy.1⟩,⟨second,secondReading second deuteronomy.2.1⟩,⟨third,thirdReading third deuteronomy.2.2⟩⟩

/-- I-II.99.5, arg. 1. The objector cites temperance, fortitude and liberality beyond justice and religion. Turning a further kind of virtue into a further legal category requires that no two kinds of virtue share one legal classification. -/
theorem a_fourth_virtue_yields_a_fourth_kind_of_statute_only_if_legal_kinds_are_injective_in_the_kind_of_virtue_involved
    {V K : Type}
    (temperance justice : V)
    (legalKind : V → K)
    (different : temperance ≠ justice)
    (separation : ∀ v w, legalKind v = legalKind w → v = w) :
    legalKind temperance ≠ legalKind justice := fun h => different (separation temperance justice h)

/-- I-II.99.5, ad 1. The reply gives justice a particular role in expressing debt. It explains why another virtue can supply the matter of a legal precept without producing a fourth category of legal determination. -/
theorem an_act_of_another_virtue_becomes_legally_regulable_under_the_aspect_of_what_is_due
    {A : Type}
    (generousAct : A)
    (ofLiberality prescribed due : A → Prop)
    (act : ofLiberality generousAct ∧ prescribed generousAct)
    (debt : ∀ a, prescribed a → due a) :
    (ofLiberality generousAct ∧ due generousAct) ∧ ¬ (∀ a, ofLiberality a → ¬ due a) := by
  have d := debt generousAct act.2
  exact ⟨⟨act.1,d⟩,fun all => all generousAct act.1 d⟩

/-- I-II.99.5, arg. 2. The objector adds mandates to precepts, ceremonies and judgments. It requires a one-to-one relation between labels and kinds. Aquinas distinguishes several senses for mandates in the main answer. -/
theorem a_fourth_word_for_a_command_in_deuteronomy_eleven_implies_a_fourth_kind_only_if_each_term_names_a_disjoint_kind
    {W K : Type}
    (mandate precept : W)
    (denotes : W → K)
    (words : mandate ≠ precept)
    (separateKinds : ∀ a b, denotes a = denotes b → a = b) :
    denotes mandate ≠ denotes precept := fun h => words (separateKinds mandate precept h)

/-- I-II.99.5, arg. 3. The argument infers a further class from the testimonies of Deuteronomy 6. The condition that testimony itself command a distinct performance is made explicit. -/
theorem an_exhortation_to_keep_testimonies_would_add_a_kind_of_command_only_if_every_thing_to_be_kept_imposed_a_new_duty
    {S : Type}
    (testimony : S)
    (toBeKept enjoinsNewDuty : S → Prop)
    (deuteronomy : toBeKept testimony)
    (reading : ∀ s, toBeKept s → enjoinsNewDuty s) :
    enjoinsNewDuty testimony := reading testimony deuteronomy

/-- I-II.99.5, arg. 4. The objector cites the Psalter gloss which identifies justifications with law. Aquinas permits the term to range over the enactment of legal justice generally. -/
theorem calling_the_law_justifications_requires_a_further_kind_only_if_the_name_fixes_an_exclusive_class
    {P : Type}
    (command : P)
    (calledJustification inPriorDivision : P → Prop)
    (gloss : calledJustification command)
    (separate : ∀ p, calledJustification p → ¬ inPriorDivision p) :
    ¬ inPriorDivision command := separate command gloss

/-- I-II.99.5, s. c.. The counterauthority reads the initial division in Deuteronomy 6 as covering all commands. The earlier result on testimony identifies a sentence that supports obedience without imposing a duty of its own. The universal division is preserved at its stated scope. -/
theorem a_division_of_all_precepts_in_deuteronomy_does_not_classify_every_sentence_of_the_law_as_itself_a_precept
    {P : Type}
    (testimony : P)
    (supports imposes precept classified : P → Prop)
    (motive : supports testimony)
    (content : ¬ imposes testimony)
    (definition : ∀ p, precept p → imposes p)
    (division : ∀ p, precept p → classified p) :
    (∀ p, precept p → classified p) ∧ (supports testimony ∧ ¬ precept testimony) ∧ ¬ (∀ p, supports p → precept p) := by
  have h := Aquinas.MoralOldPrecepts.a_motive_for_observance_is_not_a_fourth_kind_of_precept supports imposes precept testimony motive content definition
  exact ⟨division,h,fun all => h.2 (all testimony h.1)⟩

/-- I-II.99.6, arg. 1. The objection takes the purpose of the law from Deuteronomy 10 and the poison of charity from Augustine. It needs to identify an educational use of a temporal good with coveting it as one’s end. -/
theorem augustines_warning_against_cupidity_would_exclude_temporal_inducements_if_every_desire_for_a_temporal_good_were_cupidity
    {P : Type}
    (learner : P)
    (movedByTemporal covets growsInLove : P → Prop)
    (inducement : movedByTemporal learner)
    (inference : ∀ p, movedByTemporal p → covets p)
    (augustine : ∀ p, covets p → ¬ growsInLove p) :
    ¬ growsInLove learner := augustine learner (inference learner inducement)

/-- I-II.99.6, ad 1. The reply locates the poison in the choice of a temporal good as an end. The Psalm about praising God after receiving a benefit illustrates its possible use as a means. -/
theorem a_temporal_reward_desired_as_a_means_to_god_can_help_an_imperfect_learner_without_becoming_the_learners_end
    {P : Type}
    (learner : P)
    (desire moved towardsGod asMeans asEnd : P → Prop)
    (wish : desire learner)
    (order : asMeans learner)
    (motive : ∀ p, desire p → moved p)
    (directs : ∀ p, moved p → asMeans p → towardsGod p)
    (distinction : ∀ p, asMeans p → ¬ asEnd p) :
    (towardsGod learner ∧ ¬ asEnd learner) ∧ ¬ (∀ p, desire p → asEnd p) := by
  have g := Aquinas.MoralOldPrecepts.temporal_rewards_can_direct_learners_to_a_further_end desire moved towardsGod asMeans learner wish order motive directs
  have n := distinction learner order
  exact ⟨⟨g,n⟩,fun all => n (all learner wish)⟩

/-- I-II.99.6, arg. 2. The objection applies the hierarchy of demonstrative sciences to the means of legislation. It assumes that two temporal inducements must have equal rank irrespective of their author. -/
theorem a_higher_laws_employment_of_temporal_motives_would_violate_the_analogy_of_higher_sciences_only_if_the_object_fixed_the_entire_rank_of_the_motive
    {M : Type}
    (civil divine : M)
    (temporal : M → Prop)
    (higher : M → M → Prop)
    (both : temporal civil ∧ temporal divine)
    (sameLevel : ∀ x y, temporal x → temporal y → ¬ higher x y) :
    ¬ higher divine civil := sameLevel divine civil both.2 both.1

/-- I-II.99.6, ad 2. Aquinas considers a temporal effect given by God and another conferred through a human legislator. Their temporality does not erase this difference of giver. -/
theorem two_temporal_rewards_can_have_different_givers_which_makes_their_authoritative_ground_different
    {R G : Type}
    (earthly divine : R)
    (human god : G)
    (temporal : R → Prop)
    (source : R → G)
    (both : temporal earthly ∧ temporal divine)
    (donors : source earthly = human ∧ source divine = god)
    (distinct : human ≠ god) :
    (temporal earthly ∧ temporal divine) ∧ source earthly ≠ source divine := ⟨both,fun h => distinct (donors.1.symm.trans (h.trans donors.2))⟩

/-- I-II.99.6, arg. 3. Ecclesiastes 9 supplies the case of a temporal outcome shared by just and unjust. It challenges a universally discriminating reward read at the level of each individual. -/
theorem the_shared_fortunes_in_ecclesiastes_defeat_a_rule_reading_every_persons_prosperity_as_proof_of_justice
    {P : Type}
    (justPerson unjustPerson : P)
    (just prospers : P → Prop)
    (moralDifference : just justPerson ∧ ¬ just unjustPerson)
    (shared : prospers justPerson ∧ prospers unjustPerson) :
    (∃ p, just p ∧ prospers p) ∧ ¬ (∀ p, prospers p → just p) := ⟨⟨justPerson,moralDifference.1,shared.1⟩,fun all => moralDifference.2 (all unjustPerson shared.2)⟩

/-- I-II.99.6, ad 3. Aquinas interprets Israel’s narratives at the public level and allows exemplary people to suffer. He separately distinguishes outward observance with a distant heart in Isaiah 29. The proof handles the first individual case without inferring an individual’s fault from adversity. -/
theorem a_test_of_the_virtue_of_an_individual_can_coexist_with_a_claim_about_the_prosperity_of_the_community
    {P C : Type}
    (faithful : P)
    (people : C)
    (righteous distressed : P → Prop)
    (observes prospers : C → Prop)
    (person : righteous faithful ∧ distressed faithful)
    (law : ∀ c, observes c → prospers c)
    (communal : observes people) :
    prospers people ∧ (righteous faithful ∧ distressed faithful) ∧ ¬ (∀ p, distressed p → ¬ righteous p) := ⟨law people communal,person,fun all => all faithful person.2 person.1⟩

/-- I-II.99.6, s. c.. Isaiah 1:19–20 pairs a conditional temporal promise with a warning. The conditional is applied to the obedient case without deriving obedience from every occurrence of prosperity. -/
theorem isaiahs_conditional_promise_of_the_goods_of_the_land_can_motivate_only_if_its_audience_heeds_the_condition
    {P : Type}
    (hearer : P)
    (willing listens eatsProduce : P → Prop)
    (obedience : willing hearer ∧ listens hearer)
    (isaiah : ∀ p, willing p → listens p → eatsProduce p) :
    (willing hearer ∧ listens hearer ∧ eatsProduce hearer) ∧ (¬ eatsProduce hearer → ¬ (willing hearer ∧ listens hearer)) := by
  have h := isaiah hearer obedience.1 obedience.2
  exact ⟨⟨obedience.1,obedience.2,h⟩,fun n x => n (isaiah hearer x.1 x.2)⟩

end Aquinas.JudicialDeterminationTheLanguageOfCommandsAndTemporalPromises
