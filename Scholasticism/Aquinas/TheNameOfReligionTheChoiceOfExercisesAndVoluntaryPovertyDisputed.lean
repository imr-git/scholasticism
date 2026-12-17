import Scholasticism.Aquinas.ReligiousProfession
import Scholasticism.Aquinas.TheCommunitysNeedTheGoodsEntrustedAndThePriorProfessionDisputed

namespace Aquinas.TheNameOfReligionTheChoiceOfExercisesAndVoluntaryPovertyDisputed

/-- II-II.186.1, arg. 1. The objection draws upon Augustine’s two explanations of the name of religion. Binding oneself to God or turning back to God describes a general obligation. A person who directs some real acts to divine worship without undertaking the whole life under a profession marks the difference in extension. -/
theorem augustines_common_sense_of_religion_and_its_special_use_for_a_professed_life_can_have_different_extensions
    {P A : Type}
    (directs : P → A → Prop)
    (worshiper : P)
    (actOfPrayer otherAct : A)
    (particular : directs worshiper actOfPrayer)
    (unpledged : ¬ directs worshiper otherAct) :
    (∃ a, directs worshiper a) ∧ ¬ (∀ a, directs worshiper a) := ⟨⟨actOfPrayer,particular⟩,fun all => unpledged (all _)⟩

/-- II-II.186.1, ad 1. The reply distinguishes what all are bound to offer from a complete dedication of oneself and one’s possessions. Its claim concerns the scope of the undertaking. It does not assess an individual’s actual progress in charity merely from the name. -/
theorem offering_something_to_worship_and_dedicating_the_whole_life_differ_in_the_scope_of_the_predicate
    {P A : Type}
    (directs : P → A → Prop)
    (worshiper : P)
    (actOfPrayer otherAct : A)
    (particular : directs worshiper actOfPrayer)
    (unpledged : ¬ directs worshiper otherAct) :
    (∃ a, directs worshiper a) ∧ ¬ (∀ a, directs worshiper a) := augustines_common_sense_of_religion_and_its_special_use_for_a_professed_life_can_have_different_extensions directs worshiper actOfPrayer otherAct particular unpledged

/-- II-II.186.1, arg. 2. The objection reads Cicero’s worship and ceremony through the acts assigned to sacred orders. A directed act performed by a person outside those orders refutes identifying the virtue of religion with performance of this one class of rites. -/
theorem ciceros_definition_mentions_worship_without_restricting_worship_to_the_external_acts_of_an_ordained_minister
    {A : Type}
    (worship sacredOffice : A → Prop)
    (piousDeed : A)
    (aim : worship piousDeed)
    (ordinary : ¬ sacredOffice piousDeed) :
    ¬ (∀ a, worship a → sacredOffice a) := fun all => ordinary (all _ aim)

/-- II-II.186.1, ad 2. The reply extends beyond offerings directly elicited by religion to works of other virtues directed to divine service. The earlier result yields that orientation across all the works covered by the person’s whole-life dedication. -/
theorem a_life_dedicated_to_god_can_order_the_acts_of_many_other_virtues_to_religion
    {P A : Type}
    (professed : P → Prop)
    (undertakes serves : P → A → Prop)
    (religious : P)
    (dedication : professed religious)
    (scope : ∀ p a, professed p → undertakes p a → serves p a) :
    ∀ a, undertakes religious a → serves religious a := Aquinas.ReligiousProfession.a_stable_dedication_can_order_many_distinct_acts_to_divine_service professed undertakes serves religious dedication scope

/-- II-II.186.1, arg. 3. The objection infers that the presence of beginners disproves the denomination of religion as a state of perfection. The earlier analysis of profession gives a novice who truthfully undertakes the pursuit while still lacking attainment. -/
theorem beginners_in_a_religious_community_can_be_truthful_in_professing_an_end_they_have_not_yet_reached
    {P : Type}
    (profession intends attained sincere : P → Prop)
    (novice : P)
    (actual : profession novice ∧ intends novice)
    (unfinished : ¬ attained novice)
    (truthRule : ∀ p, profession p → intends p → sincere p) :
    sincere novice ∧ ¬ (∀ p, sincere p → attained p) := Aquinas.ThePastoralPromiseTheParishAndTheComparisonOfOfficesDisputed.pauls_pursuit_in_philippians_can_make_a_profession_truthful_before_the_promised_end_is_attained profession intends attained sincere novice actual unfinished truthRule

/-- II-II.186.1, ad 3. Origen reads Matthew 19:21 as a beginning of study and exercise after the renunciation, with growth still to come. The earlier distinction between professing pursuit and claiming attainment applies to this novice. -/
theorem the_renunciation_in_origens_reading_of_matthew_can_begin_the_work_which_leads_toward_perfection
    {P : Type}
    (profession intends attained sincere : P → Prop)
    (novice : P)
    (actual : profession novice ∧ intends novice)
    (unfinished : ¬ attained novice)
    (truthRule : ∀ p, profession p → intends p → sincere p) :
    sincere novice ∧ ¬ (∀ p, sincere p → attained p) := beginners_in_a_religious_community_can_be_truthful_in_professing_an_end_they_have_not_yet_reached profession intends attained sincere novice actual unfinished truthRule

/-- II-II.186.1, arg. 4. The objection contrasts the canonical description of the monastery as a place of penance with the position of penitents in Dionysius’s hierarchy. The reply compares the ends of two uses of the same discipline. An exercise can remove both an obstacle to growth and an occasion of sin. -/
theorem a_school_for_perfect_charity_can_also_be_a_place_of_penance_if_its_exercises_remove_occasions_of_fault
    {A : Type}
    (removesObstacle cutsOccasion helpsGrowth helpsPenance : A → Prop)
    (discipline : A)
    (fruit : removesObstacle discipline ∧ cutsOccasion discipline)
    (growth : ∀ a, removesObstacle a → helpsGrowth a)
    (correction : ∀ a, cutsOccasion a → helpsPenance a) :
    helpsGrowth discipline ∧ helpsPenance discipline := ⟨growth _ fruit.1,correction _ fruit.2⟩

/-- II-II.186.1, ad 4. The exercise acquires its fitness for penance through its effects. The formal reading distinguishes its primary orientation toward charity from the additional end it can serve by removing a condition of repeated fault. -/
theorem removal_of_an_occasion_of_sin_explains_the_additional_penitential_use_of_a_formative_practice
    {A : Type}
    (removesObstacle cutsOccasion helpsGrowth helpsPenance : A → Prop)
    (discipline : A)
    (fruit : removesObstacle discipline ∧ cutsOccasion discipline)
    (growth : ∀ a, removesObstacle a → helpsGrowth a)
    (correction : ∀ a, cutsOccasion a → helpsPenance a) :
    helpsGrowth discipline ∧ helpsPenance discipline := a_school_for_perfect_charity_can_also_be_a_place_of_penance_if_its_exercises_remove_occasions_of_fault removesObstacle cutsOccasion helpsGrowth helpsPenance discipline fruit growth correction

/-- II-II.186.1, s. c.. Cassian’s Abbot Moses treats fasting, reading and labor as steps toward the perfection of charity. A religious exercise can receive its practical classification through the goal it is chosen to serve. Another exercise can serve the same end while remaining a different work. -/
theorem abbot_mosess_exercises_take_their_place_in_the_religious_life_from_the_end_of_charity_pursued_through_them
    {A E : Type}
    (directed : A → E → Prop)
    (reading fasting : A)
    (charity : E)
    (study : directed reading charity)
    (discipline : directed fasting charity)
    (diversity : reading ≠ fasting) :
    ∃ a d, a ≠ d ∧ directed a charity ∧ directed d charity := ⟨reading,fasting,diversity,study,discipline⟩

/-- II-II.186.2, arg. 1. The objection infers an obligation to keep all counsels from profession of the common end. A useful practice outside the person’s own rule shows why the scope of a particular promise is needed to derive the obligation from that promise. -/
theorem a_profession_to_pursue_perfection_does_not_as_such_assign_every_available_instrument
    {A : Type}
    (useful prescribed bound : A → Prop)
    (exercise : A)
    (good : useful exercise)
    (outside : ¬ prescribed exercise)
    (ruleOfPromise : ∀ a, bound a → prescribed a) :
    ¬ (∀ a, useful a → bound a) := Aquinas.ReligiousProfession.undertaking_one_rule_need_not_bind_a_person_to_every_permissible_exercise useful prescribed bound exercise good outside ruleOfPromise

/-- II-II.186.2, ad 1. Aquinas compares religious profession with entry into a school and appeals to Augustine’s account of Pythagoras. Someone can value wisdom and study to gain it without making the false assertion that it is already possessed. -/
theorem pythagorass_name_of_lover_of_wisdom_gives_an_example_of_sincere_study_before_possession_of_wisdom
    {P : Type}
    (studies professesAim alreadyWise : P → Prop)
    (learner : P)
    (student : studies learner ∧ ¬ alreadyWise learner)
    (objectOfStudy : ∀ p, studies p → professesAim p) :
    professesAim learner ∧ ¬ (∀ p, professesAim p → alreadyWise p) := ⟨objectOfStudy _ student.1,fun all => student.2 (all _ (objectOfStudy _ student.1))⟩

/-- II-II.186.2, arg. 2. The objector reads doing all the good one can as a demand to carry out every possible counsel. Aquinas places the requirement under the conditions of one’s state. A feasible better act can be omitted without contempt where that personalized obligation does not extend to it. -/
theorem gregorys_image_of_leaving_egypt_commends_earnest_work_without_making_every_feasible_good_an_actual_duty
    {A : Type}
    (possible required despised : A → Prop)
    (extra : A)
    (feasible : possible extra ∧ ¬ required extra)
    (goodwill : ¬ despised extra) :
    ¬ (∀ a, possible a → required a) ∧ ¬ despised extra := ⟨fun all => feasible.2 (all _ feasible.1),goodwill⟩

/-- II-II.186.2, ad 2. Ecclesiastes 9:10 addresses everyone. The reply keeps both earnest effort in what the state requires and openness to further good. Feasibility by itself is insufficient to establish an actual obligation in the example. -/
theorem the_omission_of_a_feasible_extra_work_need_not_show_contempt_for_spiritual_progress
    {A : Type}
    (possible required despised : A → Prop)
    (extra : A)
    (feasible : possible extra ∧ ¬ required extra)
    (goodwill : ¬ despised extra) :
    ¬ (∀ a, possible a → required a) ∧ ¬ despised extra := gregorys_image_of_leaving_egypt_commends_earnest_work_without_making_every_feasible_good_an_actual_duty possible required despised extra feasible goodwill

/-- II-II.186.2, arg. 3. The objection considers someone who practices continence outside a professed community. A single counsel therefore cannot by itself suffice for that state. This does not entail that every particular counsel must be obligatory for every professed person. -/
theorem the_secular_person_who_keeps_one_counsel_distinguishes_a_particular_good_act_from_a_whole_profession
    {P : Type}
    (observes professed : P → Prop)
    (person : P)
    (oneCounsel : observes person)
    (secular : ¬ professed person) :
    ¬ (∀ p, observes p → professed p) := fun h => secular (h _ oneCounsel)

/-- II-II.186.2, ad 3. The reply distinguishes the counsels Aquinas regards as essential to a settled religious life from optional particular works. The example rebuts a claim of sufficiency of one act, leaving the necessary scope of profession to the description of its rule. -/
theorem a_secular_instance_of_continence_rules_out_identifying_one_counsel_with_a_whole_state
    {P : Type}
    (observes professed : P → Prop)
    (person : P)
    (oneCounsel : observes person)
    (secular : ¬ professed person) :
    ¬ (∀ p, observes p → professed p) := the_secular_person_who_keeps_one_counsel_distinguishes_a_particular_good_act_from_a_whole_profession observes professed person oneCounsel secular

/-- II-II.186.2, s. c.. The counterargument says supererogatory works bind through particular undertakings. If two rules prescribe different exercises, it supplies a counterexample to assigning to each person whatever either person has promised. -/
theorem two_professed_rules_can_bind_their_members_to_different_works_while_having_one_end
    {P A : Type}
    (promised boundByRule : P → A → Prop)
    (first second : P)
    (practice : A)
    (one : promised first practice)
    (other : ¬ promised second practice)
    (individualScope : ∀ p a, boundByRule p a ↔ promised p a) :
    boundByRule first practice ∧ ¬ boundByRule second practice := ⟨(individualScope _ _).mpr one,fun h => other ((individualScope _ _).mp h)⟩

/-- II-II.186.3, arg. 1. The objection reads 2 Corinthians 8 as an absolute prohibition on giving everything. The gloss treats Paul’s counsel as shaped by the condition of recipients for whom tribulation would be a burden. A permission applying to a person in different circumstances is compatible with that qualified counsel. -/
theorem pauls_concern_for_the_weak_giver_does_not_make_every_complete_gift_unlawful
    {P : Type}
    (needsReserve mayRenounce : P → Prop)
    (weak prepared : P)
    (weakness : needsReserve weak)
    (distinctCase : mayRenounce prepared)
    (qualification : ∀ p, needsReserve p → ¬ mayRenounce p) :
    ¬ mayRenounce weak ∧ ¬ (∀ p, ¬ mayRenounce p) := ⟨qualification _ weakness,fun all => all _ distinctCase⟩

/-- II-II.186.3, ad 1. Aquinas distinguishes refusing to command total relinquishment from prohibiting it. The chosen instance records an ordinary gift for which the counsel to keep necessities applies and a different case in which complete relinquishment is allowed. -/
theorem a_qualification_of_pauls_appeal_to_the_corinthians_distinguishes_nonobligation_from_an_unqualified_prohibition
    {P : Type}
    (needsReserve mayRenounce : P → Prop)
    (weak prepared : P)
    (weakness : needsReserve weak)
    (distinctCase : mayRenounce prepared)
    (qualification : ∀ p, needsReserve p → ¬ mayRenounce p) :
    ¬ mayRenounce weak ∧ ¬ (∀ p, ¬ mayRenounce p) := pauls_concern_for_the_weak_giver_does_not_make_every_complete_gift_unlawful needsReserve mayRenounce weak prepared weakness distinctCase qualification

/-- II-II.186.3, arg. 2. Proverbs 30 names wrongdoing to which need may give occasion. The objection infers that voluntary renunciation must have the same tendency. A claim about risks in cases of acquisitive desire does not alone establish that desire occurs in every poor person. -/
theorem the_objection_from_proverbs_identifies_a_risk_of_desire_in_want_before_applying_it_to_every_case_of_poverty
    {P : Type}
    (poor covets : P → Prop)
    (unwilling voluntary : P)
    (distress : poor unwilling ∧ covets unwilling)
    (renunciation : poor voluntary ∧ ¬ covets voluntary) :
    (∃ p, poor p ∧ covets p) ∧ ¬ (∀ p, poor p → covets p) := ⟨⟨unwilling,distress⟩,fun h => renunciation.2 (h _ renunciation.1)⟩

/-- II-II.186.3, ad 2. Aquinas uses 1 Timothy 6:9 to identify the desire implicated in the objection and contrasts it with the intention of freely giving possessions up. The proof concerns the intention at issue. Augustine’s theological claim about providence is a separate part of the reply. -/
theorem the_risk_traced_to_a_desire_to_be_rich_is_not_entailed_by_having_few_possessions
    {P : Type}
    (wantsWealth hasFew dangerFromDesire : P → Prop)
    (giver : P)
    (voluntary : hasFew giver ∧ ¬ wantsWealth giver)
    (particularRisk : ∀ p, dangerFromDesire p → wantsWealth p) :
    hasFew giver ∧ ¬ dangerFromDesire giver := ⟨voluntary.1,fun h => voluntary.2 (particularRisk _ h)⟩

/-- II-II.186.3, arg. 3. The objector compares giving away everything with Aristotle’s mean. His inference requires that instances at an extreme quantity fail to meet the measure of reason. Total relinquishment for a permitted end supplies the example used to contest that bridge. -/
theorem an_extreme_quantity_falls_outside_the_virtuous_mean_only_if_the_measure_of_virtue_is_a_quantitative_midpoint
    {A : Type}
    (total reasonable : A → Prop)
    (gift : A)
    (full : total gift)
    (properEnd : reasonable gift) :
    ¬ (∀ a, total a → ¬ reasonable a) := fun midpoint => midpoint _ full properEnd

/-- II-II.186.3, ad 3. Aquinas contrasts spending everything without purpose with renunciation to allow study or following Christ. The same quantity may enter actions ordered to different ends. The formal comparison holds the quantity fixed and separates the rational assessment. -/
theorem two_complete_dispositions_of_wealth_can_have_equal_quantity_but_different_relations_to_reason
    {A Q : Type}
    (amount : A → Q)
    (reasonable : A → Prop)
    (following waste : A)
    (equalAmount : amount following = amount waste)
    (fitting : reasonable following)
    (misuse : ¬ reasonable waste) :
    ¬ (∀ a d, amount a = amount d → (reasonable a ↔ reasonable d)) := fun all => misuse ((all _ _ equalAmount).mp fitting)

/-- II-II.186.3, arg. 4. The objection adduces Sirach’s rich person without stain and Aristotle’s external instruments of happiness. Aquinas distinguishes a good’s uses for action, its possible demands upon attention, and the final end of charity. The two first relations can coexist in the same possession. -/
theorem risks_of_wealth_for_contemplative_attention_can_coexist_with_its_usefulness_for_outward_works
    {G : Type}
    (activeAid distracts assistsStudy : G → Prop)
    (possession : G)
    (uses : activeAid possession ∧ distracts possession)
    (concern : ∀ g, distracts g → ¬ assistsStudy g) :
    activeAid possession ∧ ¬ (∀ g, activeAid g → assistsStudy g) := ⟨uses.1,fun all => concern _ uses.2 (all _ uses.1)⟩

/-- II-II.186.3, ad 4. The reply distinguishes a person who has wealth from one whose affection is fixed upon it. It also distinguishes the means of beneficent action from impediments created by anxiety. The proof illustrates why an active benefit need not supply the same benefit to contemplation. -/
theorem the_instrument_of_some_outward_works_can_require_attention_that_is_unavailable_for_contemplation
    {G : Type}
    (activeAid distracts assistsStudy : G → Prop)
    (possession : G)
    (uses : activeAid possession ∧ distracts possession)
    (concern : ∀ g, distracts g → ¬ assistsStudy g) :
    activeAid possession ∧ ¬ (∀ g, activeAid g → assistsStudy g) := risks_of_wealth_for_contemplative_attention_can_coexist_with_its_usefulness_for_outward_works activeAid distracts assistsStudy possession uses concern

/-- II-II.186.3, arg. 5. The objector appeals to the higher ranking of the episcopal state and the possibility of private property for a bishop. The earlier result gives the particular grounds of that permission. A separate religious undertaking can add an obligation that the episcopacy as such does not entail. -/
theorem a_bishops_freedom_from_a_particular_poverty_obligation_does_not_remove_its_role_in_a_different_profession
    {P : Type}
    (vowed needed bound : P → Prop)
    (bishop : P)
    (noVow : ¬ vowed bishop)
    (noNecessity : ¬ needed bishop)
    (grounds : ∀ p, bound p → vowed p ∨ needed p) :
    ¬ bound bishop := Aquinas.TheCommunitysNeedTheGoodsEntrustedAndThePriorProfessionDisputed.a_counsel_about_poverty_would_bind_every_bishop_only_if_vowed_or_necessary_to_the_pastoral_work vowed needed bound bishop noVow noNecessity grounds

/-- II-II.186.3, ad 5. The reply contrasts directing others and undergoing training. Goods can instrumentally support the outward work of care. The proof isolates the earlier conclusion about the bishop who has made no poverty vow; an inference about another profession still needs that profession’s content. -/
theorem the_pastoral_use_of_goods_and_the_formative_renunciation_of_goods_belong_to_distinct_undertakings
    {P : Type}
    (vowed needed bound : P → Prop)
    (bishop : P)
    (noVow : ¬ vowed bishop)
    (noNecessity : ¬ needed bishop)
    (grounds : ∀ p, bound p → vowed p ∨ needed p) :
    ¬ bound bishop := a_bishops_freedom_from_a_particular_poverty_obligation_does_not_remove_its_role_in_a_different_profession vowed needed bound bishop noVow noNecessity grounds

/-- II-II.186.3, arg. 6. The objection takes almsgiving as a good which poverty would preclude. Distinguishing the act of making a complete donation from further distributions afterwards preserves the first alms even when private holdings are exhausted later. -/
theorem the_continued_giving_of_alms_requires_some_good_to_give_while_a_person_can_already_have_given_the_goods_away
    {T : Type}
    (holds gives : T → Prop)
    (donation later : T)
    (alms : gives donation)
    (exhausted : ¬ holds later)
    (furtherGift : ∀ t, gives t → holds t) :
    gives donation ∧ ¬ gives later ∧ donation ≠ later := ⟨alms,fun h => exhausted (furtherGift _ h),fun eq => exhausted (eq ▸ furtherGift _ alms)⟩

/-- II-II.186.3, ad 6. Gregory distinguishes a partial gift with something retained from a complete offering. Jerome’s reply to Vigilantius preserves the goodness of giving from income while preferring the complete gift for following Christ. The example isolates totality without denying good in the partial gift. -/
theorem gregorys_sacrifice_and_whole_offering_differ_in_what_remains_available_to_the_giver
    {G : Type}
    (offered retained : G → Prop)
    (first second : G)
    (given : offered first)
    (kept : retained second)
    (separation : ∀ g, retained g → ¬ offered g) :
    (∃ g, offered g) ∧ (∃ g, ¬ offered g) ∧ first ≠ second := ⟨⟨first,given⟩,⟨second,separation _ kept⟩,fun eq => separation _ kept (eq ▸ given)⟩

/-- II-II.186.3, s. c.. Gregory describes people intent on higher things relinquishing their external possessions. Applied to the training at issue, removal of a source of care can assist attention. This particular causal sequence leaves the theological worth of the exercise dependent on the end intended. -/
theorem gregorys_description_of_the_just_who_lay_goods_aside_takes_renunciation_as_an_exercise_toward_an_inward_end
    {A : Type}
    (renounces removes activates : A → Prop)
    (gift : A)
    (act : renounces gift)
    (distraction : ∀ a, renounces a → removes a)
    (attention : ∀ a, removes a → activates a) :
    activates gift := Aquinas.ReligiousProfession.renouncing_property_can_remove_a_source_of_distraction_in_training_for_charity renounces removes activates gift act distraction attention

end Aquinas.TheNameOfReligionTheChoiceOfExercisesAndVoluntaryPovertyDisputed
