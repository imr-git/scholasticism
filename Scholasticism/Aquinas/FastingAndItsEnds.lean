import Scholasticism.Aquinas.AbstinenceAndFood

namespace Aquinas.FastingAndItsEnds

/-- II-II.147.1, co.. The article lists restraint of desire, elevation of the mind and satisfaction among the ends for which a fast may be undertaken. -/
theorem an_act_of_fasting_can_be_ordered_to_a_morally_good_end
    {A : Type}
    (undertakenForContemplation rationallyForDueGood virtuousInThisUse : A → Prop)
    (fast : A)
    (endOfAct : undertakenForContemplation fast)
    (ordering : ∀ a, undertakenForContemplation a → rationallyForDueGood a)
    (virtue : ∀ a, rationallyForDueGood a → virtuousInThisUse a) :
    virtuousInThisUse fast := virtue fast (ordering fast endOfAct)

/-- II-II.147.2, co.. Several virtuous ends can inform fasting, while its immediate regulation of food relates it to abstinence. -/
theorem fasting_is_attributed_to_abstinence_by_its_proximate_matter
    {A : Type}
    (measuresFood actOfAbstinence servesFurtherEnd : A → Prop)
    (fast : A)
    (proximate : measuresFood fast)
    (further : servesFurtherEnd fast)
    (virtue : ∀ a, measuresFood a → actOfAbstinence a) :
    actOfAbstinence fast ∧ servesFurtherEnd fast := ⟨virtue fast proximate, further⟩

/-- II-II.147.3, co.. Aquinas assigns the general spiritual use of fasting to natural practical reason and the common determination of particular occasions to the Church. -/
theorem a_general_reason_for_fasting_does_not_fix_all_its_observances
    {D : Type}
    (meetsGeneralAim fixedByStatute : D → Prop)
    (chosen alternative : D)
    (fitness : meetsGeneralAim chosen ∧ meetsGeneralAim alternative)
    (rule : fixedByStatute chosen ∧ ¬ fixedByStatute alternative) :
    (∃ d, meetsGeneralAim d ∧ fixedByStatute d) ∧ (∃ d, meetsGeneralAim d ∧ ¬ fixedByStatute d) := ⟨⟨chosen, fitness.1, rule.1⟩, ⟨alternative, fitness.2, rule.2⟩⟩

/-- II-II.147.4, co.. Aquinas applies the generality of law to a particular circumstance incompatible with the common rule. -/
theorem an_evident_exception_to_a_common_fast_can_fall_outside_the_lawgivers_intention
    {P : Type}
    (evidentImpediment intendedSubject obligedInThisCase : P → Prop)
    (person : P)
    (impediment : evidentImpediment person)
    (intention : ∀ p, evidentImpediment p → ¬ intendedSubject p)
    (obligation : ∀ p, obligedInThisCase p → intendedSubject p) :
    ¬ obligedInThisCase person := fun h => intention person impediment (obligation person h)

/-- II-II.147.5, co.. Aquinas connects the purpose of penitence and devotion to the liturgical preparation for Paschal baptism. -/
theorem preparation_for_easter_gives_a_reason_for_a_seasonal_fast
    {T : Type}
    (beforePaschalBaptism seasonOfPreparation fittingForPenitentialFast : T → Prop)
    (lent : T)
    (occasion : beforePaschalBaptism lent)
    (baptism : ∀ t, beforePaschalBaptism t → seasonOfPreparation t)
    (purpose : ∀ t, seasonOfPreparation t → fittingForPenitentialFast t) :
    fittingForPenitentialFast lent := purpose lent (baptism lent occasion)

/-- II-II.147.6, co.. The text defends the institution it describes as combining restraint with bodily sufficiency, under its stated empirical premise. -/
theorem the_historical_meal_rule_answers_two_distinct_conditions
    {R : Type}
    (reducesOccasions preservesSustenance fitsBothEnds : R → Prop)
    (rule : R)
    (restraint : reducesOccasions rule)
    (sustenance : preservesSustenance rule)
    (fitness : ∀ r, reducesOccasions r → preservesSustenance r → fitsBothEnds r) :
    fitsBothEnds rule := fitness rule restraint sustenance

/-- II-II.147.7, co.. Aquinas links the ninth hour to an ordinary meal deferred and to the remembered hour of Christ’s passion. -/
theorem a_liturgical_hour_can_have_both_disciplinary_and_commemorative_grounds
    {T : Type}
    (laterThanCustom recallsPassion : T → Prop)
    (ninth : T)
    (delay : laterThanCustom ninth)
    (memory : recallsPassion ninth) :
    ∃ t, laterThanCustom t ∧ recallsPassion t := ⟨ninth, delay, memory⟩

/-- II-II.147.8, co.. Aquinas’s explanation of the foods excluded adds substantive medieval assumptions about their perceived pleasures and effects. -/
theorem the_historical_food_selection_depends_on_a_further_empirical_comparison
    {G : Type}
    (judgedEspeciallyAttractive singledOutByDiscipline : G → Prop)
    (food : G)
    (historicalJudgment : judgedEspeciallyAttractive food)
    (selection : ∀ g, judgedEspeciallyAttractive g → singledOutByDiscipline g) :
    ∃ g, judgedEspeciallyAttractive g ∧ singledOutByDiscipline g := ⟨food, historicalJudgment, selection food historicalJudgment⟩

end Aquinas.FastingAndItsEnds
