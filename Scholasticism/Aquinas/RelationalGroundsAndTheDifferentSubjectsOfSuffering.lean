import Scholasticism.Aquinas.TheColumnAndTheNewRelation
import Scholasticism.Aquinas.LivingGenerationAndTheTitleMotherOfGod

namespace Aquinas.RelationalGroundsAndTheDifferentSubjectsOfSuffering

/-- III.35.5, arg. 1. The objection moves from each birth causing a filiation to counting one filiation per birth. In addition to the assignment of an effect to each cause, distinct causes must give distinct relations for that count. -/
theorem two_distinct_births_force_two_distinct_filiations_only_if_the_causal_assignment_is_injective
    {B R : Type}
    (eternal temporal : B)
    (relation : B → R)
    (different : eternal ≠ temporal)
    (injective : ∀ a b, relation a = relation b → a = b) :
    relation eternal ≠ relation temporal := fun equality => different (injective _ _ equality)

/-- III.35.5, ad 1. Aquinas excludes both proposed subjects. The eternal hypostasis cannot acquire the temporal relation intrinsically, and a nature as such is not a personal bearer of filiation. If those exhaust the proposed subjects, no intrinsic temporal filiation has a bearer here. -/
theorem a_real_temporal_filiation_would_need_a_receptive_person_and_cannot_be_grounded_in_a_nature_that_is_not_its_subject
    {S : Type}
    (word nature : S)
    (proposed receives : S → Prop)
    (allSubjects : ∀ s, proposed s → s = word ∨ s = nature)
    (eternal : ¬ receives word)
    (impersonal : ¬ receives nature) :
    ¬ (∃ s, proposed s ∧ receives s) := by
  rintro ⟨s,candidate,h⟩
  rcases allSubjects _ candidate with e | e
  · exact eternal (e ▸ h)
  · exact impersonal (e ▸ h)

/-- III.35.5, arg. 2. The objection assumes that being truly son of the mother requires a filiation intrinsically dependent on her. Since the eternal relation does not depend on her, the posited maternal relation would be distinct. -/
theorem dependence_on_a_temporal_mother_would_distinguish_a_second_filiation_from_eternal_sonship
    {R : Type}
    (eternal maternal : R)
    (dependsOnMary : R → Prop)
    (timeless : ¬ dependsOnMary eternal)
    (correlative : dependsOnMary maternal) :
    eternal ≠ maternal := fun equality => timeless (equality ▸ correlative)

/-- III.35.5, ad 2. The reply locates the dependence in the temporal respect understood along with the unchanged eternal filiation. The real maternal relation suffices for the true predicate. Aquinas invokes the earlier rule for divine lordship and created subjection in I.13.7. -/
theorem a_true_temporal_maternal_predication_can_depend_on_mary_without_making_eternal_sonship_depend_on_her
    {P : Type}
    (mary word : P)
    (maternity sonOf : P → P → Prop)
    (eternalDependsOnMary : Prop)
    (ground : maternity mary word)
    (converse : ∀ m s, sonOf s m ↔ maternity m s)
    (eternal : ¬ eternalDependsOnMary) :
    (sonOf word mary ∧ maternity mary word) ∧ ¬ eternalDependsOnMary := ⟨Aquinas.Prima.a_subjects_real_subjection_makes_the_correlative_lordship_true P mary word maternity sonOf ground converse,eternal⟩

/-- III.35.5, arg. 3. The objection lets the kind of each opposite term specify the relation, then assumes one thing cannot belong to different species. Distinct specifications at the two ends give the proposed distinction only with that assignment. -/
theorem if_every_distinct_kind_of_correlative_determined_a_distinct_kind_of_relation_then_one_filiation_could_not_have_two_such_correlatives
    {R K : Type}
    (paternal maternal : R)
    (species : R → K)
    (fatherKind motherKind : K)
    (first : species paternal = fatherKind)
    (second : species maternal = motherKind)
    (kinds : fatherKind ≠ motherKind) :
    paternal ≠ maternal := fun eq => kinds (first.symm.trans ((congrArg species eq).trans second))

/-- III.35.5, ad 3. Aquinas’s ordinary example counts paternity and maternity on the parents’ side and one filiation of the child from their shared generation. Thus taking the correlative need not preserve cardinality between these sets of relations. -/
theorem two_distinct_parental_relations_can_correspond_to_the_same_filial_relation_on_the_childs_side
    {R F : Type}
    (paternal maternal : R)
    (oneFiliation : F)
    (correlative : R → F)
    (different : paternal ≠ maternal)
    (father : correlative paternal = oneFiliation)
    (mother : correlative maternal = oneFiliation) :
    (paternal ≠ maternal ∧ correlative paternal = correlative maternal) ∧ ¬ (∀ a b, correlative a = correlative b → a = b) := ⟨⟨different,father.trans mother.symm⟩,fun all => different (all _ _ (father.trans mother.symm))⟩

/-- III.35.5, s. c.. The Damascene testimony distinguishes what is multiplied with the natures from what belongs to the single hypostasis. Applying the latter determination to an intrinsic filial property excludes a second such property of the eternal subject. -/
theorem the_rule_for_personal_properties_applies_to_filiation_through_its_personal_subject
    {R : Type}
    (eternal : R)
    (personalFiliation inTheSon : R → Prop)
    (perSon : ∀ r, personalFiliation r → inTheSon r)
    (uniqueness : ∀ r, inTheSon r → r = eternal) :
    ∀ r, personalFiliation r → r = eternal := fun r property => uniqueness r (perSon r property)

/-- III.35.5, co.. Aquinas tests how to count relations before treating eternal and temporal filiation. Two distinct pupils sharing the same teaching do not supply two teaching grounds; grammar and logic also illustrate distinct grounds of teaching that one master can possess. -/
theorem many_pupils_can_be_related_to_one_teaching_while_different_disciplines_under_one_teacher_have_different_grounds
    {P D : Type}
    (first second other : P)
    (grammar logic : D)
    (instruction : P → D)
    (pupils : first ≠ second)
    (commonFirst : instruction first = grammar)
    (commonSecond : instruction second = grammar)
    (further : instruction other = logic)
    (discipline : grammar ≠ logic) :
    (first ≠ second ∧ instruction first = instruction second) ∧ instruction first ≠ instruction other := ⟨⟨pupils,commonFirst.trans commonSecond.symm⟩,fun eq => discipline (commonFirst.symm.trans (eq.trans further))⟩

/-- III.35.6, arg. 1. The objector pairs mortality in Genesis 2 with the woman’s burden in Genesis 3. Christ’s acceptance of one burden entails a burden for Mary only under a rule transferring acceptance across both the consequences and their subjects. -/
theorem a_uniform_assumption_of_all_consequences_of_the_fall_would_transfer_christs_acceptance_of_death_to_a_different_persons_burden
    {P : Type}
    (son mother : P)
    (acceptsDeath suffersInChildbirth : P → Prop)
    (death : acceptsDeath son)
    (transfer : ∀ p, acceptsDeath p → suffersInChildbirth mother) :
    suffersInChildbirth mother := transfer _ death

/-- III.35.6, ad 1. Aquinas separates the freely chosen Passion from a sentence necessarily binding the one who dies. He cites a separate premise exempting Mary from the burden attributed to Genesis 3 in this particular reading. The two cases defeat the analogy of equal necessity. -/
theorem voluntary_acceptance_of_death_does_not_imply_a_debt_of_death_or_a_parallel_burden_for_another_person
    {P : Type}
    (son mother : P)
    (acceptsDeath owesDeath subjectToSentence burden : P → Prop)
    (willing : acceptsDeath son)
    (free : ¬ owesDeath son)
    (exemption : ¬ subjectToSentence mother)
    (sourceRule : ∀ p, burden p → subjectToSentence p) :
    (acceptsDeath son ∧ ¬ owesDeath son) ∧ ¬ burden mother := ⟨⟨willing,free⟩,fun b => exemption (sourceRule _ b)⟩

/-- III.35.6, arg. 2. The objector uses Isaiah 53 and the proportion of an end to its beginning. A conclusion about the mother requires a premise connecting suffering borne by Christ at the end to suffering borne by her at the beginning. -/
theorem the_pain_of_christs_death_would_show_pain_in_the_mother_at_his_birth_only_if_proportion_transfers_the_predicate_between_subjects
    {P T : Type}
    (son mother : P)
    (beginning endTime : T)
    (pain : P → T → Prop)
    (isaiah : pain son endTime)
    (transfer : pain son endTime → pain mother beginning) :
    pain mother beginning := transfer isaiah

/-- III.35.6, ad 2. The reply distinguishes the subject of the Passion from the subject of suffering in childbirth. For an act of personal satisfaction to be Christ’s, he must be the one undergoing it; the mother’s act lacks that identity of subject. -/
theorem what_christ_himself_undergoes_as_satisfaction_does_not_make_another_subjects_suffering_his_own_satisfaction
    {E P : Type}
    (passion labor : E)
    (christ mary : P)
    (bearer : E → P)
    (satisfiesBySuffering : E → Prop)
    (personal : ∀ e, satisfiesBySuffering e → bearer e = christ)
    (passionAct : satisfiesBySuffering passion)
    (mother : bearer labor = mary)
    (persons : mary ≠ christ) :
    (bearer passion = christ ∧ ¬ satisfiesBySuffering labor) ∧ passion ≠ labor := by
  have exclusion : ¬ satisfiesBySuffering labor := fun act => persons (mother.symm.trans (personal _ act))
  exact ⟨⟨personal _ passionAct,exclusion⟩,fun eq => exclusion (eq ▸ passionAct)⟩

/-- III.35.6, arg. 3. The objection uses the apocryphon as a witness to the arrival of midwives and links their arrival to a need arising from pain. The formal reading makes the evidential warrant and this explanatory assumption explicit. -/
theorem the_presence_of_midwives_in_the_apocryphal_account_would_entail_pain_only_under_a_further_claim_about_why_they_come
    {E : Type}
    (nativity : E)
    (report assisted pain : E → Prop)
    (reported : report nativity)
    (historical : ∀ e, report e → assisted e)
    (cause : ∀ e, assisted e → pain e) :
    pain nativity := cause _ (historical _ reported)

/-- III.35.6, ad 3. Luke 2:7 assigns the two acts of care to Mary. Jerome’s Against Helvidius reads this as Mary herself carrying out the work of the attendant. The mere description of the two actions establishes neither the presence nor the absence of every additional observer; the proof addresses the proposed necessity of another attendant for those actions. -/
theorem lukes_attribution_of_wrapping_and_laying_the_child_to_mary_undermines_an_inference_to_the_necessity_of_another_attendant
    {P : Type}
    (mary : P)
    (wraps lays : P → Prop)
    (needsDistinctHelper : Prop)
    (luke : wraps mary ∧ lays mary)
    (needed : needsDistinctHelper → ¬ (∃ p, wraps p ∧ lays p)) :
    (∃ p, wraps p ∧ lays p) ∧ ¬ needsDistinctHelper := ⟨⟨mary,luke⟩,fun need => needed need ⟨mary,luke⟩⟩

/-- III.35.6, s. c.. The sermon transmitted under Augustine’s name predicates preserved modesty at conception and absence of pain in giving birth of one addressee. Its existential particular rebuts an unconditional claim that every birth in these circumstances entails pain. -/
theorem the_sermon_addressed_to_the_virgin_places_integrity_at_conception_and_absence_of_pain_at_birth_in_one_person
    {P : Type}
    (virgin : P)
    (preserved givesBirth laborsInPain : P → Prop)
    (conception : preserved virgin)
    (born : givesBirth virgin)
    (witness : ¬ laborsInPain virgin) :
    (∃ p, preserved p ∧ givesBirth p ∧ ¬ laborsInPain p) ∧ ¬ (∀ p, givesBirth p → laborsInPain p) := ⟨⟨virgin,conception,born,witness⟩,fun all => witness (all _ born)⟩

end Aquinas.RelationalGroundsAndTheDifferentSubjectsOfSuffering
