import Scholasticism.Aquinas.MoralVenialMortal
import Scholasticism.Lombard.EndsOfLoveArguments
import Scholasticism.Aquinas.EzekielAndAugustineOnAnothersFault

namespace Aquinas.EndsMeansAndTheTwoSensesOfRepair

/-- I-II.88.1, arg. 1. The objection combines Contra Faustum XXII.27 with an unrestricted inference from contravening law to mortal guilt. -/
theorem augustines_definition_entails_that_every_sin_is_mortal_if_both_predicates_are_taken_in_the_strict_sense_of_contravening_a_command
    {A : Type}
    (fault against mortal : A → Prop)
    (definition : ∀ a, fault a → against a)
    (strictness : ∀ a, against a → mortal a) :
    ∀ a, fault a → mortal a := fun a f => strictness _ (definition a f)

/-- I-II.88.1, ad 1. The reply distinguishes the fully realized account of sin and its analogous secondary use. The lighter act falls outside the due measure while retaining the commanded orientation. -/
theorem a_failure_to_observe_the_intended_measure_can_fall_under_the_name_of_fault_without_violating_a_binding_command
    {A : Type}
    (excess : A)
    (missesMeasure faulty prohibited : A → Prop)
    (beyond : missesMeasure excess)
    (moral : ∀ a, missesMeasure a → faulty a)
    (limit : ¬ prohibited excess) :
    (faulty excess ∧ ¬ prohibited excess) ∧ ¬ (∀ a, faulty a → prohibited a) := by
  have f := moral _ beyond
  exact ⟨⟨f,limit⟩,fun all => limit (all _ f)⟩

/-- I-II.88.1, arg. 2. 1 Corinthians 10:31 directs eating and drinking to divine glory. The objection treats absence of an explicit current intention as breach of an always urgent obligation. -/
theorem the_inference_from_a_lack_of_actual_reference_to_glory_requires_the_pauline_precept_to_bind_at_every_instant_of_every_act
    {A : Type}
    (meal : A)
    (required refers breaches : A → Prop)
    (universal : ∀ a, required a)
    (absence : ¬ refers meal)
    (omission : ∀ a, required a → ¬ refers a → breaches a) :
    breaches meal := omission _ (universal _) absence

/-- I-II.88.1, ad 2. The will can retain a habitual relation to God through charity while lacking an explicit reference at the moment. Absence of that reference is insufficient by itself to show violation of the affirmative precept. -/
theorem an_affirmative_precept_can_bind_the_agent_while_an_omission_is_culpable_only_at_the_time_its_performance_is_due
    {T : Type}
    (ordinary : T)
    (due actual habitual breach : T → Prop)
    (interval : ¬ due ordinary)
    (intention : habitual ordinary ∧ ¬ actual ordinary)
    (obligation : ∀ t, breach t → due t) :
    (habitual ordinary ∧ ¬ actual ordinary ∧ ¬ breach ordinary) ∧ ¬ (∀ t, ¬ actual t → breach t) := by
  have n := fun (h : breach ordinary) => interval (obligation _ h)
  exact ⟨⟨intention.1,intention.2,n⟩,fun all => n (all _ intention.2)⟩

/-- I-II.88.1, arg. 3. The argument from Augustine’s distinction depends on excluding use altogether where the agent fails to refer the act explicitly to happiness. -/
theorem the_objection_from_use_and_enjoyment_requires_every_use_to_involve_an_actual_reference_to_the_final_good
    {G : Type}
    (temporal : G)
    (uses enjoys actual : G → Prop)
    (division : uses temporal ∨ enjoys temporal)
    (strictUse : ∀ g, uses g → actual g)
    (lapse : ¬ actual temporal) :
    enjoys temporal := division.elim (fun u => False.elim (lapse (strictUse _ u))) id

/-- I-II.88.1, ad 3. Apply Lombard’s Augustinian test for final enjoyment to a relation retained habitually. The actual omission is an additional condition supplied by Aquinas. -/
theorem a_pleasing_temporal_good_can_remain_a_means_in_habitual_intention_even_when_no_present_act_of_referring_it_is_made
    {G : Type}
    (means endGood : G)
    (delights enjoys actual : G → Prop)
    (habitual : G → G → Prop)
    (pleasant : delights means)
    (ordered : habitual means endGood)
    (distinct : endGood ≠ means)
    (rest : ∀ a b, enjoys a → habitual a b → b = a)
    (omission : ¬ actual means) :
    (delights means ∧ ¬ enjoys means ∧ ¬ actual means) ∧ ¬ (∀ g, delights g → enjoys g) := by
  have h := Lombard.pleasant_means_can_lack_proper_enjoyment means endGood delights enjoys habitual pleasant ordered distinct rest
  exact ⟨⟨h.1,h.2,omission⟩,fun all => h.2 (all _ h.1)⟩

/-- I-II.88.1, arg. 4. The objector models the two goods as opposed endpoints. It is that relation, alongside the movement, which permits its inference. -/
theorem approach_to_a_created_good_implies_departure_from_the_unchangeable_good_only_if_the_two_are_opposed_termini
    {G : Type}
    (created finalGood : G)
    (toward away : G → Prop)
    (opposed : G → G → Prop)
    (movement : toward created)
    (endpoints : opposed created finalGood)
    (contrary : ∀ x y, toward x → opposed x y → away y) :
    away finalGood := contrary _ _ movement endpoints

/-- I-II.88.1, ad 4. The created good becomes a rival terminus when the will makes it the final end. A means remains ordered beyond itself. -/
theorem pursuit_of_a_means_to_an_end_excludes_treating_it_as_the_rival_terminus_under_that_description
    {G : Type}
    (finiteGood endGood : G)
    (meansTo rival : G → G → Prop)
    (terminates : G → Prop)
    (reference : meansTo finiteGood endGood)
    (onward : ∀ x y, meansTo x y → ¬ terminates x)
    (condition : ∀ x y, rival x y → terminates x) :
    (meansTo finiteGood endGood ∧ ¬ rival finiteGood endGood) ∧ ¬ (∀ x y, meansTo x y → rival x y) := by
  have n := fun (h : rival finiteGood endGood) => onward _ _ reference (condition _ _ h)
  exact ⟨⟨reference,n⟩,fun all => n (all _ _ reference)⟩

/-- I-II.88.1, s. c.. In Tractate 41 Augustine reconciles Job’s blamelessness with the continuing necessity of pardon. The Tractate supplies an example supporting Aquinas’s compressed contrast. -/
theorem augustines_person_free_from_crime_but_still_needing_remission_witnesses_a_fault_distinct_from_condemnable_crime
    {P : Type}
    (justPerson : P)
    (fault criminal needsPardon : P → Prop)
    (blameless : ¬ criminal justPerson)
    (daily : fault justPerson)
    (petition : ∀ p, fault p → needsPardon p) :
    (needsPardon justPerson ∧ ¬ criminal justPerson) ∧ ¬ (∀ p, fault p → criminal p) := ⟨⟨petition _ daily,blameless⟩,fun all => blameless (all _ daily)⟩

/-- I-II.88.1, co.. The fault in a conclusion can be corrected from true principles. A failure at the principle of the last end leaves no higher internal resource, while divine power remains able to repair it. -/
theorem the_principle_by_which_repair_is_possible_distinguishes_two_faults_while_divine_power_can_repair_either
    {A : Type}
    (grave light : A)
    (loses internally divinely : A → Prop)
    (away : loses grave)
    (principle : ∀ a, loses a → ¬ internally a)
    (divineGrace : divinely grave)
    (lesser : internally light ∧ divinely light) :
    (¬ internally grave ∧ divinely grave) ∧ (internally light ∧ divinely light) ∧ grave ≠ light := by
  have h := Aquinas.MoralVenialMortal.reparability_is_relative_to_an_internal_principle loses internally divinely grave away principle divineGrace
  exact ⟨h,lesser,fun eq => h.1 (eq.symm ▸ lesser.1)⟩

end Aquinas.EndsMeansAndTheTwoSensesOfRepair
