import Scholasticism.Aquinas.FittingnessOfIncarnation

namespace Aquinas.ScripturalWitnessesToTheFirstAdvent

/-- III.1.2 s.c. John 3:16 grounds the rescue from perdition in the gift of the Son. The additional judgment about fittingness in the response and the possibility of another remedy distinguish the exhibited way from a uniquely possible way. -/
theorem johns_promise_to_believers_identifies_a_saving_way_without_exhausting_divine_power {Person Way : Type}
    (incarnation alternate : Way)
    (receives saved : Person → Prop)
    (diesWithoutLife : Person → Prop)
    (person : Person)
    (restores : Way → Prop)
    (asFitting : Way → Way → Prop)
    (gift : restores incarnation)
    (promise : ∀ x, receives x → saved x ∧ ¬ diesWithoutLife x)
    (believer : receives person)
    (other : restores alternate)
    (distinct : alternate ≠ incarnation)
    (ordering : ∀ w, restores w → asFitting incarnation w) :
    (saved person ∧ ¬ diesWithoutLife person) ∧ (restores incarnation ∧ (∀ w, restores w → asFitting incarnation w)) ∧ ¬ (∀ w, restores w → w = incarnation) := by
  have fit := Aquinas.Incarnation.best_remedy_can_have_an_alternative incarnation alternate restores asFitting gift other distinct ordering
  exact ⟨promise _ believer,fit⟩

/-- III.1.4 s.c. The Leonine text quotes sins in the plural. The apparatus also records a singular reading and a gloss applying the worldwide expression to inherited sin. A common fault and a particular personal fault give two objects of one sufficient remedy. Scope of the common fault yields priority by extent, without restricting the remedy exclusively to that fault. -/
theorem a_worldwide_remedy_can_include_personal_faults_even_when_the_common_fault_has_priority {Fault Person : Type}
    (inherited personal : Fault)
    (agent other : Person)
    (reaches : Fault → Person → Prop)
    (sufficient : Fault → Prop)
    (moreExtensive : Fault → Fault → Prop)
    (sharedDegree particularDegree : Nat)
    (world : ∀ x, reaches inherited x)
    (individual : ∀ x, reaches personal x → x = agent)
    (another : other ≠ agent)
    (greaterVoluntariness : sharedDegree < particularDegree)
    (both : sufficient inherited ∧ sufficient personal)
    (extent : ∀ x y, (∀ u, reaches y u → reaches x u) → (∃ u, reaches x u ∧ ¬ reaches y u) → moreExtensive x y) :
    (inherited ≠ personal ∧ moreExtensive inherited personal ∧ sharedDegree < particularDegree) ∧ ¬ (∀ f, sufficient f → f = inherited) := by
  have absent : ¬ reaches personal other := fun h => another (individual _ h)
  have different : inherited ≠ personal := fun eq => absent (eq ▸ world other)
  obtain ⟨included,strict,degree⟩ := Aquinas.Incarnation.priority_by_extent_with_greater_personal_intensity (reaches inherited) (reaches personal) agent other world individual another sharedDegree particularDegree greaterVoluntariness
  exact ⟨⟨different,extent _ _ included strict,degree⟩,fun all => different (all personal both.2).symm⟩

/-- III.1.5 s.c. Aquinas reads Galatians 4:4 through the Gloss. The sending occurs at the time appointed by the Father in wisdom. On the preparatory ordering spelled out in the response, that appointed time comes after the fall and before glory. -/
theorem the_fullness_of_time_identifies_the_sent_son_with_the_appointed_time_after_preparation
    (fall preparation advent appointed glory : Nat)
    (fitting : Nat → Prop)
    (fullness : advent = appointed)
    (wisdom : fitting appointed)
    (learning : fall < preparation)
    (ready : preparation ≤ advent)
    (precedesGlory : advent < glory) :
    fitting advent ∧ fall < appointed ∧ appointed ≠ fall ∧ appointed < glory := by
  obtain ⟨afterFall,beforeGlory,neFall,_⟩ := Aquinas.Incarnation.preparation_and_completion_bound_the_advent fall preparation advent glory learning ready precedesGlory
  exact ⟨fullness.symm ▸ wisdom,fullness ▸ afterFall,fullness ▸ neFall,fullness ▸ beforeGlory⟩

/-- III.1.6 s.c. Habakkuk 3:2 is interpreted of the manifestation of the Incarnation within history. Existence of a later year suffices for the inference. No condition of exact arithmetic bisection is required by that argument. -/
theorem a_manifestation_with_years_still_to_come_cannot_be_deferred_until_the_last_year
    (event lastYear : Nat)
    (manifest : Nat → Prop)
    (madeKnown : manifest event)
    (laterYear : ∃ t, event < t ∧ t ≤ lastYear) :
    (∃ y, manifest y ∧ y < lastYear) ∧ event ≠ lastYear := by
  have earlier := Aquinas.Incarnation.faith_after_the_event_requires_time_to_remain lastYear event laterYear
  exact ⟨⟨event,madeKnown,earlier⟩,Nat.ne_of_lt earlier⟩

end Aquinas.ScripturalWitnessesToTheFirstAdvent
