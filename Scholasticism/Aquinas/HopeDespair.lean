import Scholasticism.Aquinas.HopeAndFear

namespace Aquinas.HopeDespair

/-- II-II.20.1, co.. Aquinas appeals to Ezekiel’s testimony about God’s will for the sinner who turns and lives, against the opinion that pardon is withheld from the penitent. -/
theorem the_promised_possibility_of_pardon_conflicts_with_universal_despair
    {A : Type}
    (turns pardonPossible : A → Prop)
    (penitent : A)
    (turning : turns penitent)
    (mercy : ∀ x, turns x → pardonPossible x) :
    ¬ (∀ x, turns x → ¬ pardonPossible x) := fun despair => despair penitent turning (mercy penitent turning)

/-- II-II.20.2, co.. Someone can profess that the Church offers forgiveness while wrongly judging that its good cannot be hoped for in their own case. -/
theorem a_universal_profession_can_survive_a_mistaken_personal_estimate
    {A : Type}
    (professesRemission hopesForOwnRemission : A → Prop)
    (person : A)
    (profession : professesRemission person)
    (particularFailure : ¬ hopesForOwnRemission person) :
    ¬ (∀ x, professesRemission x → hopesForOwnRemission x) := fun h => particularFailure (h person profession)

/-- II-II.20.3, co.. Where hope sustains a person in difficult works and no other motive supplies its office, despair exposes that person to abandonment of the work. -/
theorem despair_can_remove_a_motive_to_persist_in_good_work
    {A : Type}
    (continues reliesOnHope despairs : A → Prop)
    (worker : A)
    (loss : despairs worker)
    (motive : ∀ x, despairs x → ¬ reliesOnHope x)
    (dependence : continues worker → reliesOnHope worker) :
    ¬ continues worker := fun h => motive worker loss (dependence h)

/-- II-II.20.4, co. Spiritual dejection can make an arduous good appear unattainable, removing one constitutive feature of the object already defined. -/
theorem dejection_can_remove_a_condition_from_the_object_of_hope
    {G : Type} (p : HopeAndItsObject.Prospect G) (g : G)
    (discouraged : Prop) (dejection : discouraged)
    (estimate : discouraged → ¬ p.possible g) :
    ¬ HopeAndItsObject.HopeObject p g :=
  HopeInItsSubjects.an_apprehended_impossibility_excludes_the_act_of_hope
    p g (estimate dejection)

end Aquinas.HopeDespair
