import Scholasticism.Aquinas.CharityAndCivicUnity

namespace Aquinas.CharityAndScandal

/-- II-II.43.1, co.. The physical image Jerome supplies distinguishes providing an occasion of spiritual harm from the occurrence of the harm itself. -/
theorem a_stumbling_block_provides_an_occasion_without_necessitating_a_fall
    {A : Type}
    (providesOccasion actualFall : A → Prop)
    (incident : A)
    (obstacle : providesOccasion incident)
    (withstands : ¬ actualFall incident) :
    ¬ (∀ a, providesOccasion a → actualFall a) := fun h => withstands (h incident obstacle)

/-- II-II.43.2, co.. The recipient’s harmful response can occur even when the act supplying the occasion was upright, distinguishing passive and active scandal. -/
theorem a_person_can_take_offense_at_anothers_good_act
    {A : Type}
    (upright occasionTaken givesCulpableOccasion : A → Prop)
    (act : A)
    (good : upright act)
    (response : occasionTaken act)
    (rectitude : ∀ a, upright a → ¬ givesCulpableOccasion a) :
    occasionTaken act ∧ ¬ givesCulpableOccasion act := ⟨response, rectitude act good⟩

/-- II-II.43.3, co.. Directly intending a neighbor’s spiritual fall supplies a distinguishing formal object beyond an unintended occasion. -/
theorem the_intended_spiritual_harm_gives_one_form_of_scandal_its_specific_object
    {A : Type}
    (occasion intendsFall : A → Prop)
    (deliberate incidental : A)
    (occasionOnly : occasion incidental)
    (intention : intendsFall deliberate)
    (incidentalEnd : ¬ intendsFall incidental) :
    deliberate ≠ incidental ∧ occasion incidental := ⟨fun h => incidentalEnd (h ▸ intention), occasionOnly⟩

/-- II-II.43.4, co.. The gravity of passive scandal depends on how far the disturbed will goes in consenting to the fall. -/
theorem a_first_disturbance_can_stop_short_of_completed_consent
    {A : Type}
    (disturbed consents completeFall : A → Prop)
    (motion : A)
    (stirring : disturbed motion)
    (incomplete : ¬ consents motion)
    (completion : ∀ a, completeFall a → consents a) :
    disturbed motion ∧ ¬ completeFall motion := ⟨stirring, fun h => incomplete (completion motion h)⟩

/-- II-II.43.5, co.. Aquinas reads the Psalms through the stability of one who adheres perfectly to an immovable good. -/
theorem a_firm_adherence_rules_out_being_moved_away_under_that_description
    {P : Type}
    (firmlyAdheres turnedAway passivelyScandalized : P → Prop)
    (person : P)
    (attachment : firmlyAdheres person)
    (stability : ∀ p, firmlyAdheres p → ¬ turnedAway p)
    (disturbance : ∀ p, passivelyScandalized p → turnedAway p) :
    ¬ passivelyScandalized person := fun h => stability person attachment (disturbance person h)

/-- II-II.43.6, co.. The judgment here concerns an act as ordered by reason, leaving room for an accidental occasion taken by somebody else. -/
theorem an_orderly_act_supplies_no_intrinsic_defect_for_active_scandal
    {A : Type}
    (ordered intrinsicDefect activeScandal : A → Prop)
    (act : A)
    (moderation : ordered act)
    (reason : ∀ a, ordered a → ¬ intrinsicDefect a)
    (active : ∀ a, activeScandal a → intrinsicDefect a) :
    ¬ activeScandal act := fun h => reason act moderation (active act h)

/-- II-II.43.7, co.. Aquinas distinguishes a necessary spiritual good from an optional exercise that could be postponed while its reason is explained. -/
theorem a_spiritual_good_required_for_salvation_cannot_be_abandoned_for_any_offense
    {G : Type}
    (necessary canOmit : G → Prop)
    (duty : G)
    (necessity : necessary duty)
    (higherGood : ∀ g, necessary g → ¬ canOmit g) :
    ¬ (∀ g, canOmit g) := fun every => higherGood duty necessity (every duty)

/-- II-II.43.8, co.. Someone who holds property in trust cannot dispose of it as if only their own interest were involved. -/
theorem custody_for_another_limits_discretion_to_relinquish_temporal_goods
    {G : Type}
    (heldForOthers entirelyOnesOwn mayFreelySurrender : G → Prop)
    (deposit : G)
    (trust : heldForOthers deposit)
    (stewardship : ∀ g, heldForOthers g → ¬ entirelyOnesOwn g)
    (discretion : ∀ g, mayFreelySurrender g → entirelyOnesOwn g) :
    ¬ mayFreelySurrender deposit := fun h => stewardship deposit trust (discretion deposit h)

end Aquinas.CharityAndScandal
