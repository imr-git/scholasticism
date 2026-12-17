import Scholasticism.Aquinas.StatesAndOffices

namespace Aquinas.CharityAndTheStateOfPerfection

/-- II-II.184.1, co.. Aquinas reads First John as identifying charity with the union by which the mind reaches its last end. -/
theorem attaining_the_last_end_through_charity_explains_its_place_in_perfection
    {P : Type}
    (hasCharity unitedToGod attainsEnd : P → Prop)
    (person : P)
    (love : hasCharity person)
    (johannine : ∀ p, hasCharity p → unitedToGod p)
    (endOfMind : ∀ p, unitedToGod p → attainsEnd p) :
    attainsEnd person := endOfMind person (johannine person love)

/-- II-II.184.2, co.. The exclusion of a contrary to charity is necessary for charity, while complete freedom from distractions is a further perfection. -/
theorem charity_in_a_beginner_does_not_require_removal_of_every_distraction
    {P : Type}
    (charity opposedToLove distracted : P → Prop)
    (beginner : P)
    (loves : charity beginner)
    (compatibility : distracted beginner)
    (exclusion : ∀ p, charity p → ¬ opposedToLove p) :
    ∃ p, charity p ∧ ¬ opposedToLove p ∧ distracted p := ⟨beginner, loves, exclusion beginner loves, compatibility⟩

/-- II-II.184.3, co.. Aquinas reads the counsels instrumentally in relation to the love enjoined by the commandments. -/
theorem a_counsel_can_remove_an_obstacle_to_the_fulfillment_of_a_precept
    {C O : Type}
    (removes : C → O → Prop)
    (impedesCharity : O → Prop)
    (assistsLove : C → Prop)
    (counsel : C)
    (worldlyCare : O)
    (renunciation : removes counsel worldlyCare)
    (impediment : impedesCharity worldlyCare)
    (mediation : ∀ c obstacle, removes c obstacle → impedesCharity obstacle → assistsLove c) :
    assistsLove counsel := mediation counsel worldlyCare renunciation impediment

/-- II-II.184.4, co. Aquinas uses the two sons in Matthew to illustrate the difference between what someone undertakes and what that person fulfills. Both failures of implication have witnesses. -/
theorem exterior_profession_and_interior_fulfillment_are_logically_independent :
    ∃ profession fulfillment : Bool → Bool,
      (∃ p, profession p = true ∧ fulfillment p = false) ∧
      (∃ q, profession q = false ∧ fulfillment q = true) :=
  ⟨id, Bool.not, ⟨true, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩

/-- II-II.184.5, co.. Aquinas identifies public and perpetual undertaking as the common criterion, while religious and episcopal commitments have different objects. -/
theorem religious_profession_and_episcopal_consecration_can_share_a_formal_condition
    {P : Type}
    (solemn perpetual recognizedState : P → Prop)
    (religious bishop : P)
    (profession : solemn religious ∧ perpetual religious)
    (ordination : solemn bishop ∧ perpetual bishop)
    (criterion : ∀ p, solemn p → perpetual p → recognizedState p) :
    recognizedState religious ∧ recognizedState bishop := ⟨criterion religious profession.1 profession.2, criterion bishop ordination.1 ordination.2⟩

/-- II-II.184.6, co.. The priest or deacon can hold a pastoral appointment under a different kind of obligation from the bishop in Aquinas’s account. -/
theorem sacred_order_and_a_revocable_charge_do_not_entail_a_perpetual_office
    {P : Type}
    (sacredOrder holdsCharge permanentlyBound : P → Prop)
    (cleric : P)
    (ordination : sacredOrder cleric)
    (appointment : holdsCharge cleric)
    (removable : ¬ permanentlyBound cleric) :
    ¬ (∀ p, sacredOrder p → holdsCharge p → permanentlyBound p) := fun h => removable (h cleric ordination appointment)

/-- II-II.184.7, co.. Aquinas compares the bishop who instructs with the learner who is trained, using the agent-patient principle to rank their roles. -/
theorem the_office_of_perfecting_others_has_an_active_role_in_the_order_of_perfection
    {P : Type}
    (trains rankedAsAgent : P → P → Prop)
    (bishop religious : P)
    (teaching : trains bishop religious)
    (principle : ∀ p q, trains p q → rankedAsAgent p q) :
    ∃ q, trains bishop q ∧ rankedAsAgent bishop q := ⟨religious, teaching, principle bishop religious teaching⟩

/-- II-II.184.8, co.. A religious priest and a secular priest can hold the same order and pastoral office while differing in state. -/
theorem shared_order_and_office_leave_state_as_a_separate_dimension_of_comparison
    {P O J S : Type}
    (orderOf : P → O)
    (office : P → J)
    (stateOf : P → S)
    (religious secular : P)
    (sameOrder : orderOf religious = orderOf secular)
    (sameWork : office religious = office secular)
    (distinctState : stateOf religious ≠ stateOf secular) :
    ¬ (∀ p q, orderOf p = orderOf q → office p = office q → stateOf p = stateOf q) := fun h => distinctState (h religious secular sameOrder sameWork)

end Aquinas.CharityAndTheStateOfPerfection
