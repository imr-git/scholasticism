import Scholasticism.Aquinas.SeeingTheKingAndBeingEntrustedWithHisCounsel

namespace Aquinas.Prima

/-- ST I. 112.4, arg. 1 Which disjunction is exhaustive?. -/
theorem the_division_of_the_court_into_attendants_and_ministers_does_not_make_every_minister_an_outward_executor
    (Agent : Type)
    (dominion : Agent)
    (attends serves executes : Agent → Prop)
    (division : ∀ x, attends x ∨ serves x)
    (station : ¬ attends dominion)
    (directive : ¬ executes dominion)
    : (serves dominion ∧ ¬ executes dominion) ∧ ¬ (∀ x, serves x → executes x) := by
  have s := (division dominion).resolve_left station
  exact ⟨⟨s,directive⟩,fun r => directive (r _ s)⟩

/-- ST I. 112.4, arg. 2 Individuals and orders as different counting units. -/
theorem a_comparison_of_the_number_of_individuals_does_not_settle_which_entire_orders_are_sent
    (executingMembers remainingMembers : Nat)
    (testSizes : executingMembers = 5 * 2 ∧ remainingMembers = 4 * 1)
    : remainingMembers < executingMembers ∧ 4 < 5 ∧ executingMembers ≠ 5 := by
  obtain ⟨rfl,rfl⟩ := testSizes
  decide

/-- ST I. 112.4, s. c. The meaning of domination. -/
theorem being_free_of_servile_subjection_excludes_execution_by_a_dominion_on_the_stated_meaning_of_that_office
    (Agent : Type)
    (dominion god : Agent)
    (outward servile : Agent → Prop)
    (underAuthority : Agent → Agent → Prop)
    (name : ¬ servile dominion)
    (execution : ∀ x, outward x → servile x)
    (depends : underAuthority dominion god)
    : (underAuthority dominion god ∧ ¬ outward dominion) ∧ ¬ (∀ x, underAuthority x god → outward x) := by
  have n := fun h => name (execution _ h)
  exact ⟨⟨depends,n⟩,fun r => n (r _ depends)⟩

/-- In I.112.4 the lower five names express an execution; dominions enter the wider reckoning by giving commands. -/
def executesMission112 : Lombard.AngelicChoir → Bool
  | .virtues | .powers | .principalities | .archangels | .angels => true
  | _ => false

def ministersInEitherWay112 : Lombard.AngelicChoir → Bool
  | .dominations => true
  | order => executesMission112 order

/-- ST I. 112.4, co. The five executing orders. -/
theorem the_five_orders_whose_names_express_execution_and_the_six_that_minister_are_counted_from_the_same_nine_names

    : (∀ x : Lombard.AngelicChoir, x ∈ Lombard.AngelicChoir.dionysianRanking) ∧ (Lombard.AngelicChoir.dionysianRanking.filter executesMission112).length = 5 ∧ (Lombard.AngelicChoir.dionysianRanking.filter ministersInEitherWay112).length = 6 ∧ (Lombard.AngelicChoir.dionysianRanking.filter (fun x => !ministersInEitherWay112 x)) = [.seraphim,.cherubim,.thrones] := by
  have previous := Lombard.the_nine_named_orders_agree_in_membership_but_principalities_and_virtues_exchange_places_in_the_two_lists
  exact ⟨(fun x => (previous.2.2.1 x).2),rfl,rfl,rfl⟩

/-- ST I. 112.4, ad 1 The architect and the work of the hand. -/
theorem the_architect_can_direct_a_piece_of_work_without_being_sent_to_perform_its_manual_execution
    (Agent : Type)
    (architect worker : Agent)
    (gives executes sent serves : Agent → Prop)
    (design : gives architect)
    (contrast : ¬ executes architect)
    (hand : executes worker)
    (office : ∀ x, sent x ↔ executes x)
    (broad : ∀ x, gives x ∨ executes x → serves x)
    : (serves architect ∧ ¬ sent architect) ∧ (serves worker ∧ sent worker) ∧ architect ≠ worker := by
  have h := directing_execution_and_being_sent_to_execute_differ Agent architect worker gives executes sent design contrast hand office
  exact ⟨⟨broad _ (Or.inl h.1),h.2.1⟩,⟨broad _ (Or.inr hand),h.2.2⟩,fun e => h.2.1 (e ▸ h.2.2)⟩

/-- ST I. 112.4, ad 2 Gregory on what is numerable and to whom. -/
theorem partitively_counting_thousands_leaves_the_number_of_groups_open_while_giving_a_definite_number_to_the_attendants
    (bound : Nat)
    : ∃ groups total : Nat, 0 < groups ∧ total = 1000 * groups ∧ bound < total := by
  refine ⟨bound+1,1000*(bound+1),by omega,rfl,?_⟩
  omega

/-- ST I. 112.4, ad 2 The two products in the Latin text. -/
theorem including_the_thousand_multiplier_in_daniels_second_expression_changes_equality_to_a_thousandfold_excess

    : ((1000 : Nat) * 1000 = 10 * 100 * 1000) ∧ ((10 : Nat) * 1000 * 100 * 1000 = 1000 * (1000 * 1000)) ∧ ((1000 : Nat) * 1000 < 10 * 1000 * 100 * 1000) := by decide

/-- ST I. 112.4, ad 2 Why six orders need not outnumber three in members. -/
theorem more_individuals_in_each_higher_order_can_reverse_the_inequality_between_the_counts_of_orders
    (lower higher : Nat)
    (premise : 2 * lower < higher)
    : (3 : Nat) < 6 ∧ 6 * lower < 3 * higher := by omega

end Aquinas.Prima
