import Scholasticism.Aquinas.HowCommonPerfectionsGiveDifferentOrdersTheirNames

namespace Aquinas.Prima

/-- ST I. 108.6, arg. 1 How far rule over another extends. -/
theorem presiding_over_a_subordinate_can_leave_the_presiding_order_below_an_order_concerned_with_the_end_itself
    (Rank : Type)
    (subordinate governor contemplative : Rank)
    (level : Rank → Nat)
    (governs : Rank → Rank → Prop)
    (charge : governs governor subordinate)
    (precedence : ∀ x y, governs x y → level y < level x)
    (endPriority : level governor < level contemplative)
    : (level subordinate < level governor ∧ level subordinate < level contemplative) ∧ ¬ (∀ x y z, governs x y → level z ≤ level x) := by
  have h := precedence _ _ charge
  exact ⟨⟨h,Nat.lt_trans h endPriority⟩,fun law => Nat.not_le_of_lt endPriority (law _ _ _ charge)⟩

/-- ST I. 108.6, arg. 2 The closeness of a throne. -/
theorem immediate_access_to_the_one_seated_only_establishes_the_highest_grade_if_that_access_is_exclusive
    (Rank : Type)
    (throne cherub : Rank)
    (immediate further : Rank → Prop)
    (access : immediate throne ∧ immediate cherub)
    (excess : further cherub ∧ ¬ further throne)
    : throne ≠ cherub ∧ ¬ (∀ r, immediate r → r = throne) := by
  have d : cherub ≠ throne := fun e => excess.2 (e ▸ excess.1)
  exact ⟨Ne.symm d,fun all => d (all _ access.2)⟩

/-- ST I. 108.6, arg. 3 Priority in origin and excellence. -/
theorem antecedent_knowledge_of_the_good_does_not_order_every_act_of_knowing_and_loving_by_its_worth
    (Act : Type)
    (apprehension adherence : Act)
    (earlier worth : Act → Nat)
    (sequence : earlier apprehension < earlier adherence)
    (excellence : worth apprehension < worth adherence)
    : apprehension ≠ adherence ∧ ¬ (∀ a b, earlier a < earlier b → worth b ≤ worth a) := by
  exact ⟨fun e => Nat.ne_of_lt sequence (congrArg earlier e),fun h => Nat.not_le_of_lt excellence (h _ _ sequence)⟩

/-- ST I. 108.6, arg. 4 Which comparison actually conflicts?. -/
theorem placing_principalities_on_opposite_sides_of_powers_excludes_one_ordering_that_preserves_both_assignments_of_the_names
    (Order : Type)
    (princes powers : Order)
    (gregory dionysius : Order → Nat)
    (one : gregory powers < gregory princes)
    (two : dionysius princes < dionysius powers)
    : ¬ (∀ a b, gregory a < gregory b ↔ dionysius a < dionysius b) := by
  intro same
  exact Nat.lt_asymm ((same _ _).mp one) two

/-- ST I. 108.6, s. c. What changes in the two lists. -/
theorem the_two_lists_have_the_same_nine_members_while_the_fifth_position_has_two_different_names

    : (∀ x : Lombard.AngelicChoir, x ∈ Lombard.AngelicChoir.mastersRanking ∧ x ∈ Lombard.AngelicChoir.dionysianRanking) ∧ Lombard.AngelicChoir.mastersRanking ≠ Lombard.AngelicChoir.dionysianRanking := by
  have h := Lombard.the_nine_named_orders_agree_in_membership_but_principalities_and_virtues_exchange_places_in_the_two_lists
  refine ⟨h.2.2.1,?_⟩
  intro same
  have atFive := congrArg (fun l : List Lombard.AngelicChoir => l[4]?) same
  have invalid : some Lombard.AngelicChoir.principalities = some Lombard.AngelicChoir.virtues := h.2.2.2.2.1.symm.trans (atFive.trans h.2.2.2.2.2.1)
  cases invalid

/-- ST I. 108.6, co. Ascending and descending lists in Paul. -/
theorem the_pauline_lists_support_different_middle_terms_but_preserve_dominions_above_powers_in_both_comparisons
    (Order : Type)
    (dominions virtues powers princes : Order)
    (eph col : Order → Order → Prop)
    (ephesians : eph dominions virtues ∧ eph virtues powers)
    (colossians : col dominions princes ∧ col princes powers)
    (ascended : ∀ x y z, eph x y → eph y z → eph x z)
    (descended : ∀ x y z, col x y → col y z → col x z)
    : (eph dominions powers ∧ col dominions powers) ∧ (eph virtues powers ∧ col princes powers) := by
  have h := the_two_authorities_order_middle_ranks_differently Order dominions virtues powers princes eph col ephesians colossians ascended descended
  exact ⟨h,ephesians.2,colossians.2⟩

/-- ST I. 108.6, co. End, disposition and execution. -/
theorem an_execution_can_depend_on_a_general_disposition_and_through_it_on_the_end_that_explains_the_work
    (Stage : Type)
    (endOfWork plan performance : Stage)
    (depends : Stage → Stage → Prop)
    (terms : depends performance plan ∧ depends plan endOfWork)
    (mediated : ∀ x y z, depends x y → depends y z → depends x z)
    (grounded : ∀ x, ¬ depends x x)
    : (depends performance endOfWork ∧ depends performance plan) ∧ performance ≠ endOfWork := by
  have h := mediated _ _ _ terms.1 terms.2
  exact ⟨⟨h,terms.1⟩,fun e => grounded _ (e ▸ h)⟩

/-- ST I. 108.6, co. The court and the first hierarchy. -/
theorem three_degrees_of_access_to_a_ruler_distinguish_admission_knowledge_of_counsels_and_close_adherence
    (Courtier : Type)
    (first second third : Courtier)
    (admitted informed attached : Courtier → Prop)
    (access : admitted first ∧ ¬ informed first)
    (counsel : informed second ∧ ¬ attached second)
    (closeness : attached third)
    (orderOfAccess : ∀ x, informed x → admitted x)
    (union : ∀ x, attached x → informed x)
    : (admitted third ∧ informed third) ∧ ¬ (∀ x, admitted x → informed x) ∧ ¬ (∀ x, informed x → attached x) := by
  have k := union _ closeness
  exact ⟨⟨orderOfAccess _ k,k⟩,fun h => access.2 (h _ access.1),fun h => counsel.2 (h _ counsel.1)⟩

/-- ST I. 108.6, co. The middle and lowest hierarchies. -/
theorem providing_the_power_to_perform_a_directive_and_ordering_its_execution_are_distinct_requirements_of_the_one_work
    (Work : Type)
    (waiting completed : Work)
    (commanded enabled arranged performed : Work → Prop)
    (waitingTask : commanded waiting ∧ enabled waiting ∧ ¬ arranged waiting)
    (completion : commanded completed ∧ enabled completed ∧ arranged completed)
    (ruleForAction : ∀ w, performed w ↔ commanded w ∧ enabled w ∧ arranged w)
    : (enabled waiting ∧ ¬ performed waiting) ∧ performed completed ∧ ¬ (∀ w, enabled w → performed w) := by
  have n : ¬ performed waiting := fun h => waitingTask.2.2 ((ruleForAction _).mp h).2.2
  exact ⟨⟨waitingTask.2.1,n⟩,(ruleForAction _).mpr completion,fun h => n (h _ waitingTask.2.1)⟩

/-- ST I. 108.6, co. Three boundaries of the comparison. -/
theorem adjacency_can_preserve_a_resemblance_between_ranks_without_assigning_them_one_undifferentiated_office
    (Rank Work Task : Type)
    (power prince : Rank)
    (sharedWork : Work)
    (arranges leads : Task)
    (office : Rank → Task)
    (concerns : Rank → Work → Prop)
    (adjacent : concerns power sharedWork ∧ concerns prince sharedWork)
    (duties : office power = arranges ∧ office prince = leads)
    (distinction : arranges ≠ leads)
    : (concerns power sharedWork ∧ concerns prince sharedWork) ∧ power ≠ prince ∧ ¬ (∀ a b w, concerns a w → concerns b w → office a = office b) := by
  have d : office power ≠ office prince := fun e => distinction (duties.1.symm.trans (e.trans duties.2))
  exact ⟨adjacent,fun e => d (congrArg office e),fun h => d (h _ _ _ adjacent.1 adjacent.2)⟩

/-- ST I. 108.6, co. Gregory’s comparison by the recipients. -/
theorem gregorys_ranking_by_the_recipient_of_a_ministry_orders_jurisdiction_over_good_spirits_hostile_spirits_and_bodies
    (Office Recipient : Type)
    (prince power virtue : Office)
    (goodSpirits hostileSpirits bodies : Recipient)
    (serves : Office → Recipient)
    (rank : Recipient → Nat)
    (objects : serves prince = goodSpirits ∧ serves power = hostileSpirits ∧ serves virtue = bodies)
    (comparisons : rank bodies < rank hostileSpirits ∧ rank hostileSpirits < rank goodSpirits)
    : (rank (serves virtue) < rank (serves power) ∧ rank (serves power) < rank (serves prince)) ∧ rank (serves virtue) < rank (serves prince) := by
  rw [objects.1,objects.2.1,objects.2.2]
  exact ⟨comparisons,Nat.lt_trans comparisons.1 comparisons.2⟩

/-- ST I. 108.6, ad 1 What gives authority its dignity. -/
theorem precedence_in_ruling_a_subordinate_drawn_from_subjection_to_god_does_not_reverse_the_order_of_its_grounds
    (Ground : Type)
    (ruling adherence : Ground)
    (depends : Ground → Ground → Prop)
    (received : depends ruling adherence)
    (transitive : ∀ x y z, depends x y → depends y z → depends x z)
    (strict : ∀ x, ¬ depends x x)
    : ruling ≠ adherence ∧ ¬ depends adherence ruling := by
  exact ⟨fun e => strict _ (e ▸ received),fun h => strict _ (transitive _ _ _ received h)⟩

/-- ST I. 108.6, ad 2 The common proximity of the first three. -/
theorem shared_immediate_access_to_god_allows_a_cherub_or_seraph_to_exceed_a_throne_in_a_further_respect
    (Rank : Type)
    (throne cherub seraph : Rank)
    (immediate : Rank → Prop)
    (grade : Rank → Nat)
    (shared : immediate throne ∧ immediate cherub ∧ immediate seraph)
    (excess : grade throne < grade cherub ∧ grade cherub < grade seraph)
    : (immediate throne ∧ immediate seraph ∧ grade throne < grade seraph) ∧ ¬ (∀ a b, immediate a → immediate b → grade b ≤ grade a) := by
  have d := Nat.lt_trans excess.1 excess.2
  exact ⟨⟨shared.1,shared.2.2,d⟩,fun h => Nat.not_le_of_lt d (h _ _ shared.1 shared.2.2)⟩

/-- ST I. 108.6, ad 3 Knowing a lower object and loving a higher one. -/
theorem the_comparison_of_love_and_knowledge_changes_with_the_relative_dignity_of_their_object_and_thus_allows_the_seraphic_precedence
    (Kind : Type)
    (god bodily : Kind)
    (above below love knowledge : Kind → Prop)
    (divine : above god)
    (lower : below bodily)
    (adherence : ∀ x, above x → love x)
    (reception : ∀ x, below x → knowledge x)
    (strict : ∀ x, love x → ¬ knowledge x)
    : (love god ∧ ¬ knowledge god) ∧ (knowledge bodily ∧ ¬ love bodily) ∧ god ≠ bodily := by
  have h := love_of_god_and_knowledge_of_a_bodily_good_can_each_have_precedence_in_the_respective_comparison Kind god bodily above below love knowledge divine lower adherence reception strict
  have n := strict _ h.1.1
  exact ⟨⟨h.1.1,n⟩,⟨h.1.2,fun x => strict _ x h.1.2⟩,fun e => n (e ▸ h.1.2)⟩

/-- ST I. 108.6, ad 4 The proposed reconciliation by offices. -/
theorem gregory_and_dionysius_can_agree_on_functions_at_two_positions_while_using_the_names_virtues_and_principalities_in_reverse
    (Name Office : Type)
    (virtues princes : Name)
    (strength prepare : Office)
    (gregory dionysius : Name → Office)
    (first : gregory princes = strength ∧ dionysius virtues = strength)
    (second : gregory virtues = prepare ∧ dionysius princes = prepare)
    (distinct : strength ≠ prepare)
    : (gregory princes = dionysius virtues ∧ gregory virtues = dionysius princes) ∧ gregory princes ≠ dionysius princes ∧ gregory virtues ≠ dionysius virtues := by
  exact ⟨⟨first.1.trans first.2.symm,second.1.trans second.2.symm⟩,fun e => distinct (first.1.symm.trans (e.trans second.2)),fun e => distinct ((second.1.symm.trans (e.trans first.2)).symm)⟩

end Aquinas.Prima
