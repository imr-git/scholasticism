import Scholasticism.Aquinas.ActionForAnEnd

namespace Aquinas.OrderOfEnds

/-- I-II.1.3 arg. 1, co. and ad 1. Heating as acting comes from actual
    heat; heating as undergone tends to heat. With the intended end
    supplying both roles, the two descriptions agree in specification. -/
theorem one_intended_end_specifies_a_self_movers_action_and_passion {A G S : Type}
    (a : A) (intended principle terminus : A → G) (species : G → S) (active passive : A → S)
    (source : principle a = intended a) (term : terminus a = intended a)
    (fromSource : active a = species (principle a)) (fromTerm : passive a = species (terminus a)) :
    active a = passive a ∧ passive a = species (intended a) := by
  obtain ⟨outward, inward⟩ := Aquinas.MoralLastEnd.specification_by_end a intended principle terminus species
    active passive source term fromSource fromTerm
  exact ⟨outward.trans inward.symm, inward⟩

/-- I-II.1.3 arg. 2 and ad 2. The end can give the act its moral
    description in intention before the end exists as an accomplished work. -/
theorem specifying_an_act_in_intention_does_not_require_prior_execution :
    ∃ intended executed : Bool → Nat, intended true < intended false ∧ ¬ executed true ≤ executed false := by
  obtain ⟨i, e, first, last⟩ := Aquinas.ActionForAnEnd.first_in_intention_can_be_last_in_execution
  exact ⟨i, e, first, Nat.not_le_of_gt last⟩

/-- I-II.1.3 arg. 3 and ad 3. Two independent binary classifications
    exhibit both directions: one natural kind can have different moral
    species, and different natural kinds can have the same moral species. -/
theorem natural_and_moral_species_can_each_cut_across_the_other :
    ∃ (natural moral : Bool × Bool → Bool),
      (∃ a b, natural a = natural b ∧ moral a ≠ moral b) ∧
      (∃ a b, moral a = moral b ∧ natural a ≠ natural b) :=
  ⟨Prod.fst, Prod.snd, ⟨(true,true),(true,false),rfl,by decide⟩,
    ⟨(true,true),(false,true),rfl,by decide⟩⟩

/-- I-II.1.3 ad 3. A single proximate end may be referred in succession
    to two remote ends. Multiplicity of remote ends does not assign
    several proximate specifications to one act issuing once. -/
theorem a_single_proximate_end_can_be_ordered_to_several_remote_ends {A G : Type}
    (a : A) (prox : A → G) (first further : G) (forSake : G → G → Prop)
    (steps : forSake (prox a) first ∧ forSake first further)
    (chain : ∀ x y z, forSake x y → forSake y z → forSake x z) (distinct : first ≠ further) :
    ∃ x y, x ≠ y ∧ forSake (prox a) x ∧ forSake (prox a) y :=
  ⟨first, further, distinct, steps.1, chain _ _ _ steps.1 steps.2⟩

/-- I-II.1.3 s.c. Augustine's judgment concerns praise or blame from the
    end as intended. A praiseworthy end in this respect does not settle
    the further conditions for unqualified moral goodness. -/
theorem opposed_evaluations_from_the_intended_end_distinguish_the_work_in_that_respect {A G : Type}
    (a b : A) (goal : A → G) (praiseworthy blameworthy : G → Prop) (praiseFromEnd blameFromEnd : A → Prop)
    (praise : ∀ x, praiseFromEnd x ↔ praiseworthy (goal x)) (blame : ∀ x, blameFromEnd x ↔ blameworthy (goal x))
    (opposed : ∀ g, blameworthy g → ¬ praiseworthy g)
    (right : praiseworthy (goal a)) (wrong : blameworthy (goal b)) :
    praiseFromEnd a ∧ blameFromEnd b ∧ a ≠ b :=
  ⟨(praise a).mpr right, (blame b).mpr wrong, fun eq => opposed _ wrong (eq ▸ right)⟩

/-- I-II.1.4 arg. 1 and ad 1. A first good can communicate downwards
    through arbitrarily many possible stages while receiving from no
    earlier good. That order does not remove the first source. -/
theorem indefinitely_many_possible_communications_can_have_a_first_good :
    (∀ n : Nat, ∃ m, n < m) ∧ ¬ (∃ n : Nat, n < 0) :=
  ⟨fun n => ⟨n+1, Nat.lt_succ_self n⟩, fun ⟨_, h⟩ => Nat.not_lt_zero _ h⟩

/-- I-II.1.4 ad 1. An intellect can determine the actual distribution
    of effects by a measure even when a possible further good is always
    conceivable. The finite measure in the example represents the
    distinct premise Aquinas associates with Wisdom 11. -/
theorem a_measured_actual_distribution_can_leave_the_further_possible_open (measure : Nat) :
    ∃ (actual : Nat → Prop), actual measure ∧ ¬ actual (measure+1) ∧
      (∀ n, actual n → n ≤ measure) ∧ (∀ n : Nat, ∃ m, n < m) :=
  ⟨fun n => n ≤ measure, Nat.le_refl _, Nat.not_succ_le_self _, fun _ h => h,
    indefinitely_many_possible_communications_can_have_a_first_good.1⟩

/-- I-II.1.4 arg. 2 and ad 2. Any existing numeral admits a successor;
    the predecessor relation on any finite derivation to that numeral
    nevertheless terminates in a first principle. -/
theorem repeated_addition_is_open_while_each_numeral_has_a_finite_derivation {P : Nat → Prop}
    (base : P 0) (step : ∀ n, P n → P (n+1)) :
    ∀ n, P n ∧ ∃ m, n < m ∧ P m := by
  have generated : ∀ n, P n := Nat.rec base step
  exact fun n => ⟨generated n, n+1, Nat.lt_succ_self n, generated (n+1)⟩

/-- I-II.1.4 arg. 3 and ad 3. Adding a level of reflection on willing
    does not change the ultimate object of that volition. -/
theorem arbitrarily_repeated_willing_of_willing_can_retain_one_end {G : Type}
    (objectOf : Nat → G) (same : ∀ n, objectOf (n+1) = objectOf n) :
    ∀ n, objectOf n = objectOf 0 ∧ ∃ m, n < m ∧ objectOf m = objectOf n := by
  have fixed : ∀ n, objectOf n = objectOf 0 := Nat.rec rfl (fun n ih => (same n).trans ih)
  exact fun n => ⟨fixed n, n+1, Nat.lt_succ_self n, same n⟩

/-- I-II.1.4 s.c. and co. Aristotle's exclusion of regress applies in
    each essential order on the stated dependence premises. It leaves
    room for an indefinite sequence of incidental additions. -/
theorem actual_appetite_and_execution_require_both_principles_even_with_open_incidental_additions {G : Type}
    (ultimate firstMeans : G → Prop) (wills begins : Prop)
    (intention : (¬ ∃ g, ultimate g) → ¬ wills) (execution : (¬ ∃ g, firstMeans g) → ¬ begins)
    (w : wills) (b : begins) : (∃ g, ultimate g) ∧ (∃ g, firstMeans g) ∧ ∀ n : Nat, ∃ m, n < m := by
  have first := Aquinas.MoralLastEnd.first_in_both_orders ultimate firstMeans intention execution w b
  exact ⟨first.1, first.2, indefinitely_many_possible_communications_can_have_a_first_good.1⟩

/-- I-II.1.5 arg. 1 and ad 1. Augustine reports four constituents of a
    proposed complete good. Membership in one end need not give each
    member an independent claim to be the whole. -/
theorem four_distinct_constituents_can_belong_to_a_single_proposed_complete_good :
    ∃ (whole : Nat) (partOf : Nat → Nat → Prop),
      (∀ n, n < 4 → partOf n whole ∧ n ≠ whole) ∧
      ∀ x, (∀ n, n < 4 → partOf n x) → x = whole := by
  refine ⟨4, fun n x => n < 4 ∧ x = 4, fun n h => ⟨⟨h, rfl⟩, Nat.ne_of_lt h⟩, ?_⟩
  exact fun _ all => (all 0 (by decide)).2

/-- I-II.1.5 arg. 2, co. first route, and ad 2. Compatibility of
    particular goods is insufficient for two independent ultimate goods.
    Completeness excludes anything else needed beyond the proposed whole. -/
theorem compatibility_of_two_goods_does_not_make_each_an_independent_complete_end {G : Type}
    (ultimate desired : G → Prop) (within compatible : G → G → Prop) (x y : G)
    (pursued : ∀ g, ultimate g → desired g) (complete : ∀ g, ultimate g → ∀ a, desired a → within a g)
    (endOfLife : ultimate x) (independent : ¬ within y x) (canCoexist : compatible x y) :
    compatible x y ∧ ¬ ultimate y :=
  ⟨canCoexist, Aquinas.MoralLastEnd.no_independent_last_ends ultimate desired within pursued complete endOfLife independent⟩

/-- I-II.1.5 co., second route. The natural principle of rational
    appetite has one formal object. The inference is to one aspect of
    ultimacy; identifying particular objects requires a further claim. -/
theorem a_unique_natural_principle_fixes_the_formal_aspect_of_each_last_end {G A : Type}
    (aspect : G → A) (ultimate : G → Prop) (natural : A → Prop)
    (principle : ∀ g, ultimate g → natural (aspect g)) (one : ∀ a b, natural a → natural b → a = b) :
    ∀ x y, ultimate x → ultimate y → aspect x = aspect y :=
  fun x y ux uy => one _ _ (principle x ux) (principle y uy)

/-- I-II.1.5 co., third route. The common genus of objects of will is
    assigned one first principle. The individual application depends on
    bringing this agent's ends under that same genus. -/
theorem a_single_first_principle_of_the_appetible_genus_excludes_two_firsts_for_one_will {G K : Type}
    (kind : K) (ultimate : G → Prop) (firstIn : G → K → Prop)
    (classification : ∀ x, ultimate x → firstIn x kind)
    (unity : ∀ k x y, firstIn x k → firstIn y k → x = y) :
    ∀ x y, ultimate x → ultimate y → x = y :=
  fun x y hx hy => unity kind x y (classification x hx) (classification y hy)

/-- I-II.1.5 arg. 3 and ad 3. Freedom to change which good occupies
    the first place does not entail simultaneous possession of both
    incompatible ultimate commitments. -/
theorem different_choices_at_different_times_do_not_require_simultaneous_ultimate_ends :
    ∃ (ultimateAt : Bool → Bool → Prop), ultimateAt false false ∧ ultimateAt true true ∧
      ¬ ∃ t, ultimateAt t false ∧ ultimateAt t true := by
  refine ⟨Eq, rfl, rfl, ?_⟩
  rintro ⟨_, h, k⟩
  exact Bool.noConfusion (h.symm.trans k)

/-- I-II.1.5 s.c. Philippians identifies the role of appetite in ruling
    a life. Matthew excludes service to two mutually independent masters.
    The inference to ends requires the governing role of the ultimate. -/
theorem independent_masters_exclude_two_simultaneously_governing_ends {G : Type}
    (x y : G) (ultimate serves : G → Prop) (independent : G → G → Prop)
    (governance : ∀ g, ultimate g → serves g)
    (matthew : ∀ a b, independent a b → ¬ (serves a ∧ serves b)) (separate : independent x y) :
    ¬ (ultimate x ∧ ultimate y) :=
  fun h => matthew x y separate ⟨governance x h.1, governance y h.2⟩

/-- I-II.1.4 s.c. An order of ends in which no object can move
    appetite would eliminate precisely the ratio of good required of
    such an object. The bridge concerns an essentially dependent order. -/
theorem the_elimination_of_every_moving_good_conflicts_with_an_actual_desire {G : Type}
    (sought attractive : G → Prop) (regress : Prop)
    (actual : ∃ g, sought g) (goodUnderAnAspect : ∀ g, sought g → attractive g)
    (removal : regress → ∀ g, ¬ attractive g) : ¬ regress := by
  obtain ⟨g, h⟩ := actual
  exact fun series => removal series g (goodUnderAnAspect g h)

/-- I-II.1.4 ad 1. A downstream source's communicated power is received
    from the first good. The order of actual effects follows the range
    of the intellect's determination. -/
theorem secondary_diffusion_inherits_its_measure_from_the_first_good {G : Type}
    (first : G) (produces receives : G → G → Prop) (decreed : G → Prop)
    (derived : ∀ a e, produces a e → a = first ∨ receives a first)
    (measured : ∀ a e, produces a e → (a = first ∨ receives a first) → decreed e) :
    ∀ a e, produces a e → decreed e ∧ (a = first ∨ receives a first) :=
  fun a e h => ⟨measured a e h (derived a e h), derived a e h⟩

end Aquinas.OrderOfEnds
