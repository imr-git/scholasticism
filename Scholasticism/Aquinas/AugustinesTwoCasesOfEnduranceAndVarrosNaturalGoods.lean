import Scholasticism.Aquinas.OrderOfEnds

namespace Aquinas.AugustinesTwoCasesOfEnduranceAndVarrosNaturalGoods

/-- I–II.1.3 s.c., Morals of the Manichaeans II.13.27–28. Endurance of cold, hunger and thirst leaves undetermined whether the aim is to govern a passion by reason or to gratify it. -/
theorem catiline_and_the_apostles_cannot_be_judged_from_the_shared_outward_hardship_alone
    {Act End Kind : Type} (apostolic catilines : Act) (outward : Act → Kind) (goal : Act → End)
    (worthy unworthy : End → Prop) (praised blamed : Act → Prop)
    (same : outward apostolic = outward catilines) (praise : ∀ a, praised a ↔ worthy (goal a))
    (blame : ∀ a, blamed a ↔ unworthy (goal a)) (opposition : ∀ g, unworthy g → ¬ worthy g)
    (restraint : worthy (goal apostolic)) (indulgence : unworthy (goal catilines)) :
    praised apostolic ∧ blamed catilines ∧ ¬ ∃ verdict : Kind → Prop, ∀ a, praised a ↔ verdict (outward a) := by
  have judgments := Aquinas.OrderOfEnds.opposed_evaluations_from_the_intended_end_distinguish_the_work_in_that_respect
    apostolic catilines goal worthy unworthy praised blamed praise blame opposition restraint indulgence
  refine ⟨judgments.1, judgments.2.1, ?_⟩
  rintro ⟨verdict, reads⟩
  have first := (reads apostolic).1 judgments.1
  rw [same] at first
  exact opposition _ indulgence ((praise catilines).1 ((reads catilines).2 first))

/-- I–II.1.5 arg. 1 and ad 1, City of God XIX.1.2. Remove the presupposition that all the natural descriptions in the objection are independent. Bodily integrity supplies a further primary natural good. -/
theorem varros_first_goods_of_nature_include_both_pleasure_and_repose_and_extend_beyond_them
    {Good : Type} (pleasure repose natural : Good → Prop)
    (joy rest integrity : Good) (pleasurable : pleasure joy) (restful : repose rest)
    (first : ∀ g, pleasure g ∨ repose g → natural g)
    (soundness : natural integrity ∧ ¬ pleasure integrity ∧ ¬ repose integrity) :
    (natural joy ∧ natural rest) ∧ (∃ g, natural g ∧ ¬ (pleasure g ∨ repose g)) ∧
      ¬ (∀ g, natural g ↔ pleasure g ∨ repose g) := by
  have wider : ¬ (pleasure integrity ∨ repose integrity) := fun h => h.elim soundness.2.1 soundness.2.2
  exact ⟨⟨first _ (Or.inl pleasurable), first _ (Or.inr restful)⟩,
    ⟨integrity, soundness.1, wider⟩, fun eq => wider ((eq integrity).1 soundness.1)⟩

/-- I–II.1.4 ad 1. An assigned measure for every item is compatible with the absence of an upper bound. A measure imposed on the distribution as a whole has a different consequence. -/
theorem measuring_each_good_individually_and_bounding_a_whole_distribution_make_different_claims
    (limit : Nat) :
    (∃ magnitude : Nat → Nat, (∀ n, ∃ k, magnitude n = k) ∧ ¬ ∃ b, ∀ n, magnitude n ≤ b) ∧
    (∃ actual : Nat → Prop, actual limit ∧ ¬ actual (limit+1) ∧ ∀ n, actual n → n ≤ limit) := by
  have individual : ¬ ∃ b : Nat, ∀ n : Nat, n ≤ b := by
    rintro ⟨b, bounds⟩
    exact Nat.not_succ_le_self b (bounds (b+1))
  obtain ⟨actual, here, above, bounds, _⟩ := Aquinas.OrderOfEnds.a_measured_actual_distribution_can_leave_the_further_possible_open limit
  exact ⟨⟨id, fun n => ⟨n, rfl⟩, individual⟩, ⟨actual, here, above, bounds⟩⟩

end Aquinas.AugustinesTwoCasesOfEnduranceAndVarrosNaturalGoods
