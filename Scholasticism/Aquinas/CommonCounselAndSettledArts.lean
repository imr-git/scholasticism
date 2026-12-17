import Scholasticism.Aquinas.MoralCounsel

namespace Aquinas.CommonCounselAndSettledArts

/-- I–II.14.3 arg. 1, s.c., co. and ad 1. Each of two participants sees a relevant circumstance missed by the other. The group has witnesses for both. Aquinas grounds the usefulness of conferring together in contingent particulars with several conditions. -/
theorem joint_practical_counsel_can_recover_circumstances_no_single_named_participant_sees_together {Circumstance Person : Type}
    (first second : Person)
    (one other : Circumstance)
    (notices : Person → Circumstance → Prop)
    (present : Person → Prop)
    (assembly : present first ∧ present second)
    (oneSeen : notices first one ∧ ¬ notices second one)
    (otherSeen : notices second other ∧ ¬ notices first other) :
    ((∃ p, present p ∧ notices p one) ∧ (∃ p, present p ∧ notices p other)) ∧ ¬ (notices first one ∧ notices first other) ∧ ¬ (notices second one ∧ notices second other) ∧ first ≠ second := by
  obtain ⟨b,n⟩ := Aquinas.MoralCounsel.counsel_collects_overlooked_circumstances notices present first second other assembly.2 otherSeen.1 otherSeen.2
  exact ⟨⟨⟨first,assembly.1,oneSeen.1⟩,b⟩,fun h => otherSeen.2 h.2,fun h => oneSeen.2 h.1,n⟩

/-- I–II.14.3 arg. 2–3 and ad 2–3. What a jurist explains can direct what the client is to do. An anticipated event can guide an action or an omission. Practical relevance is compatible with the agent’s inability to make the law or cause the event. -/
theorem a_law_or_an_anticipated_event_can_direct_action_without_being_produced_by_the_deliberator {Matter Response : Type}
    (law event : Matter)
    (act avoid : Response)
    (directs : Matter → Response → Prop)
    (canDo : Response → Prop)
    (controls relevant : Matter → Prop)
    (statute : directs law act ∧ canDo act ∧ ¬ controls law)
    (forecast : directs event avoid ∧ canDo avoid ∧ ¬ controls event)
    (guidance : ∀ m a, directs m a → canDo a → relevant m) :
    (relevant law ∧ ¬ controls law) ∧ (relevant event ∧ ¬ controls event) ∧ ¬ (∀ m, relevant m → controls m) := by
  have l := guidance _ _ statute.1 statute.2.1
  exact ⟨⟨l,statute.2.2⟩,⟨guidance _ _ forecast.1 forecast.2.1,forecast.2.2⟩,fun all => statute.2.2 (all _ l)⟩

/-- I–II.14.3 arg. 4 and ad 4. Friendship makes the other’s concern one’s own affectively. A principal agent can also act through another as an instrument. The first ground can apply where the friend is independent of the deliberator’s direction. -/
theorem counsel_for_another_can_be_grounded_in_friendship_or_in_working_through_another {Person : Type}
    (self friend assistant : Person)
    (friends directs concerns : Person → Person → Prop)
    (affection : friends self friend)
    (independentFriend : ¬ directs self friend)
    (instrument : directs self assistant)
    (union : ∀ x y, friends x y → concerns x y)
    (agency : ∀ x y, directs x y → concerns x y) :
    (concerns self friend ∧ concerns self assistant) ∧ friend ≠ assistant ∧ ¬ (∀ x y, concerns x y → directs x y) := by
  have f := union _ _ affection
  exact ⟨⟨f,agency _ _ instrument⟩,fun h => independentFriend (h ▸ instrument),fun all => independentFriend (all _ _ f)⟩

/-- I–II.14.4 arg. 1–2, s.c., co. and ad 1–2. The scribe acts under a rule fixed by an art. A negligible alternative can be left open while being too slight to need deliberation. Both actions can proceed rationally without a further inquiry. -/
theorem settled_letter_strokes_and_negligible_differences_supply_two_grounds_for_immediate_judgment {Task : Type}
    (script small : Task)
    (fixed slight doubtful inquired rational : Task → Prop)
    (question : ∀ x, inquired x → doubtful x)
    (determined : ∀ x, fixed x → ¬ doubtful x)
    (trivial : ∀ x, slight x → ¬ doubtful x)
    (writing : fixed script ∧ rational script)
    (minor : slight small ∧ ¬ fixed small ∧ rational small) :
    (rational script ∧ ¬ inquired script) ∧ (¬ fixed small ∧ rational small ∧ ¬ inquired small) ∧ script ≠ small := by
  have no := Aquinas.MoralCounsel.settled_or_negligible_matters_need_no_counsel fixed slight doubtful inquired script question determined trivial (Or.inl writing.1)
  have little := Aquinas.MoralCounsel.settled_or_negligible_matters_need_no_counsel fixed slight doubtful inquired small question determined trivial (Or.inr minor.1)
  exact ⟨⟨writing.2,no⟩,⟨minor.2.1,minor.2.2,little⟩,fun eq => minor.2.1 (eq ▸ writing.1)⟩

/-- I–II.14.4 arg. 3, co. and ad 3. In a conjectural art the number of means is a different question from the number of ways a means can be used. A single instrument with two feasible modes defeats the inference to a fully determined procedure. -/
theorem a_unique_means_can_still_admit_several_ways_of_using_it {Means Mode : Type}
    (tool : Means)
    (one other : Mode)
    (available : Means → Prop)
    (usable : Means → Mode → Prop)
    (uniqueMeans : ∀ m, available m ↔ m = tool)
    (alternatives : usable tool one ∧ usable tool other)
    (distinct : one ≠ other) :
    (∀ m n, available m → available n → m = n) ∧ (∃ m x y, available m ∧ usable m x ∧ usable m y ∧ x ≠ y) ∧ ¬ (∀ m x y, available m → usable m x → usable m y → x = y) := by
  have selected := (uniqueMeans tool).2 rfl
  exact ⟨fun m n hm hn => ((uniqueMeans _).1 hm).trans ((uniqueMeans _).1 hn).symm,⟨tool,one,other,selected,alternatives.1,alternatives.2,distinct⟩,fun all => distinct (all _ _ _ selected alternatives.1 alternatives.2)⟩

end Aquinas.CommonCounselAndSettledArts
