import Scholasticism.Aquinas.GoodCounselOrdinaryAndExceptionalJudgmentDisputed
import Scholasticism.Aquinas.PrudenceAndItsParts

namespace Aquinas.WhenCommonLawFallsShort

/-- A command of practical reason has something the agent can do for its
object. The reach of inquiry and judgment extends beyond this field. -/
theorem an_object_one_can_investigate_and_judge_can_still_lie_beyond_command
    {O : Type} (seek judge feasible command : O → Prop) (star course : O)
    (astronomy : seek star ∧ judge star ∧ ¬ feasible star)
    (choice : command course) (scope : ∀ o, command o → feasible o) :
    (seek star ∧ judge star ∧ ¬ command star) ∧ feasible course ∧ star ≠ course := by
  have outside := fun h => astronomy.2.2 (scope star h)
  exact ⟨⟨astronomy.1,astronomy.2.1,outside⟩,scope course choice,fun eq => outside (eq ▸ choice)⟩

/-- Good counsel can be attributed to prudence through a subordinate habit.
The same inquiry is directed by prudence and elicited immediately by eubulia. -/
theorem a_single_counsel_under_prudence_can_be_immediately_elicited_by_a_distinct_habit
    {H A : Type} (directs elicits : H → A → Prop) (prudence counsel : H) (search : A)
    (higher : directs prudence search) (proximate : elicits counsel search)
    (mediated : ¬ elicits prudence search) :
    (∃ h, h ≠ prudence ∧ elicits h search ∧ directs prudence search) ∧
    ¬ (∀ h, directs h search → elicits h search) := by
  have both := GoodCounselOrdinaryAndExceptionalJudgmentDisputed.directing_an_inquiry_and_eliciting_that_inquiry_can_be_ascribed_to_different_habits
    directs elicits prudence counsel search higher proximate mediated
  exact ⟨⟨counsel,Ne.symm both.2.2,both.2.1,both.1⟩,fun h => mediated (h prudence higher)⟩

/-- A person may reach a right judgment and fail to carry it out. The
principal practical act is command, to which counsel and judgment are ordered. -/
theorem a_sound_verdict_can_fail_in_execution_while_both_subordinate_acts_serve_command
    {H A P : Type} (act : H → A) (ordered : A → A → Prop) (serves : H → H → Prop)
    (counsel verdict prudence : H) (delib : ordered (act counsel) (act prudence))
    (decision : ordered (act verdict) (act prudence))
    (priority : ∀ x y, ordered (act x) (act y) → serves x y)
    (judges executes : P → Prop) (wavering : P) (sound : judges wavering) (failure : ¬ executes wavering) :
    (serves counsel prudence ∧ serves verdict prudence) ∧ ¬ (∀ p, judges p → executes p) := by
  exact ⟨MoralIntellectualVirtues.counsel_and_judgment_are_ordered_to_command
    act ordered serves counsel verdict prudence delib decision priority,fun h => failure (h wavering sound)⟩

/-- A common method can inquire in both fields while each demonstrated
judgment requires a principle proper to that field. -/
theorem a_shared_art_of_search_need_not_supply_one_proper_principle_for_all_verdicts :
    let searches := fun (_domain : Bool) => True
    let proper := fun (domain rule : Bool) => domain = rule
    (∀ d, searches d) ∧ (∀ d, ∃ r, proper d r) ∧ ¬ (∃ r, ∀ d, proper d r) := by
  refine ⟨fun _ => trivial,fun d => ⟨d,rfl⟩,?_⟩
  rintro ⟨_,both⟩
  exact Bool.noConfusion ((both false).trans (both true).symm)

/-- A case moves to gnome when the common law fails there and a judgment
by natural reason is available. An unresolved case cannot be licensed by
the mere failure of the ordinary rule. -/
theorem failure_of_the_common_rule_alone_does_not_supply_an_exceptional_verdict
    {C : Type} (covers natural : C → Prop) (usual exceptional unresolved : C)
    (ordinary : covers usual) (defect : ¬ covers exceptional) (reason : natural exceptional)
    (openCase : ¬ covers unresolved ∧ ¬ natural unresolved) :
    (covers usual ∧ ¬ (¬ covers usual ∧ natural usual)) ∧
    (¬ covers exceptional ∧ natural exceptional) ∧
    ¬ (∀ c, ¬ covers c → ¬ covers c ∧ natural c) := by
  exact ⟨⟨ordinary,fun h => h.1 ordinary⟩,⟨defect,reason⟩,fun h => openCase.2 (h unresolved openCase.1).2⟩

/-- Cicero and Macrobius give integral requirements. Household and royal
prudence are species. The three allied virtues count as potential parts. -/
theorem temporal_requirements_species_and_allied_habits_can_belong_to_one_division_in_three_senses :
    (∀ k : PrudenceAndItsParts.PartKind, ∃ p, PrudenceAndItsParts.kind p = k) ∧
    (∀ p, p = .memory ∨ p = .understanding ∨ p = .foresight ∨ p = .caution ∨ p = .teachableness →
      PrudenceAndItsParts.kind p = .integral) ∧
    (∀ p, p = .household ∨ p = .royal → PrudenceAndItsParts.kind p = .subjective) ∧
    (∀ p, p = .soundCounsel ∨ p = .ordinaryJudgment ∨ p = .exceptionalJudgment →
      PrudenceAndItsParts.kind p = .potential) := by
  refine ⟨PrudenceAndItsParts.each_sense_of_a_part_has_a_different_kind_of_witness,?_,?_,?_⟩
  · rintro _ (rfl|rfl|rfl|rfl|rfl) <;> rfl
  · rintro _ (rfl|rfl) <;> rfl
  · rintro _ (rfl|rfl|rfl) <;> rfl

end Aquinas.WhenCommonLawFallsShort
