import Scholasticism.Aquinas.TheBrothersAtDinnerAndTheGiftOfSpeaking

namespace Aquinas.TheSevenSonsOfJobAndTheVirtuesThatRegulateTheirActs

inductive Danger where
  | selfExaltation | straying | confusion | rashness | inflation | distortion | despair
  deriving DecidableEq

def dangerOf : MoralGifts.Gift → Danger
  | .wisdom => .selfExaltation
  | .understanding => .straying
  | .counsel => .confusion
  | .fortitude => .rashness
  | .knowledge => .inflation
  | .piety => .distortion
  | .fear => .despair

/-- I-II.68.8 arg. 1 and ad 1. An instance in which charity outranks a gift is compatible with the very same gift outranking a different virtue. -/
theorem charitys_excellence_leaves_the_order_of_other_virtues_open : ∃ (virtue : Nat → Prop) (gift charity ordinary : Nat),
    virtue charity ∧ virtue ordinary ∧ gift < charity ∧ ordinary < gift ∧
    ¬ (∀ v, virtue v → gift < v) := by
  refine ⟨fun v => v = 0 ∨ v = 2, 1, 2, 0, Or.inr rfl, Or.inl rfl, by decide, by decide, ?_⟩
  intro all
  exact (by decide : ¬ (1 : Nat) < 0) (all 0 (Or.inl rfl))

/-- I-II.68.8 arg. 2 and ad 2. The order of two acts in the subject can run opposite to their order by the end for the sake of which the earlier act is done. -/
theorem preceding_as_a_disposition_and_preceding_as_an_end_can_run_in_opposite_directions
    {A : Type} (stage dignity : A → Nat) (preparatory finalAct : A)
    (earlier : stage preparatory < stage finalAct) (higher : dignity preparatory < dignity finalAct) :
    preparatory ≠ finalAct ∧ ¬ (∀ a b, stage a < stage b → dignity b ≤ dignity a) := by
  refine ⟨fun eq => ?_, fun rule => Nat.not_le_of_lt higher (rule _ _ earlier)⟩
  subst finalAct
  exact Nat.lt_irrefl _ earlier

/-- I-II.68.8 arg. 3. Gregory asks that each excellence be preserved from a characteristic failure. The correspondence specifies every gift and distinguishes the seven warnings. -/
theorem each_of_gregorys_seven_warnings_attaches_to_a_distinct_apparent_excellence
    (g h : MoralGifts.Gift) : dangerOf g = dangerOf h ↔ g = h := by
  cases g <;> cases h <;> decide

/-- I-II.68.8 s.c. To infer a difference in power from a supplied remedy one needs a defect that the ordinary resource cannot remedy unaided. -/
theorem repair_of_a_defect_requires_an_extra_resource_only_if_the_ordinary_virtues_do_not_already_supply_it
    {D : Type} (ordinary assisted : D → Prop) (difficulty : D)
    (limit : ¬ ordinary difficulty) (remedy : assisted difficulty)
    (preserves : ∀ d, ordinary d → assisted d) :
    (∀ d, ordinary d → assisted d) ∧ ¬ (∀ d, assisted d → ordinary d) ∧
      ∃ d, assisted d ∧ ¬ ordinary d :=
  ⟨preserves, fun all => limit (all difficulty remedy), difficulty, remedy, limit⟩

/-- I-II.68.8 co. The superiority of theological virtues to the gifts is consistent with the superiority of the gifts to the virtues which perfect rational direction or obedience. Both names cannot denote one degree of perfection. -/
theorem union_with_the_mover_and_disposition_for_the_mover_put_gifts_between_two_kinds_of_virtue
    {H : Type} (unites disposed rational : H → Prop) (greater : H → H → Prop)
    (faith gift ordinary : H) (u : unites faith) (d : disposed gift) (r : rational ordinary)
    (regulates : ∀ x y, unites x → disposed y → greater x y)
    (elevates : ∀ x y, disposed x → rational y → greater x y)
    (asym : ∀ x y, greater x y → ¬ greater y x) :
    (greater faith gift ∧ greater gift ordinary) ∧ faith ≠ ordinary := by
  have both := MoralGifts.gifts_are_intermediate_in_two_comparisons
    unites disposed rational greater faith gift ordinary u d r regulates elevates
  exact ⟨both, fun eq => asym faith gift both.1 (eq.symm ▸ both.2)⟩

/-- I-II.68.8 co. The reading of the children of Job requires faith, hope and charity in what the gifts do. The presence of seven named offices alone gives no completeness where one act lacks its governing end. -/
theorem the_three_sisters_condition_each_act_of_the_seven_brothers_in_gregorys_reading
    {A : Type} (act : MoralGifts.Gift → A) (faith hope love : A → Prop)
    (complete : Prop) (reading : complete → ∀ g, faith (act g) ∧ hope (act g) ∧ love (act g))
    (g : MoralGifts.Gift) (missing : ¬ love (act g)) :
    ¬ complete ∧ ¬ (∀ h, faith (act h) ∧ hope (act h) ∧ love (act h)) :=
  ⟨fun whole => missing (reading whole g).2.2, fun all => missing (all g).2.2⟩

/-- I-II.68.8 ad 3. A failure of quick insight or courage does not supply an instance of misuse of the gift as informed by charity. Gregory’s prayer can concern a real danger in an exercise lacking that form. -/
theorem an_act_of_insight_can_go_astray_only_outside_the_condition_that_makes_it_an_exercise_of_the_gift
    {A : Type} (insight loving misuse : A → Prop) (a : A)
    (straight : ∀ x, loving x → ¬ misuse x) (quick : insight a) (strayed : misuse a) :
    (insight a ∧ ¬ loving a) ∧ ¬ (∃ x, (insight x ∧ loving x) ∧ misuse x) ∧
      ¬ (∀ x, insight x → loving x) := by
  have lacks : ¬ loving a := fun h => straight a h strayed
  exact ⟨⟨quick, lacks⟩, fun ⟨x, form, fault⟩ => straight x form.2 fault,
    fun all => lacks (all a quick)⟩

/-- I-II.68.8 ad 3, referring back to the mutual assistance of I-II.68.5. If a particular support is required for perfection, its absence excludes a perfected gift even when a recognizable exercise survives. -/
theorem prayer_for_mutual_assistance_is_intelligible_even_if_a_complete_gift_has_no_evil_exercise
    {G : Type} (complete present exercise : G → Prop) (helps : G → G → Prop)
    (support : ∀ g h, complete g → helps h g → present h)
    (g h : G) (needed : helps h g) (absent : ¬ present h) (act : exercise g) :
    (exercise g ∧ ¬ complete g) ∧ ¬ (∀ k, exercise k → complete k) := by
  have relation := TheBrothersAtDinnerAndTheGiftOfSpeaking.the_feast_interpreted_as_mutual_support_needs_a_condition_on_perfect_gifts
    complete present helps support g h needed
  have incomplete := relation.2.1 absent
  exact ⟨⟨act, incomplete⟩, fun all => incomplete (all g act)⟩

end Aquinas.TheSevenSonsOfJobAndTheVirtuesThatRegulateTheirActs
