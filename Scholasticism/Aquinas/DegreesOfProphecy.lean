import Scholasticism.Aquinas.ModesOfPropheticKnowledge

namespace Aquinas.DegreesOfProphecy

/-- II-II.174.1, co. The threatened result belongs to the order of causes under a condition. A two-case model distinguishes that claim from unconditional prediction even when the warning is wholly true. -/
theorem a_true_conditional_warning_need_not_be_an_unconditional_forecast :
    ∃ ruin : Bool → Bool, (∀ persists, persists = true → ruin persists = true) ∧
      ¬ (∀ persists, ruin persists = true) := by
  refine ⟨id, fun _ h => h, ?_⟩
  intro always
  exact Bool.noConfusion (always false)

/-- II-II.174.2, co.. Aquinas ranks intellectual disclosure above the need for a sensible likeness with respect to clarity of manifestation. -/
theorem when_the_truth_is_the_same_a_clearer_manifestation_better_attains_the_end
    {M P : Type}
    (manifests : M → P → Prop)
    (clearer betterForEnd : M → M → Prop)
    (direct figurative : M)
    (truth : P)
    (firstMode : manifests direct truth)
    (secondMode : manifests figurative truth)
    (clarity : clearer direct figurative)
    (comparison : ∀ a b p, manifests a p → manifests b p → clearer a b → betterForEnd a b) :
    betterForEnd direct figurative := comparison direct figurative truth firstMode secondMode clarity

/-- II-II.174.3, co.. The article distinguishes simple direction for action, supernatural truth expressed in an image and clearer intellectual disclosure. -/
theorem the_imaginative_mode_is_intermediate_between_two_kinds_of_disclosure
    {M : Type}
    (above : M → M → Prop)
    (guidance image direct : M)
    (supernaturalContent : above image guidance)
    (clearerView : above direct image)
    (orderLaw : ∀ a b c, above a b → above b c → above a c) :
    above direct image ∧ above direct guidance := ⟨clearerView, orderLaw direct image guidance clearerView supernaturalContent⟩

/-- II-II.174.4, co.. Aquinas permits another prophet to excel Moses in a particular respect while maintaining the general comparison supported by Deuteronomy. -/
theorem preeminence_overall_does_not_require_supremacy_in_every_particular
    {P R : Type}
    (excelsIn : P → P → R → Prop)
    (leadsOverall : P → P → Prop)
    (moses other : P)
    (respect : R)
    (particular : excelsIn other moses respect)
    (aggregateRank : leadsOverall moses other) :
    ∃ p q, leadsOverall p q ∧ ∃ r, excelsIn q p r := ⟨moses, other, aggregateRank, respect, particular⟩

/-- II-II.174.5, co.. Aquinas distinguishes distance on the side of the representation and distance on the side of the wayfarer. -/
theorem direct_vision_in_the_fulfilled_state_removes_both_senses_of_prophetic_distance
    {P : Type}
    (imageMediated stillOnWay prophetic : P → Prop)
    (blessed : P)
    (unveiled : ¬ imageMediated blessed)
    (arrived : ¬ stillOnWay blessed)
    (distance : ∀ p, prophetic p → imageMediated p ∨ stillOnWay p) :
    ¬ prophetic blessed := fun h => (distance blessed h).elim unveiled arrived

/-- II-II.174.6, co.. Aquinas gives prophetic direction for particular deeds an end distinct from the progressive revelation of the contents of faith. -/
theorem guidance_for_conduct_can_continue_after_a_stage_of_doctrinal_manifestation
    {T : Type}
    (needsDirection suppliedDirection furtherArticle : T → Prop)
    (later : T)
    (need : needsDirection later)
    (providence : ∀ t, needsDirection t → suppliedDirection t)
    (settled : ¬ furtherArticle later) :
    ∃ t, suppliedDirection t ∧ ¬ furtherArticle t := ⟨later, providence later need, settled⟩

end Aquinas.DegreesOfProphecy
