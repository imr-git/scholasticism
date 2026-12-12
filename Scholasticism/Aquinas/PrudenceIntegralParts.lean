import Scholasticism.Aquinas.PrudenceAndItsParts

namespace Aquinas.PrudenceIntegralParts

/-- II-II.49.1, co.. Aquinas passes from sound practical judgment to experience, and from experience to a plurality of memories. -/
theorem experience_of_contingent_cases_requires_remembered_particulars
    {P E : Type}
    (experienced wellJudges : P → Prop)
    (remembers : P → E → Prop)
    (person : P)
    (judgment : wellJudges person)
    (contingent : ∀ p, wellJudges p → experienced p)
    (accumulated : ∀ p, experienced p → ∃ e f, remembers p e ∧ remembers p f ∧ e ≠ f) :
    ∃ e f, remembers person e ∧ remembers person f ∧ e ≠ f := accumulated person (contingent person judgment)

/-- II-II.49.2, co.. A prudent inference presupposes a starting principle grasped by understanding, as distinct from the consequence reached by reasoning. -/
theorem practical_reasoning_depends_on_a_grasped_starting_point
    {R P : Type}
    (validPractical : R → Prop)
    (startsFrom : R → P → Prop)
    (grasped : P → Prop)
    (inference : R)
    (reasoning : validPractical inference)
    (grounded : ∀ r, validPractical r → ∃ p, startsFrom r p ∧ grasped p) :
    ∃ p, grasped p := by obtain ⟨p, _, insight⟩ := grounded inference reasoning; exact ⟨p, insight⟩

/-- II-II.49.3, co.. A learner can gain practical knowledge of a circumstance that has not occurred in the learner’s own experience. -/
theorem learning_from_an_experienced_person_extends_ones_access_to_cases
    {P C : Type}
    (encountered teaches learned : P → C → Prop)
    (elder pupil : P)
    (caseInPoint : C)
    (oneLife : ¬ encountered pupil caseInPoint)
    (eldersCase : encountered elder caseInPoint)
    (instruction : teaches elder caseInPoint)
    (receptive : ∀ c, encountered elder c → teaches elder c → learned pupil c) :
    learned pupil caseInPoint ∧ ¬ encountered pupil caseInPoint := ⟨receptive caseInPoint eldersCase instruction, oneLife⟩

/-- II-II.49.4, co.. Aquinas places quick discernment alongside teachableness because circumstances may require a fitting judgment before instruction can be obtained. -/
theorem a_sudden_case_can_admit_discovery_without_time_to_consult
    {C : Type}
    (canConsult discoversFitting : C → Prop)
    (suddenCase : C)
    (urgency : ¬ canConsult suddenCase)
    (readiness : discoversFitting suddenCase) :
    ¬ (∀ c, discoversFitting c → canConsult c) := fun h => urgency (h suddenCase readiness)

/-- II-II.49.5, co.. Because counsel searches from known considerations toward a practicable conclusion, good counsel requires sound reasoning. -/
theorem discursive_inquiry_contributes_to_sound_counsel
    {P : Type}
    (counselsWell inquiresWell reasonsWell : P → Prop)
    (person : P)
    (counsel : counselsWell person)
    (inquiry : ∀ p, counselsWell p → inquiresWell p)
    (discursion : ∀ p, inquiresWell p → reasonsWell p) :
    reasonsWell person := discursion person (inquiry person counsel)

/-- II-II.49.6, co.. The present availability of a means and its relation to the expected end supply the two terms of foresight. -/
theorem foresight_relates_a_present_option_to_a_distant_end
    {A E : Type}
    (nowAvailable : A → Prop)
    (tendsTo : A → E → Prop)
    (expected : E → Prop)
    (means : A)
    (endInView : E)
    (present : nowAvailable means)
    (future : expected endInView)
    (order : tendsTo means endInView) :
    ∃ a e, nowAvailable a ∧ expected e ∧ tendsTo a e := ⟨means, endInView, present, future, order⟩

/-- II-II.49.7, co.. An act ordinarily apt for encouragement can provoke vanity or suspicion of flattery, so general suitability does not settle the case. -/
theorem praise_can_fail_its_purpose_in_a_particular_circumstance
    {A C : Type}
    (usuallyApt : A → Prop)
    (aptHere : A → C → Prop)
    (praise : A)
    (circumstance : C)
    (ordinaryMeans : usuallyApt praise)
    (impediment : ¬ aptHere praise circumstance) :
    ¬ (∀ a, usuallyApt a → ∀ c, aptHere a c) := fun h => impediment (h praise ordinaryMeans circumstance)

/-- II-II.49.8, co.. Contingent choices require caution when apparent advantages can be joined to an impediment that defeats the proposed good. -/
theorem an_apparent_good_can_carry_a_defeating_evil
    {A : Type}
    (appearsGood hiddenEvil safeMeans : A → Prop)
    (proposal : A)
    (appearance : appearsGood proposal)
    (obstacle : hiddenEvil proposal)
    (caution : ∀ x, safeMeans x → ¬ hiddenEvil x) :
    appearsGood proposal ∧ ¬ safeMeans proposal := ⟨appearance, fun h => caution proposal h obstacle⟩

end Aquinas.PrudenceIntegralParts
