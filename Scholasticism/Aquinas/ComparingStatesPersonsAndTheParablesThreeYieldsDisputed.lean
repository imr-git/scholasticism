import Scholasticism.Aquinas.ReadinessInTheAbsenceOfOpportunityAndTheFixedPastDisputed

namespace Aquinas.ComparingStatesPersonsAndTheParablesThreeYieldsDisputed

/-- II-II.152.4, arg. 1. Augustine compares John’s celibacy and Abraham’s married life. If both have equal merit in the stated respect despite their different forms of life, then that merit cannot uniquely determine the form. -/
theorem equal_merit_attributed_to_abraham_and_john_does_not_require_identity_of_their_forms_of_life
    {P S M : Type}
    (state : P → S)
    (merit : P → M)
    (abraham john : P)
    (augustine : merit abraham = merit john)
    (history : state abraham ≠ state john) :
    ¬ (∀ x y, merit x = merit y → state x = state y) := fun h => history (h abraham john augustine)

/-- II-II.152.4, arg. 2. The objection tests the inference that every member of the preferred state surpasses every member of the other. One counterinstance suffices to refute that universal personal ranking. -/
theorem one_married_person_who_excels_a_virgin_refutes_an_unqualified_ranking_of_every_person_by_state
    {P : Type}
    (married virgin : P → Prop)
    (betterThan : P → P → Prop)
    (first second : P)
    (marriage : married first)
    (virginity : virgin second)
    (exceptionAtIssue : ¬ betterThan second first) :
    ¬ (∀ x y, virgin x → married y → betterThan x y) := fun h => exceptionAtIssue (h second first virginity marriage)

/-- II-II.152.4, arg. 3. The objection compares the common good of propagation and the personal benefits discussed by Paul. A priority rule restricted to goods in the same genus requires proof that both goods belong to that genus before it can settle this comparison. -/
theorem the_common_good_comparison_requires_a_premise_that_the_two_ends_fall_under_the_same_measure
    {G K : Type}
    (kind : G → K)
    (commonGood privateGood : G)
    (genusOne genusTwo : K)
    (first : kind commonGood = genusOne)
    (second : kind privateGood = genusTwo)
    (different : genusOne ≠ genusTwo) :
    kind commonGood ≠ kind privateGood := fun h => different (first.symm.trans (h.trans second))

/-- II-II.152.4, s. c.. The contrary appeals to Augustine for two distinct judgments. Aquinas ranks characteristic ends under a theological hierarchy. Esteeming one end more highly can coexist with the goodness assigned to the other. -/
theorem augustines_comparative_preference_is_consistent_with_his_denial_that_marriage_is_sinful
    {S E : Type}
    (ends : S → E)
    (preferred : E → E → Prop)
    (preferable : S → S → Prop)
    (good : S → Prop)
    (dedication marriage : S)
    (maritalGood : good marriage)
    (hierarchy : preferred (ends dedication) (ends marriage))
    (transfer : ∀ s t, preferred (ends s) (ends t) → preferable s t) :
    good marriage ∧ preferable dedication marriage := ⟨maritalGood,Aquinas.VirginityAndPurpose.the_comparison_of_states_depends_on_the_assigned_order_of_ends ends preferred preferable dedication marriage hierarchy transfer⟩

/-- II-II.152.4, ad 1. Augustine places Abraham and John in different historical circumstances and attributes readiness to Abraham. On Aquinas’s reading their dispositions yield equal substantial merit even if the outward act and the incidental reward differ. -/
theorem two_people_can_share_substantial_merit_through_disposition_despite_different_acts_and_incidental_rewards
    {P D R : Type}
    (disposition : P → D)
    (substantial incidental : P → R)
    (abraham john : P)
    (readiness : disposition abraham = disposition john)
    (substance : ∀ x y, disposition x = disposition y → substantial x = substantial y)
    (difference : incidental abraham ≠ incidental john) :
    substantial abraham = substantial john ∧ incidental abraham ≠ incidental john := ⟨substance abraham john readiness,difference⟩

theorem a_preference_between_states_is_consistent_with_the_reverse_order_between_two_people :
    ∃ (stateRank personalRank : Bool → Nat),
      stateRank true > stateRank false ∧ personalRank false > personalRank true := by
  exact ⟨(fun b => if b then 1 else 0), (fun b => if b then 0 else 1), by decide⟩

theorem a_rule_preferring_a_common_good_within_its_genus_does_not_forbid_preferring_a_private_good_of_another_genus :
    ∃ rank : Bool → Bool → Nat,
      (∀ genus, rank genus true > rank genus false) ∧ rank true false > rank false true := by
  refine ⟨(fun genus common => (if genus then 2 else 0) + (if common then 1 else 0)), ?_, by decide⟩
  intro genus
  cases genus <;> decide

/-- II-II.152.5, arg. 1. The objection invokes Cyprian’s superlatives about those dedicated to virginity. Mention of an illustrious part of a flock need not assert primacy over every other virtue or state. -/
theorem cyprians_praise_of_an_illustrious_part_of_the_flock_needs_an_unrestricted_comparison_class_to_establish_absolute_supremacy
    {V : Type}
    (praisedInClass greatest : V → Prop)
    (dedication : V)
    (cyprian : praisedInClass dedication)
    (otherGoods : ¬ greatest dedication) :
    ¬ (∀ v, praisedInClass v → greatest v) := Aquinas.VirginityAndPurpose.preeminence_in_a_genus_does_not_entail_preeminence_among_all_virtues praisedInClass greatest dedication cyprian otherGoods

/-- II-II.152.5, arg. 2. The objection uses the gloss on Matthew 13 as assigning its largest yield to virginity. Different readings that give the same yield different referents invalidate the premise that its interpretation uniquely fixes that referent. -/
theorem the_argument_from_the_hundredfold_yield_needs_a_fixed_interpretation_of_its_referent
    {I F R : Type}
    (assigns : I → F → R)
    (first second : I)
    (hundredfold : F)
    (difference : assigns first hundredfold ≠ assigns second hundredfold) :
    ¬ (∀ i j, assigns i hundredfold = assigns j hundredfold) := fun h => difference (h first second)

/-- II-II.152.5, arg. 3. The objector invokes those who sing a new song and follow the Lamb in Revelation 14. Exclusiveness of a particular mark of imitation establishes a difference without deciding closeness to Christ under all forms of imitation. -/
theorem revelations_new_song_designates_a_particular_joy_without_ranking_every_form_of_conformity_to_christ
    {P : Type}
    (singsNewSong followsChrist : P → Prop)
    (first other : P)
    (song : singsNewSong first)
    (otherWay : followsChrist other ∧ ¬ singsNewSong other) :
    singsNewSong first ∧ ¬ (∀ p, followsChrist p → singsNewSong p) := ⟨song,fun h => otherWay.2 (h other otherWay.1)⟩

/-- II-II.152.5, s. c.. Augustine appeals to the liturgical remembrance of martyrs and consecrated women and to comparison with monastic life. The liturgical order gives a conclusion about absolute priority only under the interpretation that it signifies precedence in the respect being compared. -/
theorem augustines_liturgical_comparison_supplies_a_counterinstance_to_unrestricted_supremacy
    {V : Type}
    (precedes higher : V → V → Prop)
    (martyrdom virginity : V)
    (practice : precedes martyrdom virginity)
    (augustine : ∀ x y, precedes x y → higher x y) :
    ¬ (∀ x, ¬ higher x virginity) := fun h => h martyrdom (augustine martyrdom virginity practice)

/-- II-II.152.5, ad 1. The reply restricts what Cyprian’s words compare. One virtue above the other two forms of chastity and another practice above it is consistent with the stated restricted superlative. -/
theorem cyprians_comparison_with_married_and_widowed_chastity_is_satisfied_without_deciding_every_other_precedence
    {V : Type}
    (higher : V → V → Prop)
    (virginity widowhood marriage other : V)
    (comparisons : higher virginity widowhood ∧ higher virginity marriage)
    (otherRank : higher other virginity) :
    (higher virginity widowhood ∧ higher virginity marriage) ∧ ¬ (∀ v, ¬ higher v virginity) := ⟨comparisons,fun h => h other otherRank⟩

inductive Yield where | thirty | sixty | hundred deriving DecidableEq
inductive Referent where | married | widowed | virgins | martyrs deriving DecidableEq

def jerome : Yield → Referent
  | .thirty => .married
  | .sixty => .widowed
  | .hundred => .virgins

def augustine : Yield → Referent
  | .thirty => .married
  | .sixty => .virgins
  | .hundred => .martyrs

theorem jerome_and_augustine_agree_on_the_thirtyfold_yield_and_give_different_readings_of_sixty_and_a_hundred :
    (∀ y, jerome y = augustine y ↔ y = .thirty) ∧
    jerome .hundred = .virgins ∧ augustine .sixty = .virgins ∧ augustine .hundred = .martyrs := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro y
  cases y <;> decide

/-- II-II.152.5, ad 3. Augustine’s reading of Revelation describes a joy proper to one state. Aquinas distinguishes a greater number of respects from the intensity of spiritual adherence. The two orderings can differ. -/
theorem following_christ_in_an_additional_respect_does_not_establish_greater_closeness_in_every_respect
    {P : Type}
    (moreRespects closerInMind : P → P → Prop)
    (first second : P)
    (scope : moreRespects first second)
    (intensity : ¬ closerInMind first second) :
    ¬ (∀ x y, moreRespects x y → closerInMind x y) := fun h => intensity (h first second scope)

end Aquinas.ComparingStatesPersonsAndTheParablesThreeYieldsDisputed
