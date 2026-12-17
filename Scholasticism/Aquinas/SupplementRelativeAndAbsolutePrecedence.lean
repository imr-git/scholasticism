import Scholasticism.Aquinas.SupplementWorksAndKindsOfHonor

namespace Aquinas.Supplement

/-- ST Suppl. 96.12, arg. 1 Following the Lamb. -/
theorem an_exclusive_song_distinguishes_a_group_without_ranking_its_title_above_every_other_title
    (Kind : Type)
    (virgin martyr : Kind)
    (sings : Kind → Prop)
    (honor : Kind → Nat)
    (privilege : sings virgin ∧ ¬ sings martyr)
    (independentRank : honor virgin < honor martyr)
    : virgin ≠ martyr ∧ ¬ (∀ k, honor k ≤ honor virgin) := ⟨fun h => privilege.2 (h ▸ privilege.1),fun h => (Nat.not_le_of_lt independentRank) (h _)⟩

/-- ST Suppl. 96.12, arg. 2 Cyprian’s description of a distinguished portion. -/
theorem a_comparison_within_a_flock_reaches_absolute_precedence_only_if_its_comparison_class_is_unrestricted
    (Kind : Type)
    (virgin : Kind)
    (firstInClass firstAbsolute : Kind → Prop)
    (citation : firstInClass virgin)
    (otherMeasure : ¬ firstAbsolute virgin)
    : ¬ (∀ k, firstInClass k → firstAbsolute k) := Aquinas.VirginityAndPurpose.preeminence_in_a_genus_does_not_entail_preeminence_among_all_virtues firstInClass firstAbsolute virgin citation otherMeasure

/-- ST Suppl. 96.12, arg. 3 The comparison attributed to Haymo. -/
theorem ranking_a_combination_alongside_another_martyr_does_not_by_itself_order_every_uncombined_title
    (combined marriedMartyr virginAlone : Nat)
    (comparison : combined = marriedMartyr)
    (contribution : virginAlone < combined)
    : virginAlone < marriedMartyr := comparison ▸ contribution

/-- ST Suppl. 96.12, arg. 4 Honor for labor in teaching. -/
theorem earthly_double_honor_ranks_heavenly_titles_only_if_the_analogy_preserves_the_comparative_order
    (Kind : Type)
    (teacher : Kind)
    (earthly heavenly : Kind → Nat)
    (ecclesial : ∀ k, earthly k ≤ earthly teacher)
    (correspondence : ∀ x y, earthly x ≤ earthly y → heavenly x ≤ heavenly y)
    : ∀ k, heavenly k ≤ heavenly teacher := fun k => correspondence _ _ (ecclesial k)

/-- ST Suppl. 96.12, co. Three respects of precedence. -/
theorem overall_priority_by_the_intrinsic_severity_of_the_trial_can_coexist_with_other_conditional_maxima
    (severityM severityV severityT exposureM exposureV objectM objectT : Nat)
    (overall : Nat → Nat)
    (severity : severityV < severityM ∧ severityT < severityM)
    (hazard : exposureM < exposureV)
    (content : objectM < objectT)
    (priority : ∀ x y, x < y → overall x < overall y)
    : (overall severityV < overall severityM ∧ overall severityT < overall severityM) ∧ exposureM < exposureV ∧ objectM < objectT := ⟨⟨priority _ _ severity.1,priority _ _ severity.2⟩,hazard,content⟩

/-- ST Suppl. 96.12, ad 1 One answer to all the comparisons. -/
theorem the_joint_solution_preserves_the_precise_respect_in_which_another_title_can_excel
    (m v t em ev om ot : Nat)
    (overall : Nat → Nat)
    (intrinsic : v < m ∧ t < m)
    (hazard : em < ev)
    (intellect : om < ot)
    (priority : ∀ x y, x < y → overall x < overall y)
    : em < ev ∧ om < ot := (overall_priority_by_the_intrinsic_severity_of_the_trial_can_coexist_with_other_conditional_maxima m v t em ev om ot overall intrinsic hazard intellect priority).2

/-- ST Suppl. 96.13, arg. 1 The final point of a magnitude. -/
theorem a_fixed_upper_bound_excludes_variation_only_if_every_recipient_attains_that_same_bound
    (Person : Type)
    (first second : Person)
    (measure : Person → Nat)
    (endpoint : Nat)
    (firstAt : measure first = endpoint)
    (secondAt : measure second = endpoint)
    : measure first = measure second := firstAt.trans secondAt.symm

/-- ST Suppl. 96.13, arg. 2 A negation has no degree. -/
theorem making_the_reward_a_function_only_of_an_identical_privative_condition_would_equalize_the_two_instances
    (Person : Type)
    (one two : Person)
    (absence : Person → Bool)
    (grade : Bool → Nat)
    (samePrivation : absence one = absence two)
    : grade (absence one) = grade (absence two) := congrArg grade samePrivation

/-- ST Suppl. 96.13, s. c. 1 Added to the golden crown. -/
theorem unequal_essential_rewards_would_force_unequal_added_rewards_only_if_the_added_measure_reflects_the_base_order
    (baseOne baseTwo : Nat)
    (added : Nat → Nat)
    (unequal : baseOne < baseTwo)
    (follows : ∀ x y, x < y → added x < added y)
    : added baseOne < added baseTwo := follows _ _ unequal

/-- ST Suppl. 96.13, co. Two measures of the meritorious act. -/
theorem the_essential_and_accidental_ranks_can_run_in_opposite_directions_for_two_witnesses
    (Person : Type)
    (first second : Person)
    (work charity : Person → Nat)
    (kindGrade : work second < work first)
    (rootGrade : charity first < charity second)
    : (work second < work first ∧ charity first < charity second) ∧ ¬ (∀ x y, work x < work y → charity x < charity y) := ⟨⟨kindGrade,rootGrade⟩,a_difference_in_the_type_of_work_does_not_fix_its_rank_by_charity _ _ _ _ _ kindGrade rootGrade⟩

/-- ST Suppl. 96.13, ad 1 Perfection in a species. -/
theorem membership_in_one_kind_of_perfect_work_is_compatible_with_unequal_grades_in_its_instances
    (Kind : Type)
    (one two : Kind)
    (inClass : Kind → Prop)
    (grade : Kind → Nat)
    (members : inClass one ∧ inClass two)
    (varying : grade one < grade two)
    : ¬ (∀ x y, inClass x → inClass y → grade x = grade y) := fun h => (Nat.ne_of_lt varying) (h _ _ members.1 members.2)

/-- ST Suppl. 96.13, ad 2 Degrees of avoiding the contrary. -/
theorem an_equal_boolean_absence_can_coexist_with_unequal_distance_from_its_contrary
    (Person : Type)
    (one two : Person)
    (absent : Person → Bool)
    (distance : Person → Nat)
    (bareState : absent one = absent two)
    (steps : distance one < distance two)
    : absent one = absent two ∧ distance one ≠ distance two := ⟨bareState,Nat.ne_of_lt steps⟩

end Aquinas.Supplement
