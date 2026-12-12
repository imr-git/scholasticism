import Scholasticism.Lombard.AngelicGraceAndPowerArguments
import Scholasticism.Aquinas.TheWormTheWhiteWallAndTheWorldInTheMakersMind

namespace Aquinas.Prima

/-- ST I. 93.3, arg. 1 The scope of Augustine’s comparison. -/
theorem an_exclusion_comparing_man_with_stones_plants_and_beasts_does_not_exclude_the_angels_with_whom_he_shares_understanding
    (Being : Type)
    (human angel : Being)
    (lower understands image : Being → Prop)
    (shared : understands human ∧ understands angel)
    (lesser : ∀ x, lower x → ¬ understands x)
    (intellectual : ∀ x, image x ↔ understands x)
    (distinct : angel ≠ human)
    : (∀ x, lower x → ¬ image x) ∧ (image human ∧ image angel) ∧ ¬ (∀ x, image x → x = human) := by
  exact ⟨fun x l i => lesser _ l ((intellectual _).mp i),⟨(intellectual _).mpr shared.1,(intellectual _).mpr shared.2⟩,fun all => distinct (all _ ((intellectual _).mpr shared.2))⟩

/-- ST I. 93.3, arg. 2 Augustine on the immediate formation of a mind. -/
theorem the_absence_of_an_intermediary_between_the_mind_and_its_formative_source_does_not_impose_a_common_degree_on_every_mind_so_formed
    (Mind : Type)
    (human angel : Mind)
    (formedWithoutIntermediary : Mind → Prop)
    (capacity : Mind → Nat)
    (direct : formedWithoutIntermediary human ∧ formedWithoutIntermediary angel)
    (greater : capacity human < capacity angel)
    : (formedWithoutIntermediary human ∧ formedWithoutIntermediary angel) ∧ ¬ (∀ x y, formedWithoutIntermediary x → formedWithoutIntermediary y → capacity x = capacity y) := by
  refine ⟨direct,?_⟩
  intro all
  exact (Nat.ne_of_lt greater) (all _ _ direct.1 direct.2)

/-- ST I. 93.3, arg. 3 Substantial membership and differences in capacity. -/
theorem whole_membership_in_a_substantial_kind_does_not_make_all_kinds_equal_in_their_intellectual_capacity
    (Being Kind : Type)
    (angel human : Being)
    (kind : Being → Kind)
    (membership : Being → Nat)
    (capacity : Kind → Nat)
    (equalMember : membership angel = membership human)
    (ranked : capacity (kind human) < capacity (kind angel))
    : membership angel = membership human ∧ kind angel ≠ kind human ∧ ¬ (∀ x y, membership x = membership y → capacity (kind x) = capacity (kind y)) := by
  refine ⟨equalMember,?_,?_⟩
  · intro eq
    rw [eq] at ranked
    exact (Nat.lt_irrefl _) ranked
  · intro each
    exact (Nat.ne_of_lt ranked) (each _ _ equalMember.symm)

/-- ST I. 93.3, s. c. Gregory’s reading of the seal in Ezekiel. -/
theorem gregorys_seal_of_likeness_can_express_a_higher_natural_grade_in_an_angel_even_when_the_angel_has_a_disordered_will
    (Being : Type)
    (angel human : Being)
    (subtlety image : Being → Nat)
    (seeksPower imitates : Being → Prop)
    (rank : subtlety human < subtlety angel)
    (expression : ∀ x y, subtlety x < subtlety y → image x < image y)
    (ambition : seeksPower angel)
    (will : ∀ x, seeksPower x → ¬ imitates x)
    : (image human < image angel ∧ ¬ imitates angel) ∧ ¬ (∀ x, ¬ imitates x → image x ≤ image human) := by
  have h := Lombard.the_seal_of_likeness_expresses_natural_excellence_even_in_one_who_fails_to_imitate_god_in_will angel human subtlety image seeksPower imitates rank expression ambition will
  exact ⟨h.1,fun each => (Nat.not_le_of_lt h.1.1) (each _ h.1.2)⟩

/-- ST I. 93.3, co. The principal and secondary comparisons. -/
theorem angelic_precedence_in_intellect_can_coexist_with_human_precedence_in_the_analogy_of_generation_and_the_souls_presence
    (Being : Type)
    (angel human : Being)
    (intellect secondary absolute : Being → Being → Prop)
    (first : intellect angel human)
    (analogies : secondary human angel)
    (priority : ∀ x y, intellect x y → absolute x y)
    (strict : ∀ x y, absolute x y → ¬ absolute y x)
    : (absolute angel human ∧ secondary human angel) ∧ ¬ (∀ x y, secondary x y → absolute x y) := by
  have ranks := the_principal_and_secondary_rankings_of_images_can_differ Being angel human intellect secondary absolute first analogies priority
  exact ⟨ranks,fun rule => strict _ _ ranks.1 (rule _ _ analogies)⟩

/-- ST I. 93.3, co. Why the intellect is presupposed. -/
theorem a_generating_animal_supplies_a_counterexample_to_treating_the_secondary_likeness_of_origin_as_sufficient_for_the_divine_image
    (Being : Type)
    (animal : Being)
    (generated likesOrigin intellectual properImage : Being → Prop)
    (birth : generated animal)
    (analogy : ∀ x, generated x → likesOrigin x)
    (kind : ¬ intellectual animal)
    (scope : ∀ x, properImage x → intellectual x)
    : (likesOrigin animal ∧ ¬ properImage animal) ∧ ¬ (∀ x, likesOrigin x → properImage x) := by
  have l := analogy _ birth
  have no : ¬ properImage animal := fun h => kind (scope _ h)
  exact ⟨⟨l,no⟩,fun all => no (all _ l)⟩

/-- ST I. 93.3, ad 1 Where the exclusion ends. -/
theorem restricting_an_exclusion_to_lower_creatures_leaves_room_for_an_intellectual_creature_distinct_from_man
    (Being : Type)
    (angel human : Being)
    (lower intellectual : Being → Prop)
    (excluded : ∀ x, lower x → ¬ intellectual x)
    (minds : intellectual angel ∧ intellectual human)
    (distinct : angel ≠ human)
    : (¬ lower angel ∧ ¬ lower human) ∧ ¬ (∀ x, ¬ lower x → x = human) := by
  have aa : ¬ lower angel := fun l => excluded _ l minds.1
  exact ⟨⟨aa,fun l => excluded _ l minds.2⟩,fun each => distinct (each _ aa)⟩

/-- ST I. 93.3, ad 2 Two fires within one class. -/
theorem two_fires_in_the_highest_class_can_still_differ_in_fineness_just_as_two_minds_in_the_nearest_class_can_differ_in_likeness
    (Being : Type)
    (first second : Being)
    (top : Being → Prop)
    (grade : Being → Nat)
    (members : top first ∧ top second)
    (best : ∀ x y, top x → ¬ top y → grade y < grade x)
    (degrees : grade first < grade second)
    : (∀ x, ¬ top x → grade x < grade first ∧ grade x < grade second) ∧ ¬ (∀ x y, top x → top y → grade x = grade y) := by
  exact ⟨fun x h => ⟨best _ _ members.1 h,best _ _ members.2 h⟩,fun all => (Nat.ne_of_lt degrees) (all _ _ members.1 members.2)⟩

/-- ST I. 93.3, ad 3 Two scopes of more and less. -/
theorem a_fixed_substantial_membership_across_times_and_individuals_is_consistent_with_a_difference_between_species
    (Being Time Kind : Type)
    (human angel : Being)
    (kind : Being → Kind)
    (degree : Kind → Nat)
    (member : Being → Time → Nat)
    (stable : ∀ x t, member x t = 1)
    (difference : degree (kind human) < degree (kind angel))
    : (∀ x y t s, member x t = member y s) ∧ kind human ≠ kind angel ∧ ¬ (∀ x y, degree (kind x) = degree (kind y)) := by
  refine ⟨fun x y t s => (stable x t).trans (stable y s).symm,?_,fun same => (Nat.ne_of_lt difference) (same _ _)⟩
  intro eq
  rw [eq] at difference
  exact (Nat.lt_irrefl _) difference

end Aquinas.Prima
