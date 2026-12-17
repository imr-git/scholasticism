import Scholasticism.Lombard.BodiesAndOrdersArguments
import Scholasticism.Aquinas.WhatCanCountAsEvidenceForTheNumberOfAngels

namespace Aquinas.Prima

/-- ST I. 50.4, arg. 1 The most perfect attribute and the last difference. -/
theorem sharing_intellectuality_implies_sharing_a_species_only_if_it_is_the_ultimate_specific_difference
    (Person Kind : Type)
    (left right : Person)
    (intellectual : Person → Prop)
    (lastDifference species : Person → Kind)
    (minds : intellectual left ∧ intellectual right)
    (finality : ∀ x y, intellectual x → intellectual y → lastDifference x = lastDifference y)
    (criterion : ∀ x y, lastDifference x = lastDifference y → species x = species y)
    : lastDifference left = lastDifference right ∧ species left = species right := by
  have d := finality _ _ minds.1 minds.2
  exact ⟨d,criterion _ _ d⟩

/-- ST I. 50.4, arg. 2 Clarity of intellect as a degree. -/
theorem variation_in_acuity_preserves_one_species_if_it_is_a_variation_in_the_intensity_of_one_and_the_same_form
    (Person Kind : Type)
    (left right : Person)
    (form species : Person → Kind)
    (acuity : Person → Nat)
    (oneForm : form left = form right)
    (difference : acuity left < acuity right)
    (intensity : ∀ x y, form x = form y → species x = species y)
    : species left = species right ∧ left ≠ right := by
  exact ⟨intensity _ _ oneForm,fun e => Nat.ne_of_lt difference (congrArg acuity e)⟩

/-- ST I. 50.4, arg. 3 The division into souls and angels. -/
theorem a_common_species_on_one_side_of_a_division_does_not_make_the_species_on_its_other_side_uniform
    (Person Kind : Type)
    (soul first second : Person)
    (isSoul angel : Person → Prop)
    (species : Person → Kind)
    (uniform : ∀ x, isSoul x → species x = species soul)
    (otherSide : angel first ∧ angel second)
    (exclusive : ∀ x, angel x → ¬ isSoul x)
    (varied : species first ≠ species second)
    : (¬ isSoul first ∧ ¬ isSoul second) ∧ ((∀ x, isSoul x → species x = species soul) ∧ ¬ (∀ x y, angel x → angel y → species x = species y)) := ⟨⟨exclusive _ otherSide.1,exclusive _ otherSide.2⟩,uniform,fun rule => varied (rule _ _ otherSide.1 otherSide.2)⟩

/-- ST I. 50.4, arg. 4 What is being multiplied. -/
theorem a_requirement_of_many_angels_does_not_decide_whether_the_multiplicity_lies_within_one_species
    (Person Kind : Type)
    (left right : Person)
    (species : Person → Kind)
    (many : left ≠ right)
    (oneToOne : ∀ x y, species x = species y → x = y)
    : (left ≠ right ∧ species left ≠ species right) ∧ ¬ (∃ x y, species x = species y ∧ x ≠ y) := by
  exact ⟨⟨many,fun s => many (oneToOne _ _ s)⟩,fun ⟨x,y,s,d⟩ => d (oneToOne _ _ s)⟩

/-- ST I. 50.4, s. c. How Dionysius’s hierarchy enters the argument. -/
theorem an_order_can_contain_unequal_ranks_without_settling_whether_the_ranks_are_differences_of_species
    (Person Kind : Type)
    (first second : Person)
    (order species : Person → Kind)
    (dignity : Person → Nat)
    (sameOrder : order first = order second)
    (ranks : dignity first < dignity second)
    (essential : ∀ x y, species x = species y → dignity x = dignity y)
    : (order first = order second ∧ species first ≠ species second) ∧ ¬ (∀ x y, order x = order y → dignity x = dignity y) := by
  have h := Lombard.one_heavenly_order_can_include_members_with_unequal_dignity first second order dignity sameOrder ranks
  exact ⟨⟨sameOrder,fun e => Nat.ne_of_lt ranks (essential _ _ e)⟩,h⟩

/-- ST I. 50.4, co. The three proposed levels of sameness. -/
theorem the_material_individuation_premise_rules_out_two_distinct_angels_of_one_species_even_within_one_order
    (Person Kind : Type)
    (left right : Person)
    (species order : Person → Kind)
    (angel materiallyIndividuated : Person → Prop)
    (individuation : ∀ x y, x ≠ y → species x = species y → materiallyIndividuated x)
    (immaterial : ∀ x, angel x → ¬ materiallyIndividuated x)
    (members : angel left ∧ angel right)
    (ranks : order left = order right)
    (distinct : left ≠ right)
    : (order left = order right ∧ species left ≠ species right) ∧ ¬ (∀ x y, angel x → angel y → order x = order y → species x = species y) := by
  have d := distinct_angels_differ_in_species Person Kind species angel materiallyIndividuated individuation immaterial left right members.1 distinct
  exact ⟨⟨ranks,d⟩,fun rule => d (rule _ _ members.1 members.2 ranks)⟩

/-- ST I. 50.4, co. Two whitenesses and a separated form. -/
theorem the_whitenesses_of_two_subjects_cannot_be_multiplied_by_the_same_rule_after_their_recipients_are_removed
    (Kind : Type)
    (white : Kind)
    (individual subsists receivable designatedMatter doubledBySubjects : Kind → Prop)
    (alone : subsists white)
    (notReceived : ∀ f, subsists f → ¬ receivable f)
    (criterion : ∀ f, subsists f → ¬ receivable f → individual f)
    (matter : ∀ f, designatedMatter f → receivable f)
    (doubling : ∀ f, doubledBySubjects f → designatedMatter f)
    : (individual white ∧ ¬ designatedMatter white) ∧ ¬ doubledBySubjects white := by
  have h := Aquinas.MatterAndSubsistence.individuation_by_subsistence_need_not_involve_a_material_receiver white individual subsists receivable designatedMatter alone notReceived criterion matter
  exact ⟨⟨h.1,h.2.1⟩,fun d => h.2.1 (doubling _ d)⟩

/-- ST I. 50.4, co. The conditional argument granting spiritual matter. -/
theorem the_alternative_of_spiritual_matter_would_distinguish_receptive_powers_and_even_genera_on_the_stated_account
    (Person Kind : Type)
    (left right : Person)
    (power genus species : Person → Kind)
    (quantitativeDifference : Prop)
    (different : power left ≠ power right)
    (incorporeal : ¬ quantitativeDifference)
    (genera : ∀ x y, power x ≠ power y → genus x ≠ genus y)
    (speciesRule : ∀ x y, species x = species y → genus x = genus y)
    : (¬ quantitativeDifference ∧ genus left ≠ genus right) ∧ species left ≠ species right := by
  have g := genera _ _ different
  exact ⟨⟨incorporeal,g⟩,fun h => g (speciesRule _ _ h)⟩

/-- ST I. 50.4, ad 1 The example from irrational animals. -/
theorem a_common_sensitive_nature_can_be_specified_in_more_than_one_way_without_adding_a_higher_kind_of_soul
    (Person Kind : Type)
    (first second : Person)
    (sensitive higherSoul : Person → Prop)
    (determination species : Person → Kind)
    (nature : sensitive first ∧ sensitive second)
    (ceiling : ¬ higherSoul first ∧ ¬ higherSoul second)
    (levels : determination first ≠ determination second)
    (determines : ∀ a b, species a = species b → determination a = determination b)
    : ((sensitive first ∧ sensitive second) ∧ (¬ higherSoul first ∧ ¬ higherSoul second)) ∧ species first ≠ species second := ⟨⟨nature,ceiling⟩,fun h => levels (determines _ _ h)⟩

/-- ST I. 50.4, ad 2 Two senses of more and less. -/
theorem intensity_of_one_form_and_rank_of_different_forms_have_different_consequences_for_species
    (Kind : Type)
    (mild intense fire air : Kind)
    (species : Kind → Kind)
    (strength grade : Kind → Nat)
    (intensity : species mild = species intense ∧ strength mild < strength intense)
    (rank : grade air < grade fire)
    (settled : ∀ x y, species x = species y → grade x = grade y)
    : (species mild = species intense ∧ mild ≠ intense) ∧ species fire ≠ species air := by
  exact ⟨⟨intensity.1,fun e => Nat.ne_of_lt intensity.2 (congrArg strength e)⟩,fun e => Nat.ne_of_lt rank (settled _ _ e.symm)⟩

/-- ST I. 50.4, ad 3 The greater good of the species. -/
theorem adding_a_species_can_increase_specific_variety_where_adding_another_individual_of_an_existing_species_does_not
    (Kind : Type)
    (newKind oldKind : Kind)
    (persons kinds : Kind → Nat)
    (better : Kind → Kind → Prop)
    (increase : persons newKind = persons oldKind)
    (variety : kinds oldKind < kinds newKind)
    (priority : ∀ x y, persons x = persons y → kinds y < kinds x → better x y)
    : better newKind oldKind ∧ newKind ≠ oldKind := by
  exact ⟨priority _ _ increase variety,fun e => Nat.ne_of_lt variety (congrArg kinds e.symm)⟩

/-- ST I. 50.4, ad 4 Indefinite numerical addition and the intended order. -/
theorem unbounded_repetition_of_individuals_has_no_last_stage_that_would_supply_the_agents_determinate_goal

    : (∀ n : Nat, n < n+1) ∧ ¬ (∃ last : Nat, ∀ n : Nat, n ≤ last) := by
  exact ⟨Nat.lt_succ_self,the_existence_of_ordered_degrees_does_not_supply_a_worst_degree_even_with_a_minimum.2⟩

end Aquinas.Prima
