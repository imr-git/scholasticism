import Scholasticism.Aquinas.TheChildInPrisonAndTheThreeStepsOfIntellectualAscent

namespace Aquinas.Prima

/-- ST I. 94.3, arg. 1 The three sources of species. -/
theorem excluding_experience_and_innateness_leaves_infusion_open_and_does_not_settle_the_kind_of_science_it_produces
    (Item : Type)
    (first received : Item)
    (byExperience byNature byGift sameScience : Item → Prop)
    (present : (byExperience first ∨ byNature first ∨ byGift first))
    (excluded : ¬ byExperience first ∧ ¬ byNature first)
    (comparison : byGift received ∧ sameScience received)
    : byGift first ∧ ¬ (∀ x, byGift x → ¬ sameScience x) := by
  have g : byGift first := present.elim (fun e => (excluded.1 e).elim) (fun h => h.elim (fun n => (excluded.2 n).elim) id)
  exact ⟨g,fun all => all _ comparison.1 comparison.2⟩

/-- ST I. 94.3, arg. 2 The first of a series. -/
theorem one_natural_kind_can_include_a_first_teacher_and_later_learners_whose_initial_possession_of_science_differs
    (Person : Type)
    (founder pupil : Person)
    (human teachesInitially learnsLater prepared : Person → Prop)
    (species : human founder ∧ human pupil)
    (roles : teachesInitially founder ∧ learnsLater pupil)
    (office : ∀ x, teachesInitially x → prepared x)
    (learner : ¬ prepared pupil)
    : (human founder ∧ human pupil ∧ founder ≠ pupil) ∧ ¬ (∀ x y, human x → human y → (prepared x ↔ prepared y)) := by
  have f := office _ roles.1
  exact ⟨⟨species.1,species.2,fun e => learner (e ▸ f)⟩,fun all => learner ((all _ _ species.1 species.2).mp f)⟩

/-- ST I. 94.3, arg. 3 Two measures of progress. -/
theorem growth_in_merit_and_growth_in_experiential_knowledge_do_not_require_a_larger_set_of_naturally_known_conclusions
    (Stage Fact : Type)
    (first later : Stage)
    (fact : Fact)
    (knows experienced : Stage → Fact → Prop)
    (merit : Stage → Nat)
    (scope : ∀ x, knows first x ↔ knows later x)
    (known : knows first fact)
    (newExperience : ¬ experienced first fact ∧ experienced later fact)
    (growth : merit first < merit later)
    : (knows later fact ∧ experienced later fact) ∧ first ≠ later ∧ ¬ (∃ x, knows later x ∧ ¬ knows first x) ∧ merit first < merit later := by
  exact ⟨⟨(scope _).mp known,newExperience.2⟩,fun e => newExperience.1 (e ▸ newExperience.2),fun ⟨x,h,n⟩ => n ((scope x).mpr h),growth⟩

/-- ST I. 94.3, s. c. From naming to knowledge. -/
theorem the_names_assigned_to_the_animals_yield_an_inference_about_their_natures_under_a_premise_about_fitting_naming
    (Thing : Type)
    (animal named fits known : Thing → Prop)
    (unnamed : Thing)
    (narrative : ∀ x, animal x → named x)
    (fitting : ∀ x, animal x → named x → fits x)
    (interpretation : ∀ x, fits x → known x)
    (boundary : ¬ animal unnamed ∧ ¬ known unnamed)
    : (∀ x, animal x → known x) ∧ ¬ (∀ x, known x) := by
  exact ⟨fun x h => interpretation _ (fitting _ h (narrative _ h)),fun all => boundary.2 (all _)⟩

/-- ST I. 94.3, co. The source of a second person’s knowledge. -/
theorem the_requirement_for_a_first_teacher_follows_from_the_order_of_actual_instruction_and_has_a_determinate_range
    (Fact : Type)
    (teachable assigned initiallyKnows : Fact → Prop)
    (appointment : ∀ f, teachable f → assigned f)
    (initialTeacher : ∀ f, assigned f → initiallyKnows f)
    : (∀ f, teachable f → initiallyKnows f) ∧ (∀ f, ¬ initiallyKnows f → ¬ teachable f) := by
  have h := fun f t => initialTeacher f (appointment f t)
  exact ⟨h,fun f n t => n (h f t)⟩

/-- ST I. 94.3, co. The extent of the gift. -/
theorem the_natural_conclusions_the_governors_revealed_instruction_and_the_number_of_stones_in_the_river_have_different_grounds
    (Fact : Type)
    (natural revelation stones : Fact)
    (byStudy needed known : Fact → Prop)
    (science : byStudy natural)
    (revealed : needed revelation ∧ ¬ byStudy revelation)
    (included : ∀ x, byStudy x → known x)
    (office : ∀ x, needed x → known x)
    (extent : ∀ x, known x → needed x ∨ byStudy x)
    (count : ¬ needed stones ∧ ¬ byStudy stones)
    : (known natural ∧ known revelation ∧ ¬ known stones) ∧ (∃ f, known f ∧ ¬ byStudy f) ∧ ¬ (∀ f, known f) := by
  have h := knowledge_needed_for_governance_does_not_extend_to_arbitrary_particulars Fact revelation stones needed known byStudy revealed.1 office extent count
  exact ⟨⟨included _ science,h.1,h.2⟩,⟨revelation,h.1,revealed.2⟩,fun all => h.2 (all _)⟩

/-- ST I. 94.3, ad 1 The analogy of restored sight. -/
theorem the_eyes_of_the_man_born_blind_illustrate_a_difference_in_origin_without_a_difference_in_the_kind_of_power
    (Effect : Type)
    (healed ordinary : Effect)
    (extraordinary naturalCause givesSight : Effect → Prop)
    (powerKind : Effect → Nat)
    (origins : extraordinary healed ∧ ¬ extraordinary ordinary ∧ naturalCause ordinary)
    (sight : givesSight healed ∧ givesSight ordinary)
    (specific : ∀ a b, givesSight a → givesSight b → powerKind a = powerKind b)
    : (powerKind healed = powerKind ordinary ∧ healed ≠ ordinary) ∧ ¬ (∀ x y, powerKind x = powerKind y → (extraordinary x ↔ extraordinary y)) := by
  have eq := specific _ _ sight.1 sight.2
  exact ⟨⟨eq,fun e => origins.2.1 (e ▸ origins.1)⟩,fun all => origins.2.1 ((all _ _ eq).mp origins.1)⟩

/-- ST I. 94.3, ad 2 What the order of origin requires. -/
theorem the_first_teachers_office_can_require_an_initial_endowment_which_subsequent_members_of_the_same_species_can_acquire_later
    (Person : Type)
    (adam successor : Person)
    (firstTeacher human equippedNow equippedLater : Person → Prop)
    (same : human adam ∧ human successor)
    (office : firstTeacher adam)
    (needs : ∀ x, firstTeacher x → equippedNow x)
    (order : ¬ equippedNow successor ∧ equippedLater successor)
    : (equippedNow adam ∧ equippedLater successor) ∧ ¬ firstTeacher successor ∧ ¬ (∀ x, human x → equippedNow x) := by
  exact ⟨⟨needs _ office,order.2⟩,fun f => order.1 (needs _ f),fun all => order.1 (all _ same.2)⟩

/-- ST I. 94.3, ad 3 Two ways of learning something new. -/
theorem later_experience_can_add_a_mode_to_a_known_natural_truth_while_later_revelation_adds_a_new_supernatural_truth
    (Fact : Type)
    (natural revealed : Fact)
    (initially finallyKnown byExperience newlyDisclosed : Fact → Prop)
    (naturalKnown : initially natural ∧ finallyKnown natural ∧ byExperience natural)
    (addition : ¬ initially revealed ∧ newlyDisclosed revealed)
    (disclosure : ∀ x, newlyDisclosed x → finallyKnown x)
    : (initially natural ∧ byExperience natural) ∧ (finallyKnown revealed ∧ ¬ initially revealed) ∧ natural ≠ revealed ∧ ¬ (∀ x, finallyKnown x → initially x) := by
  have h := disclosure _ addition.2
  exact ⟨⟨naturalKnown.1,naturalKnown.2.2⟩,⟨h,addition.1⟩,fun e => addition.1 (e ▸ naturalKnown.1),fun all => addition.1 (all _ h)⟩

/-- ST I. 94.3, ad 3 The boundary of human instruction. -/
theorem teaching_another_the_truth_he_learns_does_not_make_the_teacher_the_subject_whose_personal_act_merits
    (Person Act : Type)
    (teacher student : Person)
    (deed : Act)
    (teaches : Person → Person → Prop)
    (performs credited : Person → Act → Prop)
    (lesson : teaches teacher student)
    (action : performs student deed ∧ ¬ performs teacher deed)
    (attribution : ∀ p a, credited p a ↔ performs p a)
    : (teaches teacher student ∧ credited student deed) ∧ ¬ credited teacher deed ∧ ¬ (∀ p q, teaches p q → credited q deed → credited p deed) := by
  have c := (attribution _ _).mpr action.1
  have n := fun h => action.2 ((attribution _ _).mp h)
  exact ⟨⟨lesson,c⟩,n,fun all => n (all _ _ lesson c)⟩

end Aquinas.Prima
