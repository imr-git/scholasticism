import Scholasticism.Aquinas.TheIntellectAsAPowerAndTheWholeSoulNamedFromItsHighestPower

namespace Aquinas.Prima

/-- ST I. 79.2, arg. 1 What is required for suffering a change. -/
theorem requiring_matter_for_every_instance_of_being_affected_would_exclude_an_immaterial_intellect_but_also_its_reception_of_truth
    (Kind : Type)
    (intellect : Kind)
    (material receptive learns : Kind → Prop)
    (immaterial : ¬ material intellect)
    (universal : ∀ x, receptive x → material x)
    (reception : ∀ x, learns x → receptive x)
    : ¬ receptive intellect ∧ ¬ learns intellect := by
  have h : ¬ receptive intellect := fun r => immaterial (universal _ r)
  exact ⟨h,fun l => h (reception _ l)⟩

/-- ST I. 79.2, arg. 2 The corruptible passive intellect. -/
theorem aristotles_corruptible_passive_intellect_would_exclude_immortal_receptivity_if_both_uses_of_passive_had_identical_extension
    (Kind : Type)
    (faculty : Kind)
    (perishes namedPassive receptive : Kind → Prop)
    (survives : ¬ perishes faculty)
    (text : ∀ x, namedPassive x → perishes x)
    (identity : ∀ x, receptive x → namedPassive x)
    : ¬ namedPassive faculty ∧ ¬ receptive faculty := by
  have h : ¬ namedPassive faculty := fun p => survives (text _ p)
  exact ⟨h,fun r => h (identity _ r)⟩

/-- ST I. 79.2, arg. 3 The active vegetative powers and the higher intellect. -/
theorem the_higher_rank_of_intellect_would_make_all_its_powers_active_only_if_activity_were_preserved_across_different_objects
    (Kind : Type)
    (nutrition intellect : Kind)
    (rank : Kind → Nat)
    (active : Kind → Prop)
    (lower : rank nutrition < rank intellect)
    (operation : active nutrition)
    (transfer : ∀ x y, rank x < rank y → active x → active y)
    : active intellect ∧ nutrition ≠ intellect := by
  exact ⟨transfer _ _ lower operation,fun e => Nat.lt_irrefl _ (e ▸ lower)⟩

/-- ST I. 79.2, arg. 3 The immediate setting of Augustine’s maxim. -/
theorem augustines_causal_maxim_excludes_making_spirit_the_passive_material_out_of_which_a_bodily_agent_fashions_its_likeness
    (Kind : Type)
    (body spirit : Kind)
    (rank : Kind → Nat)
    (formsAsMatter : Kind → Kind → Prop)
    (superiority : rank body < rank spirit)
    (making : ∀ x y, formsAsMatter x y → rank y < rank x)
    : (¬ formsAsMatter body spirit ∧ body ≠ spirit) ∧ ¬ (∀ x y, rank x < rank y → formsAsMatter x y) := by
  have h : ¬ formsAsMatter body spirit := fun f => (Nat.lt_asymm superiority) (making _ _ f)
  exact ⟨⟨h,fun e => Nat.lt_irrefl _ (e ▸ superiority)⟩,fun all => h (all _ _ superiority)⟩

/-- ST I. 79.2, s. c. The qualification on being affected. -/
theorem aristotles_analogy_between_thinking_and_sensation_calls_for_reception_of_form_while_preserving_the_faculty
    (Kind : Type)
    (learning : Kind)
    (receives persists destroyed : Kind → Prop)
    (intelligible : receives learning)
    (intact : persists learning)
    (incompatibility : ∀ e, persists e → ¬ destroyed e)
    : (receives learning ∧ ¬ destroyed learning) ∧ ¬ (∀ e, receives e → destroyed e) := by
  have h := incompatibility _ intact
  exact ⟨⟨intelligible,h⟩,fun all => h (all _ intelligible)⟩

/-- ST I. 79.2, co. Three senses of being affected. -/
theorem illness_health_and_learning_separate_harmful_loss_any_replacement_and_actualization_without_loss
    (Kind : Type)
    (illness healing learning : Kind)
    (harmful replaces actualizes : Kind → Prop)
    (sick : harmful illness ∧ replaces illness)
    (recovered : ¬ harmful healing ∧ replaces healing)
    (acquired : actualizes learning ∧ ¬ replaces learning)
    : (illness ≠ healing ∧ healing ≠ learning ∧ illness ≠ learning) ∧ ¬ (∀ e, replaces e → harmful e) ∧ ¬ (∀ e, actualizes e → replaces e) := by
  exact ⟨⟨fun e => recovered.1 (e ▸ sick.1),fun e => acquired.2 (e ▸ recovered.2),fun e => acquired.2 (e ▸ sick.2)⟩,fun all => recovered.1 (all _ recovered.2),fun all => acquired.2 (all _ acquired.1)⟩

/-- ST I. 79.2, co. Act in the unrestricted range of being. -/
theorem a_finite_intellect_cannot_be_the_underived_actuality_of_the_whole_range_to_which_knowledge_extends
    (Kind : Type)
    (god creature : Kind)
    (infinite original receptive : Kind → Prop)
    (divine : original god)
    (full : ∀ x, original x → infinite x)
    (limited : ¬ infinite creature)
    (division : ∀ x, original x ∨ receptive x)
    : (infinite god ∧ ¬ original creature ∧ receptive creature) ∧ god ≠ creature := by
  have g := full _ divine
  have c : ¬ original creature := fun h => limited (full _ h)
  exact ⟨⟨g,c,(division creature).resolve_left c⟩,fun e => limited (e ▸ g)⟩

/-- ST I. 79.2, co. What is always actual in angelic knowledge. -/
theorem an_angels_connatural_possession_is_compatible_with_later_disclosure_while_the_human_acquires_initially_unpossessed_knowledge
    (Kind : Type)
    (early late : Kind)
    (existsAt naturalForm mystery humanKnows : Kind → Prop)
    (nature : ∀ t, existsAt t → naturalForm t)
    (first : existsAt early ∧ ¬ mystery early)
    (second : existsAt late ∧ mystery late)
    (human : ¬ humanKnows early ∧ humanKnows late)
    : (naturalForm early ∧ naturalForm late ∧ ¬ mystery early ∧ mystery late) ∧ (early ≠ late ∧ ¬ (∀ t, naturalForm t → humanKnows t)) := by
  have h := a_connaturally_possessed_form_precludes_an_initial_lack_while_later_disclosure_can_supply_a_previously_unknown_mystery Kind early late existsAt naturalForm mystery nature first second
  exact ⟨⟨h.2.1.1,h.2.2.1,h.2.1.2,h.2.2.2⟩,⟨fun e => human.1 (e ▸ human.2),fun all => human.1 (all _ h.2.1.1)⟩⟩

/-- ST I. 79.2, ad 1 Actualization without material replacement. -/
theorem a_learner_can_be_receptive_without_having_the_matter_required_for_losing_a_form
    (Person Kind : Type)
    (learner : Person)
    (truth : Kind)
    (initial actual receives : Person → Kind → Prop)
    (receptive material : Person → Prop)
    (before : initial learner truth)
    (learned : actual learner truth)
    (acquire : ∀ x f, initial x f → actual x f → receives x f)
    (category : ∀ x f, receives x f → receptive x)
    (noMatter : ¬ material learner)
    : (receptive learner ∧ ¬ material learner) ∧ ¬ (∀ x, receptive x → material x) := by
  have h := learning_instantiates_reception_in_the_broad_sense Person Kind learner truth initial actual receives receptive before learned acquire category
  exact ⟨⟨h,noMatter⟩,fun all => noMatter (all _ h)⟩

/-- ST I. 79.2, ad 2 Two readings of passive intellect. -/
theorem either_proposed_organic_referent_of_passive_intellect_differs_from_the_incorruptible_receptivity_of_the_possible_intellect
    (Kind : Type)
    (appetite cogitative possible designation : Kind)
    (organic perishable receptive : Kind → Prop)
    (interpretations : designation = appetite ∨ designation = cogitative)
    (organs : organic appetite ∧ organic cogitative)
    (corrupts : ∀ x, organic x → perishable x)
    (intellectual : receptive possible ∧ ¬ perishable possible)
    : (perishable designation ∧ designation ≠ possible) ∧ ¬ (∀ x, receptive x → perishable x) := by
  have o : organic designation := interpretations.elim (fun e => e ▸ organs.1) (fun e => e ▸ organs.2)
  have c := corrupts _ o
  exact ⟨⟨c,fun e => intellectual.2 (e ▸ c)⟩,fun all => intellectual.2 (all _ intellectual.1)⟩

/-- ST I. 79.2, ad 3 Holding the object of comparison fixed. -/
theorem an_agent_can_rank_above_its_own_patient_while_a_receptive_intellect_ranks_above_the_vegetative_agent_of_another_effect
    (Kind : Type)
    (vegetative body intellect : Kind)
    (rank : Kind → Nat)
    (active receptive : Kind → Prop)
    (food : active vegetative)
    (organism : receptive body ∧ rank body < rank vegetative)
    (truth : receptive intellect ∧ rank vegetative < rank intellect)
    : (rank body < rank intellect ∧ rank vegetative < rank intellect) ∧ ¬ (∀ x y, active x → receptive y → rank y ≤ rank x) := by
  exact ⟨⟨Nat.lt_trans organism.2 truth.2,truth.2⟩,fun all => (Nat.not_le_of_lt truth.2) (all _ _ food truth.1)⟩

end Aquinas.Prima
