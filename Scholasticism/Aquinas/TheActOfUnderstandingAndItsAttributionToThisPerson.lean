import Scholasticism.Aquinas.TheSpiritRequestedInHilarysPrayer

namespace Aquinas.Prima

/-- ST I. 76.1, arg. 1 The scope of separation in On the Soul. -/
theorem the_separate_intellect_in_aristotle_would_exclude_a_form_of_the_body_if_separation_of_a_power_applied_to_the_entire_soul
    (Kind : Type)
    (soul : Kind)
    (independentPower separatedSubstance informs : Kind → Prop)
    (faculty : independentPower soul)
    (transfer : ∀ x, independentPower x → separatedSubstance x)
    (incompatible : ∀ x, separatedSubstance x → ¬ informs x)
    : separatedSubstance soul ∧ ¬ informs soul := by
  have h := transfer _ faculty
  exact ⟨h,incompatible _ h⟩

/-- ST I. 76.1, arg. 2 Proportion between matter and form. -/
theorem a_form_determined_throughout_by_its_bodys_one_material_nature_would_be_barred_from_knowing_at_least_one_nature
    (Person Kind : Type)
    (intellect : Person)
    (informs fixed : Person → Prop)
    (knows : Person → Kind → Prop)
    (range : ∀ k, knows intellect k)
    (proportion : ∀ p, informs p → fixed p)
    (exclusion : ∀ p, fixed p → (∃ k, ¬ knows p k))
    : ¬ fixed intellect ∧ ¬ informs intellect := by
  have n := fun h => (exclusion _ h).elim fun k barred => barred (range k)
  exact ⟨n,fun h => n (proportion _ h)⟩

/-- ST I. 76.1, arg. 3 What a bodily organ can receive. -/
theorem universal_reception_excludes_the_intellect_as_act_of_an_organ_but_excludes_an_informing_soul_only_under_a_further_identification
    (Kind : Type)
    (soul : Kind)
    (universal individual organic informs : Kind → Prop)
    (knowledge : universal soul)
    (limits : ∀ x, universal x → ¬ individual x)
    (mode : ∀ x, organic x → individual x)
    (transfer : ∀ x, informs x → organic x)
    : ¬ organic soul ∧ ¬ informs soul := by
  have n := fun h => limits _ knowledge (mode _ h)
  exact ⟨n,fun h => n (transfer _ h)⟩

/-- ST I. 76.1, arg. 4 The source of a power and its exercise. -/
theorem assigning_every_power_of_an_informing_soul_to_the_body_conflicts_with_its_nonorganic_intellectual_act
    (Person Kind : Type)
    (soul : Person)
    (intellect : Kind)
    (informs : Person → Prop)
    (powerOf : Kind → Person → Prop)
    (organic : Kind → Prop)
    (proper : powerOf intellect soul)
    (activity : ¬ organic intellect)
    (derivation : ∀ p k, informs p → powerOf k p → organic k)
    : ¬ informs soul ∧ ¬ (∀ k, powerOf k soul → organic k) := by
  exact ⟨fun i => activity (derivation _ _ i proper),fun all => activity (all _ proper)⟩

/-- ST I. 76.1, arg. 5 That by which another exists. -/
theorem being_what_gives_another_its_existence_would_exclude_subsistence_only_if_a_form_could_never_share_in_the_being_it_gives
    (Kind : Type)
    (soul : Kind)
    (subsists informs givesBeing : Kind → Prop)
    (self : subsists soul)
    (function : ∀ x, informs x → givesBeing x)
    (exclusivity : ∀ x, givesBeing x → ¬ subsists x)
    : ¬ givesBeing soul ∧ ¬ informs soul := by
  have n := fun h => exclusivity _ h self
  exact ⟨n,fun i => n (function _ i)⟩

/-- ST I. 76.1, arg. 6 The enduring inclination and its exercise. -/
theorem survival_after_the_bodys_death_defeats_an_informing_soul_only_if_essential_embodiment_means_continuous_actual_union
    (Kind : Type)
    (afterDeath : Kind)
    (lives united : Kind → Prop)
    (isForm : Prop)
    (survival : lives afterDeath)
    (death : ¬ united afterDeath)
    (always : isForm → (∀ t, lives t → united t))
    : ¬ (∀ t, lives t → united t) ∧ ¬ isForm := by
  have n := fun (h : ∀ t, lives t → united t) => death (h _ survival)
  exact ⟨n,fun h => n (always h)⟩

/-- ST I. 76.1, s. c. The constitutive difference of the human species. -/
theorem the_principle_supplying_human_rationality_is_its_form_given_the_account_of_specific_difference
    (Kind : Type)
    (intellect humanForm : Kind)
    (suppliesRational : Kind → Prop)
    (activity : suppliesRational intellect)
    (form : suppliesRational humanForm)
    (unique : ∀ x y, suppliesRational x → suppliesRational y → x = y)
    : intellect = humanForm ∧ (∀ x, suppliesRational x → x = humanForm) := by
  exact ⟨unique _ _ activity form,fun x h => unique _ _ h form⟩

/-- ST I. 76.1, co. Health, science and the soul. -/
theorem the_first_principle_of_this_persons_thinking_informs_the_same_subject_to_which_the_act_is_attributed
    (Person Kind : Type)
    (person intellect : Person)
    (thinking : Kind)
    (acts : Person → Kind → Prop)
    (firstBy : Person → Kind → Person)
    (informs : Person → Person → Prop)
    (thinkingNow : acts person thinking)
    (principle : firstBy person thinking = intellect)
    (actuality : ∀ x f, acts x f → informs (firstBy x f) x)
    : acts person thinking ∧ informs intellect person := by
  exact ⟨thinkingNow,the_principle_by_which_this_person_understands_is_form Person Kind person intellect thinking acts firstBy informs thinkingNow principle actuality⟩

/-- ST I. 76.1, co. The same subject thinks and senses. -/
theorem when_socrates_performs_both_acts_personally_the_intellect_as_a_part_remains_after_the_whole_soul_and_incidental_accounts_are_excluded
    (Person Kind : Type)
    (socrates soul : Person)
    (vision thought : Kind)
    (acts : Person → Kind → Prop)
    (incidental part : Prop)
    (experience : acts socrates vision ∧ acts socrates thought)
    (bodily : ¬ acts soul vision)
    (essential : ¬ incidental)
    (alternatives : acts socrates thought → socrates = soul ∨ incidental ∨ part)
    : (socrates ≠ soul ∧ acts socrates thought) ∧ part := by
  have h := the_human_who_senses_cannot_be_identical_to_the_soul_alone_when_sensation_belongs_to_the_composite Person Kind socrates soul vision acts experience.1 bodily
  exact ⟨⟨h.1.1,experience.2⟩,((alternatives experience.2).resolve_left h.1.1).resolve_left essential⟩

/-- ST I. 76.1, co. Averroes on the two subjects. -/
theorem one_intelligible_can_require_both_an_images_contribution_to_truth_and_the_intellect_as_its_recipient_without_identifying_their_subjects
    (Person Kind : Type)
    (image intellect : Person)
    (intelligible : Kind)
    (groundsTruth receives : Person → Kind → Prop)
    (sensible : groundsTruth image intelligible)
    (reception : receives intellect intelligible)
    (differentRoles : ¬ receives image intelligible)
    : (groundsTruth image intelligible ∧ receives intellect intelligible) ∧ image ≠ intellect ∧ ¬ (∀ p f, groundsTruth p f → receives p f) := by
  exact ⟨⟨sensible,reception⟩,fun e => differentRoles (e ▸ reception),fun all => differentRoles (all _ _ sensible)⟩

/-- ST I. 76.1, co. The colored wall. -/
theorem a_wall_supplying_the_color_that_is_seen_does_not_thereby_exercise_the_animals_act_of_sight
    (Person Kind : Type)
    (wall animal : Person)
    (color : Kind)
    (supplies receives sees isSeen : Person → Kind → Prop)
    (object : supplies wall color ∧ isSeen wall color)
    (eye : receives animal color ∧ sees animal color)
    (unseeing : ¬ sees wall color)
    : (isSeen wall color ∧ sees animal color ∧ wall ≠ animal) ∧ ¬ (∀ p f, supplies p f → sees p f) := by
  exact ⟨⟨object.2,eye.2,fun e => unseeing (e ▸ eye.2)⟩,fun all => unseeing (all _ _ object.1)⟩

/-- ST I. 76.1, co. First objection to union as mover. -/
theorem the_priority_of_thinking_to_appetite_and_appetite_to_motion_excludes_explaining_thought_by_the_posterior_motion
    (Kind : Type)
    (thinking appetite motion : Kind)
    (prior : Kind → Kind → Prop)
    (thought : prior thinking appetite)
    (move : prior appetite motion)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ x, ¬ prior x x)
    : prior thinking motion ∧ ¬ prior motion thinking := by
  have h := transitive _ _ _ thought move
  exact ⟨h,fun e => strict _ (transitive _ _ _ h e)⟩

/-- ST I. 76.1, co. Second objection to union as mover. -/
theorem an_immanent_act_in_its_thinking_agent_cannot_be_located_in_a_distinct_patient_only_because_that_agent_moves_it
    (Person Kind : Type)
    (intellect socrates : Person)
    (thinking : Kind)
    (seat : Kind → Person)
    (moves : Person → Person → Prop)
    (action : seat thinking = intellect)
    (distinct : intellect ≠ socrates)
    (motor : moves intellect socrates)
    : (moves intellect socrates ∧ seat thinking ≠ socrates) ∧ ¬ (∀ x y, moves x y → seat thinking = x → seat thinking = y) := by
  have n := fun e => distinct (action.symm.trans e)
  exact ⟨⟨motor,n⟩,fun all => n (all _ _ motor action)⟩

/-- ST I. 76.1, co. Third objection to union as mover. -/
theorem the_carpenters_use_of_a_saw_cannot_explain_a_persons_understanding_if_understanding_has_no_bodily_instrument
    (Kind : Type)
    (cutting thinking : Kind)
    (movedAttribution bodilyTool : Kind → Prop)
    (craft : movedAttribution cutting)
    (instrument : ∀ f, movedAttribution f → bodilyTool f)
    (intellect : ¬ bodilyTool thinking)
    : (bodilyTool cutting ∧ ¬ movedAttribution thinking) ∧ cutting ≠ thinking := by
  have h := instrument _ craft
  exact ⟨⟨h,fun s => intellect (instrument _ s)⟩,fun e => intellect (e ▸ h)⟩

/-- ST I. 76.1, co. Fourth objection to union as mover. -/
theorem an_eyes_act_belongs_to_the_person_without_belonging_to_their_hand_and_mere_motion_does_not_supply_substantial_unity
    (Kind : Type)
    (eye hand human : Kind)
    (sees : Kind → Prop)
    (partOf : Kind → Kind → Prop)
    (wholeOfMoved unity : Prop)
    (vision : sees eye ∧ sees human ∧ ¬ sees hand)
    (parts : partOf eye human ∧ partOf hand human)
    (onlyMotion : wholeOfMoved)
    (accidental : wholeOfMoved → ¬ unity)
    : ¬ (∀ x y w, partOf x w → partOf y w → sees x → sees y) ∧ ¬ unity := by
  exact ⟨fun all => vision.2.2 (all _ _ _ parts.1 parts.2 vision.1),accidental onlyMotion⟩

/-- ST I. 76.1, co. The argument from the human species. -/
theorem the_operation_characteristic_of_a_human_being_identifies_the_specific_form_under_the_principle_relating_form_to_function
    (Person Kind : Type)
    (human : Person)
    (thinking : Kind)
    (source : Person → Kind → Kind)
    (humanForm intellect : Kind)
    (proper : Person → Kind → Prop)
    (function : proper human thinking)
    (cognitive : source human thinking = intellect)
    (nature : ∀ f, proper human f → source human f = humanForm)
    : intellect = humanForm ∧ source human thinking = humanForm := by
  have h := nature _ function
  exact ⟨cognitive.symm.trans h,h⟩

/-- ST I. 76.1, co. The order of natural forms. -/
theorem increasing_the_range_of_operation_beyond_elementary_qualities_can_culminate_in_a_power_without_a_bodily_organ
    (Kind : Type)
    (metal plant animal human : Kind)
    (rank : Kind → Nat)
    (embodied hasNonorganicAct : Kind → Prop)
    (levels : rank metal < rank plant ∧ rank plant < rank animal ∧ rank animal < rank human)
    (caseHuman : embodied human ∧ hasNonorganicAct human)
    : (rank metal < rank human ∧ embodied human ∧ hasNonorganicAct human) ∧ ¬ (∀ x, embodied x → ¬ hasNonorganicAct x) := by
  exact ⟨⟨Nat.lt_trans levels.1 (Nat.lt_trans levels.2.1 levels.2.2),caseHuman⟩,fun all => all _ caseHuman.1 caseHuman.2⟩

/-- ST I. 76.1, co. The alternative of a composite soul. -/
theorem a_constituent_that_first_actualizes_matter_would_itself_be_the_soul_if_the_proposed_composite_were_form_only_in_that_part
    (Kind : Type)
    (compound form : Kind)
    (firstAct : Kind → Prop)
    (different : form ≠ compound)
    (actual : firstAct form)
    (unique : ∀ x y, firstAct x → firstAct y → x = y)
    : ¬ firstAct compound ∧ (∃ x, firstAct x ∧ x ≠ compound) := by
  exact if_a_composite_animates_only_through_one_constituent_then_that_constituent_is_the_first_principle_of_animation Kind compound form firstAct different actual unique

/-- ST I. 76.1, ad 1 The human soul at the boundary of natural inquiry. -/
theorem aristotles_two_claims_about_separation_can_both_hold_when_one_concerns_the_power_and_the_other_the_generation_of_the_composite
    (Person Kind : Type)
    (soul : Person)
    (sight thought : Kind)
    (powerOf : Kind → Person → Prop)
    (organic : Kind → Prop)
    (formInMatter : Person → Prop)
    (human : formInMatter soul)
    (faculties : powerOf sight soul ∧ powerOf thought soul)
    (senses : organic sight)
    (intellect : ¬ organic thought)
    : (formInMatter soul ∧ organic sight ∧ ¬ organic thought) ∧ ¬ (∀ p f, formInMatter p → powerOf f p → organic f) := by
  exact ⟨⟨human,senses,intellect⟩,fun all => intellect (all _ _ human faculties.2)⟩

/-- ST I. 76.1, ad 2 One reply to the second and third objections. -/
theorem the_joint_answer_to_the_second_and_third_objections_requires_independence_of_the_intellectual_power_from_an_organ
    (Person Kind : Type)
    (soul : Person)
    (stone : Kind)
    (informs byOrgan : Person → Prop)
    (universal individual : Person → Kind → Prop)
    (form : informs soul)
    (known : universal soul stone)
    (contrast : ∀ p f, universal p f → ¬ individual p f)
    (organs : ∀ p f, byOrgan p → universal p f → individual p f)
    : (informs soul ∧ universal soul stone ∧ ¬ byOrgan soul) ∧ ¬ (∀ p, informs p → byOrgan p) := by
  have n := fun h => contrast _ _ known (organs _ _ h known)
  exact ⟨⟨form,known,n⟩,fun all => n (all _ form)⟩

/-- ST I. 76.1, ad 4 A form exceeding the matter it actualizes. -/
theorem an_informing_soul_with_one_power_beyond_a_bodily_organ_refutes_the_rule_that_every_power_of_a_form_is_organic
    (Person Kind : Type)
    (soul : Person)
    (thought sight : Kind)
    (formsBody : Person → Prop)
    (belongs organic : Kind → Prop)
    (embodied : formsBody soul)
    (powers : belongs thought ∧ belongs sight)
    (organs : ¬ organic thought ∧ organic sight)
    : (formsBody soul ∧ thought ≠ sight) ∧ ¬ (∀ f, belongs f → organic f) := by
  exact ⟨⟨embodied,fun e => organs.1 (e ▸ organs.2)⟩,fun all => organs.1 (all _ powers.1)⟩

/-- ST I. 76.1, ad 5 The subsisting form communicates being. -/
theorem the_one_act_of_being_of_the_embodied_human_can_remain_the_souls_after_the_composite_ceases
    (Person Kind : Type)
    (soul whole : Person)
    (now later : Nat)
    (being : Kind)
    (hasBeing : Person → Nat → Kind → Prop)
    (union : hasBeing soul now being ∧ hasBeing whole now being)
    (survival : hasBeing soul later being)
    (death : ¬ hasBeing whole later being)
    : (soul ≠ whole ∧ now ≠ later) ∧ (∃ e, hasBeing soul now e ∧ hasBeing whole now e ∧ hasBeing soul later e ∧ ¬ hasBeing whole later e) := by
  exact ⟨⟨fun e => death (e ▸ survival),fun t => death (t ▸ union.2)⟩,⟨being,union.1,union.2,survival,death⟩⟩

/-- ST I. 76.1, ad 6 The light body away from its natural place. -/
theorem an_inclination_to_bodily_union_can_remain_when_the_union_to_which_it_is_directed_has_ceased
    (Kind : Type)
    (embodied separated : Kind)
    (apt united : Kind → Prop)
    (first : apt embodied ∧ united embodied)
    (second : apt separated ∧ ¬ united separated)
    : (apt embodied ∧ apt separated ∧ embodied ≠ separated) ∧ ¬ (∀ t, apt t → united t) := by
  exact ⟨⟨first.1,second.1,fun e => second.2 (e ▸ first.2)⟩,fun all => second.2 (all _ second.1)⟩

end Aquinas.Prima
