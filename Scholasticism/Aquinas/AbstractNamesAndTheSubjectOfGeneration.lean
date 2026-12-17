import Scholasticism.Aquinas.TheReferenceOfGodInAGenerationStatement

namespace Aquinas.Prima

/-- ST I. 39.5, arg. 1 Wisdom from wisdom. -/
theorem augustines_two_occurrences_of_wisdom_can_identify_one_perfection_while_the_personal_origin_remains_directed
    (Person Kind : Type)
    (father son : Person)
    (wisdom : Person → Kind)
    (arises : Person → Person → Prop)
    (origin : arises son father)
    (noSelf : ∀ p, ¬ arises p p)
    (common : wisdom son = wisdom father)
    : (∃ p q, arises p q ∧ wisdom p = wisdom q ∧ p ≠ q) ∧ ¬ (∀ p q, arises p q → wisdom p ≠ wisdom q) := by
  have witness := (Lombard.two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication father son wisdom arises origin noSelf common).1
  exact ⟨witness,fun separated => separated _ _ origin common⟩

/-- ST I. 39.5, arg. 2 The analogy with generated creatures. -/
theorem transferring_the_birth_of_a_subject_to_every_inherent_item_would_include_the_nature_in_the_son
    (Person Kind : Type)
    (son : Person)
    (deity : Kind)
    (inSubject : Kind → Person → Prop)
    (born : Person → Prop)
    (comesToBe : Kind → Prop)
    (birth : born son)
    (intrinsic : inSubject deity son)
    (transmission : ∀ p n, born p → inSubject n p → comesToBe n)
    : comesToBe deity ∧ (∃ p, born p ∧ inSubject deity p) := ⟨transmission _ _ birth intrinsic,⟨son,birth,intrinsic⟩⟩

/-- ST I. 39.5, arg. 3 Substituting essence on each side. -/
theorem unrestricted_substitution_of_names_with_the_same_signification_transfers_both_occurrences_in_a_generation_statement
    (Kind Person : Type)
    (god essence : Kind)
    (signifies : Kind → Person)
    (sentence : Kind → Kind → Prop)
    (same : signifies god = signifies essence)
    (birth : sentence god god)
    (replaceSubject : ∀ x y z, signifies x = signifies y → sentence x z → sentence y z)
    (replaceObject : ∀ x y z, signifies x = signifies y → sentence z x → sentence z y)
    : sentence essence god ∧ sentence essence essence := by
  have step := replaceSubject god essence god same birth
  exact ⟨step,replaceObject god essence essence same step⟩

/-- ST I. 39.5, arg. 4 Predication and supposition. -/
theorem the_objection_needs_a_rule_from_predication_to_personal_reference_before_fatherhood_can_transfer
    (Kind Person : Type)
    (essence : Kind)
    (father : Person)
    (predicated canRefer : Kind → Person → Prop)
    (acts : Person → Prop)
    (takesVerb : Kind → Prop)
    (identity : predicated essence father)
    (action : acts father)
    (commonTermRule : ∀ n p, predicated n p → canRefer n p)
    (grammar : ∀ n p, canRefer n p → acts p → takesVerb n)
    : canRefer essence father ∧ takesVerb essence := ⟨commonTermRule _ _ identity,grammar _ _ (commonTermRule _ _ identity) action⟩

/-- ST I. 39.5, arg. 5 A thing generating. -/
theorem erasing_the_subject_supplied_by_thing_would_make_the_affirmative_and_negative_contradict_each_other
    (Kind : Type)
    (personalThing essentialThing : Kind)
    (generating : Kind → Prop)
    (affirmed : generating personalThing)
    (denied : ¬ generating essentialThing)
    : personalThing ≠ essentialThing ∧ ¬ (∀ x y, generating x → ¬ generating y → x = y) := by
  have different : personalThing ≠ essentialThing := fun e => denied (e ▸ affirmed)
  exact ⟨different,fun erase => different (erase _ _ affirmed denied)⟩

/-- ST I. 39.5, arg. 6 The Father as principle of the whole Godhead. -/
theorem taking_the_whole_deity_as_the_direct_object_of_personal_origination_would_require_its_generation_or_spiration
    (Person Kind : Type)
    (father : Person)
    (deity : Kind)
    (source generates spirates : Person → Kind → Prop)
    (sourceReading : source father deity)
    (division : ∀ p x, source p x → generates p x ∨ spirates p x)
    : (generates father deity ∨ spirates father deity) ∧ ¬ (¬ generates father deity ∧ ¬ spirates father deity) := by
  have d := division _ _ sourceReading
  exact ⟨d,fun both => d.elim both.1 both.2⟩

/-- ST I. 39.5, s. c. The proposed object would be the agent itself. -/
theorem one_undivided_essence_and_the_impossibility_of_self_generation_exclude_essential_generation
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (begets : Person → Person → Prop)
    (produces : Kind → Kind → Prop)
    (generation : begets father son)
    (common : nature father = nature son)
    (irreflexive : ∀ n, ¬ produces n n)
    : begets father son ∧ ¬ produces (nature father) (nature son) := ⟨generation,Lombard.substituting_the_same_reality_for_its_begetter_would_give_self_generation _ _ produces common irreflexive⟩

/-- ST I. 39.5, co. The objection Aquinas attributes to Joachim. -/
theorem the_joachim_substitution_reported_by_aquinas_fails_when_one_pairs_the_same_nature_with_distinct_personal_subjects
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (begets : Person → Person → Prop)
    (essentialBirth : Kind → Kind → Prop)
    (generation : begets father son)
    (same : nature father = nature son)
    (noSelf : ∀ x, ¬ essentialBirth x x)
    : (begets father son ∧ ¬ essentialBirth (nature father) (nature son)) ∧ ¬ (∀ p q, begets p q → essentialBirth (nature p) (nature q)) := by
  have caseOfBirth := one_undivided_essence_and_the_impossibility_of_self_generation_exclude_essential_generation _ _ _ _ nature begets essentialBirth generation same noSelf
  exact ⟨caseOfBirth,fun transfer => caseOfBirth.2 (transfer _ _ generation)⟩

/-- ST I. 39.5, co. The two modes of signifying. -/
theorem the_concrete_subject_can_name_the_generator_where_the_abstract_essence_cannot_identify_a_personal_offspring
    (Kind : Type)
    (concrete abstract : Kind)
    (namesOffspring relative essential : Kind → Prop)
    (personUse : namesOffspring concrete)
    (form : essential abstract)
    (relation : ∀ n, namesOffspring n → relative n)
    (rule : ∀ n, relative n → ¬ essential n)
    : (namesOffspring concrete ∧ ¬ namesOffspring abstract) ∧ concrete ≠ abstract := by
  have absent := Lombard.a_relative_offspring_term_cannot_name_nature_as_such abstract namesOffspring relative essential relation rule form
  exact ⟨⟨personUse,absent⟩,fun e => absent (e ▸ personUse)⟩

/-- ST I. 39.5, ad 1 Expounding an unusual patristic expression. -/
theorem the_personal_exposition_of_essence_from_essence_keeps_the_origin_and_the_single_thing_communicated
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (begets : Person → Person → Prop)
    (birth : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (same : nature son = nature father)
    : (begets father son ∧ son ≠ father) ∧ nature son = nature father ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have h := Lombard.to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son father son nature begets birth noSelf same
  exact ⟨⟨birth,h.2.1⟩,h.1,h.2.2⟩

/-- ST I. 39.5, ad 1 Why nature and wisdom stand closer to persons. -/
theorem the_appeal_to_acts_of_subjects_supports_a_relative_order_among_abstract_expressions
    (Kind : Type)
    (nature wisdom essence : Kind)
    (actLinked : Kind → Prop)
    (closer : Kind → Kind → Prop)
    (active : actLinked nature ∧ actLinked wisdom)
    (bare : ¬ actLinked essence)
    (comparison : ∀ n m, actLinked n → ¬ actLinked m → closer n m)
    : closer nature essence ∧ closer wisdom essence ∧ ¬ (∀ n, actLinked n) := ⟨comparison _ _ active.1 bare,comparison _ _ active.2 bare,fun all => bare (all _)⟩

/-- ST I. 39.5, ad 2 An already subsisting nature. -/
theorem a_numerically_identical_nature_received_by_the_son_fails_the_condition_for_generation_even_by_accident
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (received newlyBegun bornDirect bornIncident : Kind → Prop)
    (same : nature son = nature father)
    (given : received (nature son))
    (prior : ¬ newlyBegun (nature father))
    (directRule : ∀ n, bornDirect n → newlyBegun n)
    (incidentalRule : ∀ n, bornIncident n → newlyBegun n)
    : (¬ bornDirect (nature son) ∧ ¬ bornIncident (nature son)) ∧ ¬ (∀ n, received n → bornIncident n) := by
  have stable : ¬ newlyBegun (nature son) := fun h => prior (same ▸ h)
  have inc : ¬ bornIncident (nature son) := fun h => stable (incidentalRule _ h)
  exact ⟨⟨fun h => stable (directRule _ h),inc⟩,Lombard.received_in_birth_does_not_mean_itself_born _ received bornIncident given inc⟩

/-- ST I. 39.5, ad 3 One reality and two semantic conditions. -/
theorem sameness_of_the_reality_signified_does_not_make_distinct_modes_of_speaking_interchangeable
    (Kind Person : Type)
    (god essence : Kind)
    (signifies : Kind → Person)
    (denotesBearer properSubject : Kind → Prop)
    (same : signifies god = signifies essence)
    (contrast : denotesBearer god ∧ ¬ denotesBearer essence)
    (syntaxRule : ∀ n, properSubject n ↔ denotesBearer n)
    : properSubject god ∧ ¬ properSubject essence ∧ ¬ (∀ n m, signifies n = signifies m → (properSubject n ↔ properSubject m)) := by
  have yes := (syntaxRule god).2 contrast.1
  have no : ¬ properSubject essence := fun h => contrast.2 ((syntaxRule _).1 h)
  exact ⟨yes,no,fun r => no ((r _ _ same).1 yes)⟩

/-- ST I. 39.5, ad 4 Identity is a different ground of predication. -/
theorem identity_predication_and_universal_predication_do_not_have_the_same_rule_of_personal_reference
    (Kind Person : Type)
    (essence universalName : Kind)
    (father individual : Person)
    (predicable stands : Kind → Person → Prop)
    (common : Kind → Prop)
    (identity : predicable essence father ∧ ¬ stands essence father)
    (ordinary : common universalName ∧ predicable universalName individual)
    (universalRule : ∀ n p, common n → predicable n p → stands n p)
    : stands universalName individual ∧ ¬ common essence ∧ ¬ (∀ n p, predicable n p → stands n p) := ⟨universalRule _ _ ordinary.1 ordinary.2,fun h => identity.2 (universalRule _ _ h identity.1),fun r => identity.2 (r _ _ identity.1)⟩

/-- ST I. 39.5, ad 5 Thing generating and thing nongenerating. -/
theorem the_personal_subject_supplied_by_a_substantive_and_the_abstract_subject_can_receive_opposite_truth_values
    (Kind : Type)
    (personalReading essentialReading : Kind)
    (subject : Kind → Kind)
    (generating : Kind → Prop)
    (personal : generating (subject personalReading))
    (absolute : ¬ generating (subject essentialReading))
    : subject personalReading ≠ subject essentialReading ∧ ¬ (∃ x, generating x ∧ ¬ generating x) := ⟨fun e => absolute (e ▸ personal),fun ⟨_,yes,no⟩ => no yes⟩

/-- ST I. 39.5, ad 6 The ruler and the people. -/
theorem a_principle_of_all_the_other_persons_in_a_group_need_not_be_the_principle_of_himself
    (Person : Type)
    (father son spirit : Person)
    (member : Person → Prop)
    (source : Person → Person → Prop)
    (members : ∀ p, member p ↔ p = father ∨ p = son ∨ p = spirit)
    (origins : source father son ∧ source father spirit)
    (noSelf : ¬ source father father)
    : (∀ p, member p → p ≠ father → source father p) ∧ ¬ (∀ p, member p → source father p) := by
  constructor
  · intro p m ne
    rcases (members _).1 m with r | r | r
    · exact (ne r).elim
    · exact r ▸ origins.1
    · exact r ▸ origins.2
  · exact fun r => noSelf (r _ ((members _).2 (Or.inl rfl)))

/-- ST I. 39.5, ad 6 The second reading of principle. -/
theorem communicating_the_deity_in_two_personal_origins_does_not_produce_the_common_nature
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (originates : Person → Person → Prop)
    (produces : Kind → Kind → Prop)
    (birth : originates father son)
    (spiration : originates father spirit)
    (communicates : ∀ p q, originates p q → nature p = nature q)
    (noSelf : ∀ n, ¬ produces n n)
    : (nature father = nature son ∧ nature father = nature spirit) ∧ ¬ produces (nature father) (nature son) ∧ ¬ produces (nature father) (nature spirit) := by
  have s := communicates _ _ birth
  have h := communicates _ _ spiration
  exact ⟨⟨s,h⟩,(one_undivided_essence_and_the_impossibility_of_self_generation_exclude_essential_generation _ _ _ _ nature originates produces birth s noSelf).2,(one_undivided_essence_and_the_impossibility_of_self_generation_exclude_essential_generation _ _ _ _ nature originates produces spiration h noSelf).2⟩

end Aquinas.Prima
