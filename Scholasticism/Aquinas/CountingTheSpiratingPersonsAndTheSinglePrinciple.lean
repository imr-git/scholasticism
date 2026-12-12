import Scholasticism.Aquinas.ThroughTheSonAndTheOrderOfAction

namespace Aquinas.Prima

/-- ST I. 36.4, arg. 1 The danger of using only nature. -/
theorem identifying_spiration_with_having_the_common_nature_would_make_the_spirit_spirate_himself
    (Person Kind : Type)
    (father spirit : Person)
    (nature : Person → Kind)
    (spirates : Person → Person → Prop)
    (source : spirates father spirit)
    (common : nature father = nature spirit)
    (noSelf : ¬ spirates spirit spirit)
    : ¬ (∀ p q, nature p = nature q → spirates p spirit → spirates q spirit) := fun all => noSelf (all _ _ common source)

/-- ST I. 36.4, arg. 2 A proposed rule tested on the Father. -/
theorem counting_principles_only_by_the_number_of_properties_would_count_the_father_twice
    (Person Kind : Type)
    (father : Person)
    (generation spiration : Kind)
    (bearer : Kind → Person)
    (oneSubject : bearer generation = father ∧ bearer spiration = father)
    (twoGrounds : generation ≠ spiration)
    : bearer generation = bearer spiration ∧ ¬ (∀ a c, bearer a = bearer c → a = c) := by
  have h := oneSubject.1.trans oneSubject.2.symm
  exact ⟨h,fun rule => twoGrounds (rule _ _ h)⟩

/-- ST I. 36.4, arg. 3 Equal likeness to the Father. -/
theorem a_rule_transferring_notional_sourcehood_across_every_equal_likeness_would_transfer_it_to_the_spirit
    (Person Kind : Type)
    (son spirit : Person)
    (likeness : Person → Kind)
    (joint : Person → Prop)
    (equal : likeness son = likeness spirit)
    (transfer : ∀ p q, likeness p = likeness q → joint p → joint q)
    (noJoint : ¬ joint spirit)
    : ¬ joint son := fun h => noJoint (transfer _ _ equal h)

/-- ST I. 36.4, arg. 4 The objector’s dilemma of identity. -/
theorem a_determinate_single_bearer_cannot_itself_be_both_the_father_and_the_distinct_son
    (Person : Type)
    (father son : Person)
    (persons : father ≠ son)
    : ¬ (∃ p, p = father ∧ p = son) := fun ⟨_,f,s⟩ => persons (f.symm.trans s)

/-- ST I. 36.4, arg. 5 The supposed converse. -/
theorem conversion_to_a_single_person_would_make_the_reverse_predication_impossible
    (Person : Type)
    (father son : Person)
    (different : father ≠ son)
    : ¬ (∀ p, (p = father ∨ p = son) ↔ p = father) ∧ ¬ (∀ p, (p = father ∨ p = son) ↔ p = son) := ⟨fun all => different.symm ((all son).mp (Or.inr rfl)),fun all => different ((all father).mp (Or.inl rfl))⟩

/-- ST I. 36.4, arg. 6 The disputed phrase same principle. -/
theorem the_objection_from_same_principle_needs_a_single_sense_for_the_assertion_and_the_denial
    (Kind : Type)
    (spiration : Kind)
    (one same : Kind → Prop)
    (inference : ∀ x, one x → same x)
    (reported : ¬ same spiration)
    : ¬ one spiration := fun h => reported (inference _ h)

/-- ST I. 36.4, arg. 7 The comparison with one Creator. -/
theorem the_plural_agents_of_spiration_would_multiply_principles_if_every_agent_had_its_own_spirative_power
    (Person Kind : Type)
    (father son : Person)
    (acts : Person → Prop)
    (power : Person → Kind)
    (both : acts father ∧ acts son)
    (distinct : father ≠ son)
    (inject : ∀ x y, acts x → acts y → power x = power y → x = y)
    : power father ≠ power son := fun eq => distinct (inject _ _ both.1 both.2 eq)

/-- ST I. 36.4, s. c. Augustine’s comparison of two origins. -/
theorem augustines_one_principle_for_the_spirit_allows_one_principle_with_two_personal_bearers
    (Person Kind : Type)
    (father son spirit : Person)
    (ground : Person → Person → Kind)
    (unity : ground father spirit = ground son spirit)
    (subjects : father ≠ son)
    : (∃ p q, p ≠ q ∧ ground p spirit = ground q spirit) ∧ ¬ (∀ p q, ground p spirit = ground q spirit → p = q) := ⟨⟨father,son,subjects,unity⟩,fun all => subjects (all _ _ unity)⟩

/-- ST I. 36.4, co. What counts as one principle. -/
theorem the_absence_of_opposition_as_principle_leaves_one_spirative_ground_while_paternity_remains_distinct
    (Person Kind : Type)
    (father son : Person)
    (principle : Person → Kind)
    (opposed : Person → Person → Prop)
    (paternal : Person → Prop)
    (difference : ∀ p q, principle p ≠ principle q → opposed p q)
    (unity : ¬ opposed father son)
    (persons : paternal father ∧ ¬ paternal son)
    : principle father = principle son ∧ father ≠ son := ⟨one_spirative_power_of_father_and_son Person Kind father son principle opposed difference unity,fun e => persons.2 (e ▸ persons.1)⟩

/-- ST I. 36.4, co. Why one cannot simply mean in one way. -/
theorem counting_the_modes_in_which_the_father_is_principle_would_count_generation_and_spiration_twice_without_a_second_father
    (Person Kind : Type)
    (father son spirit : Person)
    (paternity filiation spiration : Kind)
    (bears : Person → Kind → Prop)
    (ground : Person → Person → Kind)
    (personal : ¬ bears son paternity ∧ ¬ bears father filiation)
    (shared : bears father spiration ∧ bears son spiration)
    (generation : ground father son = paternity)
    (procession : ground father spirit = spiration ∧ ground son spirit = spiration)
    : (ground father son ≠ ground father spirit ∧ ground father spirit = ground son spirit) ∧ ¬ (∀ a c, ground father a = ground father c) := by
  have h := Lombard.generation_and_common_spiration_distinguish_two_relative_grounds_of_being_a_principle father son spirit paternity filiation spiration bears ground personal shared generation procession
  exact ⟨⟨h.1,h.2.1⟩,fun all => h.1 (all son spirit)⟩

/-- ST I. 36.4, co. The number of the substantive. -/
theorem a_substantive_counting_its_signified_form_can_be_singular_for_two_personally_distinct_subjects
    (Person Kind : Type)
    (father son : Person)
    (deity spiration : Kind)
    (nature property : Person → Kind)
    (common : nature father = deity ∧ nature son = deity)
    (act : property father = spiration ∧ property son = spiration)
    (distinct : father ≠ son)
    : (nature father = nature son ∧ property father = property son) ∧ ¬ (∀ p q, property p = property q → p = q) := by
  have s := act.1.trans act.2.symm
  exact ⟨⟨common.1.trans common.2.symm,s⟩,fun all => distinct (all _ _ s)⟩

/-- ST I. 36.4, ad 1 One power in two subjects. -/
theorem the_unitive_love_of_two_acting_subjects_can_proceed_through_one_spirative_property
    (Person Kind : Type)
    (father son : Person)
    (property : Person → Kind)
    (active unites : Person → Prop)
    (acts : active father ∧ active son)
    (union : unites father ∧ unites son)
    (shared : property father = property son)
    (different : father ≠ son)
    : (∃ a c, a ≠ c ∧ active a ∧ active c ∧ property a = property c) ∧ (unites father ∧ unites son) := ⟨⟨father,son,different,acts.1,acts.2,shared⟩,union⟩

/-- ST I. 36.4, ad 2 What plural principles would add. -/
theorem two_properties_in_the_father_do_not_by_themselves_supply_two_personal_subjects
    (Kind Person : Type)
    (generation spiration : Kind)
    (father : Person)
    (bearer : Kind → Person)
    (grounds : generation ≠ spiration)
    (single : bearer generation = father ∧ bearer spiration = father)
    : (generation ≠ spiration ∧ bearer generation = bearer spiration) ∧ ¬ (bearer generation ≠ father ∨ bearer spiration ≠ father) := ⟨⟨grounds,single.1.trans single.2.symm⟩,fun h => h.elim (fun x => x single.1) (fun x => x single.2)⟩

/-- ST I. 36.4, ad 3 The respect in which all three are alike. -/
theorem equal_likeness_in_nature_does_not_transfer_the_personal_relation_of_spiration
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (principle : Person → Prop)
    (common : nature father = nature son ∧ nature father = nature spirit)
    (distinction : principle son ∧ ¬ principle spirit)
    : nature son = nature spirit ∧ ¬ (∀ p q, nature p = nature q → principle p → principle q) := by
  have eq := common.1.symm.trans common.2
  exact ⟨eq,fun all => distinction.2 (all _ _ eq distinction.1)⟩

/-- ST I. 36.4, ad 4 Collective and determinate reference. -/
theorem all_the_joint_bearers_are_the_father_and_none_of_them_is_the_father_are_both_false
    (Person : Type)
    (father son : Person)
    (bears : Person → Prop)
    (two : bears father ∧ bears son)
    (distinct : son ≠ father)
    : ¬ (∀ p, bears p → p = father) ∧ ¬ (∀ p, bears p → p ≠ father) := ⟨fun all => distinct (all _ two.2),fun all => all father two.1 rfl⟩

/-- ST I. 36.4, ad 5 The converse with its subject correctly understood. -/
theorem the_reverse_predication_can_refer_to_exactly_the_father_and_son_jointly
    (Person : Type)
    (father son : Person)
    (bears : Person → Prop)
    (subjects : ∀ p, bears p ↔ p = father ∨ p = son)
    (distinct : father ≠ son)
    : ((∀ p, bears p → p = father ∨ p = son) ∧ bears father ∧ bears son) ∧ ¬ (∀ p, bears p → p = father) := by
  have s := (subjects son).mpr (Or.inr rfl)
  exact ⟨⟨fun p => (subjects p).mp,(subjects _).mpr (Or.inl rfl),s⟩,fun all => distinct.symm (all _ s)⟩

/-- ST I. 36.4, ad 6 Same in the signified respect. -/
theorem the_same_principle_can_be_predicated_when_identity_is_taken_of_the_shared_ground
    (Person Kind : Type)
    (father son : Person)
    (ground : Person → Kind)
    (same : ground father = ground son)
    (distinct : father ≠ son)
    : (∀ p : Kind → Prop, p (ground father) ↔ p (ground son)) ∧ father ≠ son := by
  rw [same]
  exact ⟨fun _ => Iff.rfl,distinct⟩

/-- ST I. 36.4, ad 7 The noun spirator and the participle spirating. -/
theorem two_spirating_subjects_can_realize_one_spiration_while_an_adjective_counts_its_bearers
    (Person Kind : Type)
    (father son : Person)
    (acts : Person → Prop)
    (actOf : Person → Kind)
    (joint : acts father ∧ acts son)
    (same : actOf father = actOf son)
    (different : father ≠ son)
    : (∃ p q, acts p ∧ acts q ∧ p ≠ q) ∧ ¬ (∀ p q, acts p → acts q → p ≠ q → actOf p ≠ actOf q) := ⟨⟨father,son,joint.1,joint.2,different⟩,fun all => all _ _ joint.1 joint.2 different same⟩

end Aquinas.Prima
