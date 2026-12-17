import Scholasticism.Aquinas.NaturalSonshipAndDegreesOfParticipation

namespace Aquinas.Prima

/-- ST I. 33.4, arg. 1 An identifying negation. -/
theorem a_negation_would_be_excluded_as_a_proper_notion_if_every_identifying_notion_had_to_posit_a_positive_feature
    (Kind : Type)
    (innascibility : Kind)
    (proper positive : Kind → Prop)
    (positiveRule : ∀ x, proper x → positive x)
    (negative : ¬ positive innascibility)
    : ¬ proper innascibility ∧ ¬ (proper innascibility ∧ ¬ positive innascibility) := by
  have h : ¬ proper innascibility := fun x => negative (positiveRule _ x)
  exact ⟨h,fun t => h t.1⟩

/-- ST I. 33.4, arg. 2 Two readings challenged. -/
theorem the_spirits_nonbirth_tests_the_pure_negation_reading_while_a_defect_rule_tests_the_privative_reading
    (Kind : Type)
    (father spirit : Kind)
    (born privative defective : Kind → Prop)
    (spiritCase : ¬ born spirit ∧ spirit ≠ father)
    (candidate : ∀ p, privative p → defective p)
    (perfect : ¬ defective father)
    : ¬ (∀ p, ¬ born p → p = father) ∧ ¬ privative father := ⟨fun r => spiritCase.2 (r _ spiritCase.1),fun h => perfect (candidate _ h)⟩

/-- ST I. 33.4, arg. 3 The proposed substantial opposition. -/
theorem opposite_birth_predicates_would_divide_the_essence_if_their_contrast_were_substantial
    (Person Kind : Type)
    (father son : Person)
    (born : Person → Prop)
    (nature : Person → Kind)
    (unborn : ¬ born father)
    (begotten : born son)
    (deity : nature father = nature son)
    : (¬ born father ∧ born son) ∧ ¬ (∀ p q, ¬ born p → born q → nature p ≠ nature q) := ⟨⟨unborn,begotten⟩,Lombard.opposite_relational_birth_predicates_do_not_force_distinct_substances father son born nature unborn begotten deity⟩

/-- ST I. 33.4, arg. 4 Can the plurality of recipients be mirrored among sources. -/
theorem two_distinct_persons_with_no_personal_source_would_refute_the_exclusivity_of_the_fathers_property
    (Kind : Type)
    (father second : Kind)
    (underived : Kind → Prop)
    (hypothesis : underived father ∧ underived second ∧ second ≠ father)
    : (∃ p q, underived p ∧ underived q ∧ p ≠ q) ∧ ¬ (∀ p, underived p → p = father) := ⟨⟨second,father,hypothesis.2.1,hypothesis.1,hypothesis.2.2⟩,fun r => hypothesis.2.2 (r _ hypothesis.2.1)⟩

/-- ST I. 33.4, arg. 5 Why not also unproceeding. -/
theorem parallel_naming_from_each_proceeding_person_would_add_a_second_negative_name_to_the_father
    (Kind : Type)
    (generation procession : Kind)
    (sourceOf : Kind → Prop)
    (nameFor : Kind → Kind)
    (licensed : Kind → Prop)
    (origins : sourceOf generation ∧ sourceOf procession)
    (different : generation ≠ procession)
    (parallel : ∀ k, sourceOf k → licensed (nameFor k))
    (distinguishes : ∀ k j, nameFor k = nameFor j → k = j)
    : licensed (nameFor generation) ∧ licensed (nameFor procession) ∧ nameFor generation ≠ nameFor procession := ⟨parallel _ origins.1,parallel _ origins.2,fun e => different (distinguishes _ _ e)⟩

/-- ST I. 33.4, s. c. Hilary’s one from one. -/
theorem hilarys_one_from_one_distinguishes_the_unbegotten_source_and_the_begotten_without_a_second_divinity
    (Person Kind : Type)
    (father son : Person)
    (born : Person → Prop)
    (nature : Person → Kind)
    (fromPerson : Person → Person → Prop)
    (origin : fromPerson son father ∧ born son)
    (unborn : ¬ born father)
    (deity : nature father = nature son)
    : (∃ p q, fromPerson p q ∧ p ≠ q ∧ nature p = nature q) ∧ ¬ (∀ p q, fromPerson p q → nature p ≠ nature q) := by
  have d : son ≠ father := fun e => unborn (e ▸ origin.2)
  exact ⟨⟨son,father,origin.1,d,deity.symm⟩,fun r => r _ _ origin.1 deity.symm⟩

/-- ST I. 33.4, co. How each principal subject is known. -/
theorem the_underived_principle_and_the_principle_from_a_principle_share_sourcehood_but_differ_in_origin
    (Kind : Type)
    (father son spirit : Kind)
    (fromAnother : Kind → Kind → Prop)
    (underived : Kind → Prop)
    (origin : fromAnother son father)
    (spiration : fromAnother spirit son)
    (first : ∀ p, ¬ fromAnother father p)
    (account : ∀ p, underived p ↔ ¬ (∃ q, fromAnother p q))
    : (underived father ∧ ¬ underived son) ∧ (∃ p, fromAnother p father) ∧ (∃ p, fromAnother p son) := by
  have h := the_father_as_principle_without_a_principle Kind father son fromAnother underived origin first account
  exact ⟨⟨h.1,fun t => (account _).mp t ⟨father,origin⟩⟩,h.2,⟨spirit,spiration⟩⟩

/-- ST I. 33.4, ad 1 Augustine’s equivalence for the negative expression. -/
theorem the_negation_of_being_a_son_tracks_the_relative_affirmation_rather_than_adding_spiration_or_paternity
    (Kind : Type)
    (born filial unbegotten : Kind → Prop)
    (fromBegetter : Kind → Kind → Prop)
    (filialUse : ∀ p, born p ↔ filial p)
    (relation : ∀ p, born p ↔ (∃ q, fromBegetter p q))
    (negative : ∀ p, unbegotten p ↔ ¬ born p)
    : ∀ p, (unbegotten p ↔ ¬ filial p) ∧ (unbegotten p ↔ ¬ (∃ q, fromBegetter p q)) := Lombard.negating_the_relative_terms_begotten_and_son_preserves_their_equivalence_and_the_reference_to_a_begetter born filial unbegotten fromBegetter filialUse relation negative

/-- ST I. 33.4, ad 2 The received attribution to Jerome. -/
theorem the_spirits_procession_refutes_the_equivalence_of_not_being_born_and_having_no_personal_origin
    (Kind : Type)
    (father son spirit : Kind)
    (born : Kind → Prop)
    (fromPerson : Kind → Kind → Prop)
    (onlySon : ∀ p, born p → p = son)
    (distinct : spirit ≠ son)
    (procession : fromPerson spirit father)
    (first : ∀ p, ¬ fromPerson father p)
    : (∃ p, ¬ born p ∧ (∃ q, fromPerson p q)) ∧ ¬ (∀ p, ¬ born p → ¬ (∃ q, fromPerson p q)) := by
  have h := Lombard.nonbirth_is_weaker_than_absence_of_origin father son spirit born fromPerson onlySon distinct procession first
  obtain ⟨p,n,w⟩ := h.1
  exact ⟨⟨p,n,w⟩,fun t => t _ n w⟩

/-- ST I. 33.4, ad 2 Three senses of privation. -/
theorem absence_of_a_perfection_present_in_the_kind_does_not_imply_a_defect_without_an_individual_aptitude
    (Kind : Type)
    (father son : Kind)
    (born aptForBirth : Kind → Prop)
    (contrast : born son ∧ ¬ born father)
    (modeOfFather : ¬ aptForBirth father)
    : (∃ p, born p) ∧ ¬ (∀ p, ¬ born p → (∃ q, born q) → aptForBirth p) ∧ ¬ (aptForBirth father ∧ ¬ born father) := ⟨⟨son,contrast.1⟩,fun t => modeOfFather (t _ contrast.2 ⟨son,contrast.1⟩),fun t => modeOfFather t.1⟩

/-- ST I. 33.4, ad 2 How the name becomes proper to the Father. -/
theorem two_restrictions_of_the_negative_term_can_each_select_the_father_from_the_three_persons
    (Kind : Type)
    (father son spirit : Kind)
    (person born source fromAnother : Kind → Prop)
    (three : ∀ p, person p → p = father ∨ p = son ∨ p = spirit)
    (f : person father ∧ ¬ born father ∧ source father ∧ ¬ fromAnother father)
    (s : born son ∧ fromAnother son)
    (h : ¬ source spirit ∧ fromAnother spirit)
    : ∀ p, person p → ((¬ born p ∧ source p) ↔ p = father) ∧ (¬ fromAnother p ↔ p = father) := by
  intro p member
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro test; rcases three p member with e|rfl|rfl
    · exact e
    · exact (test.1 s.1).elim
    · exact (h.1 test.2).elim
  · rintro rfl; exact ⟨f.2.1,f.2.2.1⟩
  · intro test; rcases three p member with e|rfl|rfl
    · exact e
    · exact (test s.2).elim
    · exact (test h.2).elim
  · rintro rfl; exact f.2.2.2

/-- ST I. 33.4, ad 2 The division in the parallel witness. -/
theorem the_anonymous_creedal_division_places_the_spirit_among_the_neither_born_nor_made_while_retaining_procession
    (Kind : Type)
    (father spirit : Kind)
    (born made underived : Kind → Prop)
    (proceeds : Kind → Kind → Prop)
    (origin : proceeds spirit father)
    (first : ∀ x, underived x → (∀ y, ¬ proceeds x y))
    (spiritCase : ¬ born spirit ∧ ¬ made spirit)
    (fatherCase : underived father ∧ ¬ born father ∧ ¬ made father)
    : (¬ born father ∧ ¬ made father ∧ ¬ born spirit ∧ ¬ made spirit) ∧ ¬ (∀ p, underived p ∨ born p ∨ made p) := by
  have n : ¬ underived spirit := fun h => first _ h _ origin
  have t := Lombard.the_narrow_underived_reading_would_leave_the_spirit_out_of_jeromes_division spirit underived born made n spiritCase.1 spiritCase.2
  exact ⟨⟨fatherCase.2.1,fatherCase.2.2,spiritCase⟩,t⟩

/-- ST I. 33.4, ad 3 The two senses in John of Damascus. -/
theorem uncreatedness_can_be_common_while_the_negative_of_generation_distinguishes_the_persons
    (Person Kind : Type)
    (father son : Person)
    (created born : Person → Prop)
    (nature : Person → Kind)
    (uncreated : ¬ created father ∧ ¬ created son)
    (birth : ¬ born father ∧ born son)
    (shared : nature father = nature son)
    : (¬ created father ∧ ¬ created son ∧ father ≠ son) ∧ ¬ (∀ p q, ¬ born p → born q → nature p ≠ nature q) := by
  have r := Lombard.opposite_relational_birth_predicates_do_not_force_distinct_substances father son born nature birth.1 birth.2 shared
  exact ⟨⟨uncreated.1,uncreated.2,fun e => birth.1 (e ▸ birth.2)⟩,r⟩

/-- ST I. 33.4, ad 4 Why two such first sources would require a difference of nature. -/
theorem two_underived_persons_of_one_nature_cannot_be_distinguished_by_opposition_of_origin
    (Person Kind : Type)
    (a b : Person)
    (nature : Person → Kind)
    (origin : Person → Person → Prop)
    (first : ∀ p, ¬ origin a p)
    (second : ∀ p, ¬ origin b p)
    (grounds : ∀ p q, p ≠ q → nature p = nature q → origin p q ∨ origin q p)
    : (a ≠ b → nature a ≠ nature b) ∧ (nature a = nature b → a = b) := by
  have no (d : a ≠ b) (e : nature a = nature b) : False := (grounds _ _ d e).elim (first b) (second a)
  refine ⟨no,?_⟩
  intro e; classical
  by_cases d : a = b
  · exact d
  · exact (no d e).elim

/-- ST I. 33.4, ad 5 Why generation supplies the negative name. -/
theorem the_generator_cannot_be_the_terminal_subject_of_the_loves_procession_in_the_established_order
    (Kind : Type)
    (father son : Kind)
    (generates loveFrom : Kind → Kind → Prop)
    (paternity : generates father son)
    (spiritRole : ∀ x y, loveFrom x y → (∀ p, ¬ generates x p))
    : ¬ (∃ p, loveFrom father p) ∧ ¬ (∀ x y, generates x y → (∃ p, loveFrom x p)) := by
  have h : ¬ ∃ p, loveFrom father p := by
    rintro ⟨p,proceeds⟩
    exact spiritRole _ _ proceeds _ paternity
  exact ⟨h,fun r => h (r _ _ paternity)⟩

end Aquinas.Prima
