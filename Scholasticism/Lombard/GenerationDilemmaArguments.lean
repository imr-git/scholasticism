import Scholasticism.Lombard.CreatedVestigeArguments
namespace Lombard

/-- I.4.1 §1 and Solutio. The witnesses to Deus Deum genuit neither coincide personally nor differ in nature. -/
theorem god_begetting_god_supplies_no_second_divine_nature {Person Nature : Type}
    (father son : Person)
    (divine : Person → Prop)
    (begets : Person → Person → Prop)
    (nature : Person → Nature)
    (fatherGod : divine father)
    (sonGod : divine son)
    (generation : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (consubstantial : ∀ a b, begets a b → nature a = nature b) :
    ∃ a b, divine a ∧ divine b ∧ begets a b ∧ ¬ (a = b ∨ nature a ≠ nature b) := by
  refine ⟨father, son, fatherGod, sonGod, generation, ?_⟩
  intro dilemma
  rcases dilemma with same | alien
  · exact noSelf son (same ▸ generation)
  · exact alien (consubstantial father son generation)

/-- I.4.2 §§1–4. Distinct persons with a shared divine nature refute injectivity of the assignment of nature. -/
theorem assigning_the_shared_nature_cannot_distinguish_the_persons {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (personallyOther : father ≠ son)
    (oneGod : nature father = nature son) :
    ¬ (∀ a b, nature a = nature b → a = b) := by
  intro distinguishes
  exact personallyOther (distinguishes father son oneGod)

/-- I.4. God who is not the Father can deny personal identity or deny the Godhead that belongs to the Father. The first denial holds of the Son, the second fails. SCTA pll1d4c1-d1e3514. -/
theorem the_personal_and_natural_denials_in_the_second_generation_dilemma_have_opposed_truth_values {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (begets : Person → Person → Prop)
    (generation : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (same : nature father = nature son) :
    (son ≠ father ∧ ¬ (nature son ≠ nature father)) ∧ ¬ (∀ a b, nature a = nature b → a = b) := by
  have other : father ≠ son := fun eq => noSelf son (eq ▸ generation)
  have collapse := assigning_the_shared_nature_cannot_distinguish_the_persons father son nature other same
  exact ⟨⟨Ne.symm other,fun different => different same.symm⟩,collapse⟩

/-- I.4. The objectors assert only the forward inclusion. An extra subject sharing a predicate would defeat its unrestricted converse, but the doctrinal identification of the Trinity as exhausting the divine persons excludes such a subject. SCTA pll1d4c2-d1e3476. -/
theorem predicating_one_nature_of_three_named_persons_requires_an_exhaustion_premise_to_convert_the_predication {Subject : Type}
    (father son spirit outsider : Subject)
    (underName : Subject → Prop)
    (three : underName father ∧ underName son ∧ underName spirit)
    (possible : underName outsider → outsider ≠ father ∧ outsider ≠ son ∧ outsider ≠ spirit) :
    (∀ p, (p = father ∨ p = son ∨ p = spirit) → underName p) ∧ ((underName outsider → ¬ (∀ p, underName p → p = father ∨ p = son ∨ p = spirit)) ∧ ((∀ p, underName p → p = father ∨ p = son ∨ p = spirit) → ¬ underName outsider)) := by
  have excludes : underName outsider → ¬ (∀ p, underName p → p = father ∨ p = son ∨ p = spirit) := by
    intro outside converse
    obtain ⟨nf,ns,nh⟩ := possible outside
    rcases converse outsider outside with hf | hs | hh
    · exact nf hf
    · exact ns hs
    · exact nh hh
  refine ⟨?_,excludes,fun converse outside => excludes outside converse⟩
  intro p listed
  rcases listed with rfl | rfl | rfl
  · exact three.1
  · exact three.2.1
  · exact three.2.2

/-- I.4. In 1 Timothy the coming is Christ’s, while the language for the one who shows it names no person properly. On the Augustinian identification of its subject as the Trinity the three share the title. SCTA pll1d4c2-d1e3506. -/
theorem the_two_paulinian_descriptions_distinguish_the_coming_of_christ_from_the_common_divine_title {Person Expression : Type}
    (father son spirit : Person)
    (coming ruler : Expression)
    (properName applies : Expression → Person → Prop)
    (christ : properName coming son)
    (unnamed : ∀ p, ¬ properName ruler p)
    (common : ∀ p, applies ruler p ↔ p = father ∨ p = son ∨ p = spirit) :
    (properName coming son ∧ ¬ properName ruler son) ∧ (applies ruler father ∧ applies ruler son ∧ applies ruler spirit) ∧ coming ≠ ruler := by
  exact ⟨⟨christ,unnamed son⟩,⟨(common father).2 (Or.inl rfl),(common son).2 (Or.inr (Or.inl rfl)),(common spirit).2 (Or.inr (Or.inr rfl))⟩,fun eq => unnamed son (eq ▸ christ)⟩

/-- I.4. Augustine’s context interprets the solitary ruler by analogy with the one who alone performs wonders. John’s claim that the Son raises the dead as the Father does excludes confining the wonder to the Father. SCTA pll1d4c2-d1e3487. -/
theorem augustines_example_of_raising_the_dead_rules_out_restricting_the_sole_workers_wonders_to_the_father {Person Work : Type}
    (father son : Person)
    (resurrection : Work)
    (does : Person → Work → Prop)
    (wonder : Work → Prop)
    (works : does father resurrection ∧ wonder resurrection)
    (shared : ∀ w, does father w → does son w)
    (persons : son ≠ father) :
    does son resurrection ∧ ¬ (∀ p w, wonder w → does p w → p = father) := by
  have act := shared resurrection works.1
  exact ⟨act,fun onlyFather => persons (onlyFather son resurrection works.2 act)⟩

/-- I.4. The passage transmitted as On Faith to Peter is Augustine’s Enchiridion 9. The division between God and natures from God restricts any rival principle, while by itself it does not introduce the personal names. SCTA pl-l1d4c2-d1e171. -/
theorem no_created_nature_outside_its_maker_supplies_an_independent_first_cause_in_augustines_creedal_summary {Nature : Type}
    (divine creature :  Nature)
    (fromGod independent visible :  Nature → Prop)
    (division : ∀ n, n = divine ∨ fromGod n)
    (dependency : ∀ n, fromGod n → ¬ independent n)
    (witness : creature ≠ divine ∧ visible creature) :
    (fromGod creature ∧ visible creature ∧ ¬ independent creature) ∧ (∀ n, independent n → n = divine) := by
  have casesOf := division creature
  have made := casesOf.resolve_left witness.1
  refine ⟨⟨made,witness.2,dependency creature made⟩,?_⟩
  intro n first
  rcases division n with same | produced
  · exact same
  · exact False.elim (dependency n produced first)

/-- I.4. Augustine predicates God alone of the Trinity while affirming divine presence with spirits and holy souls. Togetherness in that sense does not make the companion another instance of divinity. SCTA pl-l1d4c2-d1e199. -/
theorem gods_presence_with_created_spirits_is_compatible_with_the_trinity_alone_being_god {Being : Type}
    (god spirit : Being)
    (withGod divine : Being → Prop)
    (presence : withGod spirit)
    (created : spirit ≠ god)
    (exclusive : ∀ x, divine x ↔ x = god) :
    divine god ∧ (∃ x, withGod x ∧ ¬ divine x) ∧ ¬ (∀ x, withGod x → divine x) := by
  have creature : ¬ divine spirit := fun d => created ((exclusive spirit).1 d)
  exact ⟨(exclusive god).2 rfl,⟨spirit,presence,creature⟩,fun universal => creature (universal spirit presence)⟩

/-- I.4. Augustine’s statement that the Father remains whole while the Son is begotten rules out a divided portion, over and above Lombard’s two semantic readings of another self. SCTA pll1d4c2-d1e3538. -/
theorem the_fathers_remaining_whole_in_begetting_rules_out_division_without_identifying_him_with_the_begotten {Person Nature Measure : Type}
    (father son : Person)
    (nature : Person → Nature)
    (begets : Person → Person → Prop)
    (before after inSon : Measure)
    (less : Measure → Measure → Prop)
    (generation : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (one : nature father = nature son)
    (whole : after = before ∧ inSon = before)
    (strict : ∀ z, ¬ less z z) :
    (father ≠ son ∧ nature father = nature son) ∧ (after = inSon ∧ ¬ less after before ∧ ¬ less inSon before) := by
  have personal : father ≠ son := fun eq => noSelf son (eq ▸ generation)
  obtain ⟨remain,received⟩ := whole
  exact ⟨⟨personal,one⟩,remain.trans received.symm,remain.symm ▸ strict before,received.symm ▸ strict before⟩

/-- I.4. The transmitted sermon affirms a single divine name. Its fuller confession distinguishes the Father having the Son, excludes the Father being the Son and the Spirit being either, and thus excludes three names for a single person. SCTA pl-l1d4c2-d1e184. -/
theorem the_confession_of_one_divine_name_with_three_exclusive_descriptions_does_not_make_any_one_person_the_whole_list {Person Name : Type}
    (father son spirit : Person)
    (name : Person → Name)
    (common : name father = name son ∧ name son = name spirit)
    (origin : father ≠ son)
    (spiritProper : spirit ≠ father ∧ spirit ≠ son) :
    (name father = name spirit ∧ father ≠ son ∧ spirit ≠ father ∧ spirit ≠ son) ∧ ¬ (∃ p, p = father ∧ p = son ∧ p = spirit) := by
  refine ⟨⟨common.1.trans common.2,origin,spiritProper⟩,?_⟩
  rintro ⟨p,pf,ps,_⟩
  exact origin (pf.symm.trans ps)

/-- I.4. Augustine explains the singularity of the divine names by their substantial signification. In the fuller paragraph great and good follow the same rule as God, while relatives designate the persons in different respects. SCTA pl-l1d4c2-d1e158. -/
theorem the_same_essential_predicate_of_each_person_and_of_all_together_does_not_multiply_the_named_divine_reality {Person Nature : Type}
    (father son spirit : Person)
    (divinity : Nature)
    (nature : Person → Nature)
    (good : Nature → Prop)
    (names : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (unity : nature father = divinity ∧ nature son = divinity ∧ nature spirit = divinity)
    (goodness : good divinity) :
    (∀ p, good (nature p)) ∧ (∀ p q, nature p = nature q) := by
  have collective := one_god_collectively_names_the_three father son spirit nature divinity names unity.1 unity.2.1 unity.2.2
  have share : ∀ p, nature p = divinity := fun p => (collective p).2 (names p)
  exact ⟨fun p => (share p).symm ▸ goodness,fun p q => (share p).trans (share q).symm⟩

end Lombard
