import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.NumberAndPartsInTheIncarnateWord

/-- III.2.4 arg. 1, s.c., co. and ad 1. Extend the earlier model of the
    two natures of a single bearer with the empty relation of intrinsic
    parthood. In that same model the Word is without constituent parts
    and subsists both divinely and humanly. -/
theorem the_two_respects_of_subsistence_are_consistent_with_intrinsic_simplicity :
    ∃ (subsists : Unit → Bool → Prop) (intrinsicPart : Bool → Unit → Prop),
      (∀ p n, ¬ intrinsicPart n p) ∧
      (∃ p, subsists p true ∧ subsists p false) ∧
      (∀ p q, subsists p true → subsists q false → p = q) ∧
      ¬ ∃ n, ∀ m, subsists () m → m = n := by
  obtain ⟨subsists, both, one, two⟩ := Aquinas.PersonalUnion.one_subject_subsists_in_two_natures
  exact ⟨subsists,fun _ _ => False,fun _ _ h => h,both,one,two⟩

/-- III.2.4 arg. 1. If compositeness meant intrinsic complexity, the identity of Christ’s person with the Word and the Word’s simplicity would indeed exclude it. The objection needs a further passage from subsisting in several natures to intrinsic complexity. Damascene’s numerical use supplies a counterinstance. -/
theorem the_objection_from_divine_identity_requires_intrinsic_composition {Subject : Type}
    (christ word : Subject)
    (intrinsicComplex subsistsInSeveral : Subject → Prop)
    (identity : christ = word)
    (simple : ¬ intrinsicComplex word)
    (natures : subsistsInSeveral christ) :
    (¬ intrinsicComplex christ ∧ subsistsInSeveral christ) ∧ ¬ (∀ x, subsistsInSeveral x → intrinsicComplex x) := by
  have no : ¬ intrinsicComplex christ := identity.symm ▸ simple
  exact ⟨⟨no,natures⟩,fun transfer => no (transfer _ natures)⟩

/-- III.2.4 arg. 2 and ad 2. The objection reasons that every part is imperfect. The perfection of divinity then excludes its being a part. The reply distinguishes the number of natures in which the bearer subsists from a sum of imperfect constituents. -/
theorem the_imperfection_of_a_part_excludes_divinity_as_a_constituent_but_not_as_a_nature_borne {Nature Subject : Type}
    (word : Subject)
    (divine human : Nature)
    (constituent borne : Nature → Subject → Prop)
    (incomplete : Nature → Prop)
    (parts : ∀ n p, constituent n p → incomplete n)
    (perfect : ¬ incomplete divine)
    (two : borne divine word ∧ borne human word)
    (distinct : divine ≠ human) :
    (¬ constituent divine word ∧ (∃ n m, borne n word ∧ borne m word ∧ n ≠ m)) ∧ ¬ (∀ n p, borne n p → constituent n p) := by
  have no : ¬ constituent divine word := fun h => perfect (parts _ _ h)
  exact ⟨⟨no,⟨divine,human,two.1,two.2,distinct⟩⟩,fun rule => no (rule _ _ two.1)⟩

/-- III.2.4 arg. 3 and ad 3. A continuum has continuous parts. The objector extends the rule to any composition whatever. Soul and body compose an animal, although neither is an animal. This supplies a counterexample without making the divine and human natures incomplete principles. -/
theorem the_animal_refutes_a_rule_generalizing_homogeneity_from_parts_of_a_continuum {Thing : Type}
    (soul body living : Thing)
    (part : Thing → Thing → Prop)
    (animal continuous : Thing → Prop)
    (constituents : part soul living ∧ part body living)
    (whole : animal living)
    (principles : ¬ animal soul ∧ ¬ animal body)
    (continuumRule : ∀ x w, part x w → continuous w → continuous x) :
    (∀ x w, part x w → continuous w → continuous x) ∧ ¬ (∀ x w, part x w → animal w → animal x) := by
  exact ⟨continuumRule,fun homogeneous => principles.1 (homogeneous _ _ constituents.1 whole)⟩

end Aquinas.NumberAndPartsInTheIncarnateWord
