import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.TheIndividualHumanityOfTheWord

/-- III.2.2 arg. 1, co. and ad 1. The two descriptions refer to the same reality in God. Substitution is valid within either relation. To move from inhering in the subsisting Word to inclusion in the divine specific account would require substituting one relation for another. -/
theorem one_referent_can_bear_humanity_without_humanity_entering_its_divine_definition {Nature Reality : Type}
    (word essence : Reality)
    (humanity : Nature)
    (assumed borne intrinsic : Nature → Reality → Prop)
    (oneReality : word = essence)
    (incarnation : assumed humanity word)
    (personal : ∀ n p, assumed n p → borne n p)
    (divineAccount : ¬ intrinsic humanity essence) :
    (borne humanity essence ∧ ¬ intrinsic humanity word) ∧ ¬ (∀ n r, borne n r → intrinsic n r) := by
  have excluded : ¬ intrinsic humanity word := oneReality.symm ▸ divineAccount
  have h := Aquinas.PersonalUnion.humanity_belongs_to_the_person humanity word assumed borne intrinsic incarnation personal excluded
  exact ⟨⟨oneReality ▸ h.1,h.2⟩,fun exchange => h.2 (exchange _ _ h.1)⟩

/-- III.2.2 s.c. The council confesses one and the same Son. If the proposed separate person were also an ultimate subject in Christ, the uniqueness clause would identify it with the eternal Son. Counting natures does not appear as a premise. -/
theorem chalcedons_one_son_rules_out_a_second_bearer_of_the_assumed_humanity {Person : Type}
    (word humanBearer : Person)
    (subject : Person → Prop)
    (son : subject word)
    (single : ∀ p q, subject p → subject q → p = q) :
    (subject humanBearer → humanBearer = word) ∧ (humanBearer ≠ word → ¬ subject humanBearer) := by
  exact ⟨fun h => single _ _ h son,fun different h => different (single _ _ h son)⟩

/-- III.2.2 arg. 2 and ad 2. The objector argues from the dignity of personal subsistence among us to a separate person in Christ. Aquinas ranks the mode of subsisting in the higher Word above independent created subsistence. A strictly higher-ranked instance lacking independent subsistence refutes the required monotonicity. -/
theorem a_greater_dignity_does_not_transfer_independent_personal_subsistence {Mode : Type}
    (ordinary assumed : Mode)
    (dignity : Mode → Nat)
    (independent : Mode → Prop)
    (higher : dignity ordinary < dignity assumed)
    (usual : independent ordinary)
    (inWord : ¬ independent assumed) :
    dignity ordinary ≤ dignity assumed ∧ ¬ (∀ a b, dignity a ≤ dignity b → independent a → independent b) := by
  exact ⟨Nat.le_of_lt higher,fun transfer => inWord (transfer _ _ (Nat.le_of_lt higher) usual)⟩

/-- III.2.2 ad 2. The sensitive principle completes the species in the brute. It occurs with a more excellent specific principle in a human being. The same relation between relative dignity and completing a species cannot hold in both examples. -/
theorem the_sensitive_power_can_rank_higher_where_it_does_not_complete_the_species {LivingKind : Type}
    (brute human : LivingKind)
    (sensitiveCompletes rationalCompletes : LivingKind → Prop)
    (rank : LivingKind → Nat)
    (animal : sensitiveCompletes brute)
    (reason : rationalCompletes human)
    (specific : ∀ k, rationalCompletes k → ¬ sensitiveCompletes k)
    (perfection : rank brute < rank human) :
    ¬ sensitiveCompletes human ∧ ¬ (∀ a b, rank a < rank b → sensitiveCompletes a → sensitiveCompletes b) := by
  have no := specific _ reason
  exact ⟨no,fun stronger => no (stronger _ _ perfection animal)⟩

/-- III.2.2 arg. 3 and ad 3. Apply the same universal account to Christ and another human being. If predication as Word followed from that account alone, it would extend to both. This is Damascene’s reason for specifying a concrete assumption in an individual. -/
theorem if_universal_humanity_as_such_were_the_word_every_human_would_be_the_word {Subject : Type}
    (christ another : Subject)
    (human isWord : Subject → Prop)
    (assumed : human christ ∧ isWord christ)
    (neighbor : human another)
    (other : ¬ isWord another) :
    (isWord christ ∧ christ ≠ another) ∧ ¬ (∀ x, human x → isWord x) := by
  exact ⟨⟨assumed.2,fun eq => other (eq ▸ assumed.2)⟩,fun all => other (all _ neighbor)⟩

/-- III.2.2 arg. 3 and ad 3. Socrates’ hand is particular and belongs to a whole. What is a person must subsist completely in its own right. Aquinas applies the latter condition also to the particular humanity, whose subsistence is in the Word. The example does not make the humanity a bodily part of divinity. -/
theorem the_hand_and_the_assumed_nature_require_the_missing_condition_in_the_personal_definition {Particular : Type}
    (hand humanity : Particular)
    (individual dependent independent rationalNature ownPerson : Particular → Prop)
    (handOfSocrates : individual hand ∧ dependent hand)
    (inWord : individual humanity ∧ rationalNature humanity ∧ dependent humanity)
    (inAnother : ∀ x, dependent x → ¬ independent x)
    (personRule : ∀ x, ownPerson x → independent x) :
    (¬ ownPerson hand ∧ ¬ ownPerson humanity) ∧ ¬ (∀ x, individual x → rationalNature x → ownPerson x) := by
  have exclude : ∀ x, dependent x → ¬ ownPerson x := fun x d p => inAnother x d (personRule x p)
  have no := exclude _ inWord.2.2
  exact ⟨⟨exclude _ handOfSocrates.2,no⟩,fun all => no (all _ inWord.1 inWord.2.1)⟩

/-- III.2.2 arg. 1–3. The first objection excludes personal union by putting it under the same formal account as natural union. The other two ascribe a personal subsistence of its own to the assumed humanity. They invoke dignity and rational individuality respectively. -/
theorem the_objections_from_identity_dignity_and_individuation_require_three_distinct_bridges
    (naturalUnion personalUnion personalHere ordinaryPersonal dignity rationalIndividual : Prop)
    (excluded : ¬ naturalUnion)
    (ordinary : ordinaryPersonal)
    (comparison : dignity)
    (particular : rationalIndividual) :
    ((personalUnion → naturalUnion) → ¬ personalUnion) ∧ ((ordinaryPersonal → dignity → personalHere) → personalHere) ∧ ((rationalIndividual → personalHere) → personalHere) := by
  exact ⟨fun same h => excluded (same h),fun ranks => ranks ordinary comparison,fun boethian => boethian particular⟩

end Aquinas.TheIndividualHumanityOfTheWord
