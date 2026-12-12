import Scholasticism.Aquinas.BeingAndWill

namespace Aquinas.TheDifferentCountsOfNaturesAndSubsistingSubjects

/-- III.17.1, arg. 1. Augustine calls both God and both man. The first objection requires the duality of the names over which both ranges to entail duality of their referents. -/
theorem the_word_both_in_augustine_entails_two_subjects_only_if_its_two_names_designate_distinct_bearers
    {N P : Type}
    (god man : N)
    (bearer : N → P)
    (names : god ≠ man)
    (distinctReference : ∀ n k, n ≠ k → bearer n ≠ bearer k) :
    ∃ p q, p = bearer god ∧ q = bearer man ∧ p ≠ q := ⟨bearer god,bearer man,rfl,rfl,distinctReference god man names⟩

/-- III.17.1, arg. 2. The Enchiridion distinguishes what pertains to Word and man while speaking of both as one. Counting different natural accounts as two subjects needs the extra counting principle. -/
theorem different_answers_to_what_the_word_and_the_man_are_require_two_subjects_only_under_a_further_counting_rule
    {N P : Type}
    (divine human : N)
    (subject : N → P)
    (difference : divine ≠ human)
    (rule : ∀ n k, n ≠ k → subject n ≠ subject k) :
    subject divine ≠ subject human := rule divine human difference

/-- III.17.1, arg. 3. The phrase about Christ not being mere man excludes an exhaustively human description. The objection treats a further nature as requiring a further bearer. -/
theorem christ_being_more_than_a_mere_man_does_not_yield_another_bearer_without_an_extra_premise
    {P N : Type}
    (christ : P)
    (human divine : N)
    (hasNature : P → N → Prop)
    (bearer : N → P)
    (both : hasNature christ human ∧ hasNature christ divine)
    (more : human ≠ divine)
    (split : ∀ p a c, hasNature p a → hasNature p c → a ≠ c → bearer a ≠ bearer c) :
    bearer human ≠ bearer divine := split christ human divine both.1 both.2 more

/-- III.17.1, arg. 4. One predicate of Christ is also predicated of the Father, while another is denied of the Father. This distinguishes the predicates in the objector’s argument. -/
theorem what_the_father_is_and_is_not_supplies_two_descriptions_of_christ_without_yet_counting_subjects
    {P D : Type}
    (christ father : P)
    (first second : D)
    (applies : P → D → Prop)
    (christology : applies christ first ∧ applies christ second)
    (trinity : applies father first ∧ ¬ applies father second) :
    (applies christ first ∧ applies christ second) ∧ first ≠ second := ⟨christology,fun eq => trinity.2 (eq ▸ trinity.1)⟩

/-- III.17.1, ad 4. The shared something is the divine nature predicable in the abstract. Humanity is said through the concrete indeterminate bearer. No second bearer follows from the predicate absent from the Father. -/
theorem sharing_the_fathers_divinity_and_bearing_humanity_can_be_predicated_of_one_and_the_same_son
    {P : Type}
    (son father man : P)
    (divine human : P → Prop)
    (divinity : divine father ∧ divine son)
    (humanity : human man ∧ ¬ human father)
    (suppositum : man = son) :
    (divine son ∧ human son) ∧ (divine father ∧ ¬ human father) ∧ son ≠ father := by
  have h : human son := suppositum ▸ humanity.1
  exact ⟨⟨divinity.2,h⟩,⟨divinity.1,humanity.2⟩,fun e => humanity.2 (e ▸ h)⟩

/-- III.17.1, arg. 5. The objection treats one nature in Trinity and two natures in the Incarnation as a symmetrical rule for neutral predication. This requires a transferable principle connecting the two counts. -/
theorem johns_one_in_the_trinity_gives_a_duality_in_christ_only_if_the_number_of_natures_always_fixes_the_unqualified_numeral
    {M : Type}
    (trinity incarnation : M)
    (natures numeral : M → Nat)
    (john : numeral trinity = 1)
    (sharedNature : natures trinity = 1)
    (two : natures incarnation = 2)
    (analogy : numeral trinity = natures trinity → numeral incarnation = natures incarnation) :
    numeral incarnation = 2 := (analogy (john.trans sharedNature.symm)).trans two

/-- III.17.1, ad 5. The divine nature can be predicated abstractly of the three persons. The two natures of Christ cannot both be so predicated. Counting referents of his two concrete names yields just one, counting natures does not. -/
theorem the_same_subject_under_both_names_blocks_the_unqualified_incarnational_dual_despite_two_natures
    {P N : Type}
    (son man : P)
    (divine human : N)
    (abstractlyPredicated : N → Prop)
    (identity : son = man)
    (difference : divine ≠ human)
    (asymmetry : abstractlyPredicated divine ∧ ¬ abstractlyPredicated human) :
    (abstractlyPredicated divine ∧ ¬ abstractlyPredicated human) ∧ (∃ p, ∀ q, q = son ∨ q = man ↔ q = p) ∧ ¬ (∃ n, ∀ m, m = divine ∨ m = human ↔ m = n) := by
  have counts := Aquinas.BeingAndWill.two_names_and_two_natures_can_designate_exactly_one_subject son man divine human identity difference
  exact ⟨asymmetry,counts⟩

/-- III.17.1, arg. 6. The reference to Physics III treats one and two as denominations. The objection requires the duality qualified by of natures to apply to Christ without a qualification. -/
theorem denominative_number_counts_two_things_in_christ_only_if_duality_of_natures_is_denominated_of_the_whole_without_qualification
    {P : Type}
    (christ : P)
    (twoNatures calledTwo : P → Prop)
    (union : twoNatures christ)
    (denominative : ∀ p, twoNatures p → calledTwo p) :
    calledTwo christ := denominative christ union

/-- III.17.1, arg. 7. Substantial forms distinguish things under the usual rule. The question is whether both natures in the hypostatic union enter as independent constitutive forms of separately subsisting things. -/
theorem applying_porphyrys_rule_about_substantial_form_to_both_natures_independently_would_count_two_subsistents
    {N P : Type}
    (divine human : N)
    (independent : N → Prop)
    (subject : N → P)
    (substantial : independent divine ∧ independent human)
    (distinct : divine ≠ human)
    (porphyry : ∀ x y, independent x → independent y → x ≠ y → subject x ≠ subject y) :
    subject divine ≠ subject human := porphyry divine human substantial.1 substantial.2 distinct

/-- III.17.1, s. c.. Boethius predicates unity of whatever is insofar as it is. The confession that Christ exists supplies the subject of the counterauthority. -/
theorem the_boethian_conversion_of_being_and_one_applies_to_the_subsistent_christ
    {P : Type}
    (christ : P)
    (existsAsSubject one : P → Prop)
    (confession : existsAsSubject christ)
    (boethius : ∀ p, existsAsSubject p → one p) :
    ∃ p, p = christ ∧ one p := ⟨christ,rfl,boethius christ confession⟩

/-- III.17.2, arg. 1. Damascene doubles what follows nature. The argument requires being from a nature as form to determine a numerically distinct being of its bearer. -/
theorem being_from_form_counts_two_acts_of_personal_existence_if_forms_always_individuate_those_acts
    {N E : Type}
    (divine human : N)
    (beingFrom : N → E)
    (distinct : divine ≠ human)
    (individuates : ∀ a b, a ≠ b → beingFrom a ≠ beingFrom b) :
    beingFrom divine ≠ beingFrom human := individuates divine human distinct

/-- III.17.2, arg. 2. The objection assigns eternal being to the Son and temporal being to the man. Incompatibility follows if those temporal profiles apply to the same sort of being. -/
theorem different_temporal_profiles_distinguish_whatever_is_meant_by_eternal_and_by_begun_being
    {E : Type}
    (sonsBeing humanBeing : E)
    (eternal : E → Prop)
    (divine : eternal sonsBeing)
    (temporal : ¬ eternal humanBeing) :
    sonsBeing ≠ humanBeing := fun e => temporal (e ▸ divine)

/-- III.17.2, arg. 3. One divine nature and one being are proposed as a model for counting the two natures in Christ. The inference assumes the comparison transfers across mysteries. -/
theorem the_trinitarian_analogy_counts_two_beings_in_the_incarnation_if_acts_of_being_follow_the_number_of_natures_uniformly
    {N E : Type}
    (divine human : N)
    (existence : N → E)
    (two : divine ≠ human)
    (uniform : ∀ x y, existence x = existence y → x = y) :
    existence divine ≠ existence human := fun h => two (uniform divine human h)

/-- III.17.2, ad 3. The reply explains why the three persons do not have three beings. For each the being of the person is the being of the same divine nature. -/
theorem the_identity_of_divine_personal_being_with_the_one_natural_being_gives_one_being_of_the_three_persons
    {P E : Type}
    (father son spirit : P)
    (divineBeing : E)
    (personal : P → E)
    (identity : ∀ p, personal p = divineBeing) :
    personal father = personal son ∧ personal son = personal spirit := ⟨(identity father).trans (identity son).symm,(identity son).trans (identity spirit).symm⟩

/-- III.17.2, arg. 4. The soul gives actuality to the body. What it gives cannot be the uncreated divine being. Whether it adds another subsisting subject needs a further premise. -/
theorem the_souls_actualization_of_the_body_is_distinct_from_uncreated_divine_being_on_the_objects_own_terms
    {E : Type}
    (animation divineBeing : E)
    (fromSoul uncreated : E → Prop)
    (life : fromSoul animation)
    (created : ∀ e, fromSoul e → ¬ uncreated e)
    (eternal : uncreated divineBeing) :
    animation ≠ divineBeing := fun e => created animation life (e ▸ eternal)

/-- III.17.2, ad 4. The animated composite supplies that by which the person is human. Its giving natural completion does not establish a second suppositum independently bearing personal being. -/
theorem the_soul_completes_the_nature_of_the_body_while_the_subsisting_person_is_what_has_being
    {N P : Type}
    (humanity : N)
    (son : P)
    (animated complete : N → Prop)
    (subsistsWith : P → N → Prop)
    (subject : N → P)
    (soul : animated humanity)
    (form : ∀ n, animated n → complete n)
    (union : subsistsWith son humanity)
    (bearer : ∀ p n, subsistsWith p n → subject n = p) :
    complete humanity ∧ subject humanity = son := ⟨form humanity soul,bearer son humanity union⟩

/-- III.17.2, s. c.. The objection and counterauthority must specify what is counted. If numerical separation between acts of personal being would entail two subjects, the unity just established excludes that separation. -/
theorem the_conversion_of_being_and_one_excludes_two_personal_beings_given_the_unity_of_the_subject
    {E P : Type}
    (belongs : E → P)
    (personal : E → Prop)
    (christ : P)
    (oneSubject : ∀ e, personal e → belongs e = christ)
    (convertibility : ∀ e f, personal e → personal f → e ≠ f → belongs e ≠ belongs f) :
    ∀ e f, personal e → personal f → e = f := by
  intro e f he hf
  apply Classical.byContradiction
  intro different
  exact convertibility e f he hf different ((oneSubject e he).trans (oneSubject f hf).symm)

end Aquinas.TheDifferentCountsOfNaturesAndSubsistingSubjects
