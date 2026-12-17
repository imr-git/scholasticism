import Scholasticism.Lombard.ThreeIncarnationAccountsArguments
import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.PersonalBelongingAndAccidentalUnion

/-- III.2.6 arg. 1 and ad 1. In Augustine’s examples only the garment changes while the wearer keeps his form. Lombard transmits the comparison. Aquinas applies this feature to the betterment of the assumed humanity while the Word is unchanged. The shared direction of change supplies no entailment from garment to accident. -/
theorem the_garment_comparison_transfers_a_direction_of_change_without_transferring_accidental_union {Case : Type}
    (wisdom food ring garment incarnation : Case)
    (changed changesReceiver accidental : Case → Prop)
    (wisdomCase : ¬ changed wisdom ∧ changesReceiver wisdom)
    (foodCase : changed food ∧ changesReceiver food)
    (ringCase : ¬ changed ring ∧ ¬ changesReceiver ring)
    (cloth : changed garment ∧ ¬ changesReceiver garment)
    (assumptionCase : changed incarnation ∧ ¬ changesReceiver incarnation)
    (garmentAccidental : accidental garment)
    (personal : ¬ accidental incarnation) :
    (changed garment ∧ ¬ changesReceiver garment ∧ accidental garment) ∧ ¬ (changed food ∧ ¬ changesReceiver food) ∧ ¬ (∀ x, changed x → ¬ changesReceiver x → accidental x) := by
  have analogy := Lombard.the_habit_analogy_selects_change_in_the_assumed_without_change_in_the_assumer wisdom food ring garment changed changesReceiver wisdomCase foodCase ringCase cloth
  exact ⟨⟨analogy.1.1,analogy.1.2,garmentAccidental⟩,analogy.2.2.1,fun all => personal (all _ assumptionCase.1 assumptionCase.2)⟩

/-- III.2.6 arg. 2 and ad 2. Compare a separated soul subsequently reunited with its body and a person who acquires whiteness. Both additions are later than the subject in the relevant state. One shares the subject’s vital existence and the other determines it as white. The temporal condition does not settle the ontological one. -/
theorem the_resurrected_body_defeats_an_unqualified_inference_from_later_arrival_to_accident {Addition : Type}
    (body whiteness : Addition)
    (later sharesExistence accidental : Addition → Prop)
    (restoration : later body ∧ sharesExistence body)
    (color : later whiteness ∧ accidental whiteness)
    (commonBeing : ∀ x, sharesExistence x → ¬ accidental x) :
    (later whiteness ∧ accidental whiteness) ∧ (later body ∧ ¬ accidental body) ∧ ¬ (∀ x, later x → accidental x) := by
  have no := commonBeing _ restoration.2
  exact ⟨color,⟨restoration.1,no⟩,fun all => no (all _ restoration.1)⟩

/-- III.2.6 arg. 3 and ad 3. The objection treats everything outside the divine specific essence as an accident. Aristotle’s substance can signify essence or concrete supposit. Apply III.2.2 to what the Word assumes. Personal belonging can be substantial without including humanity in the divine nature. -/
theorem belonging_to_the_person_is_a_substantial_alternative_to_changing_the_divine_essence {Nature Person : Type}
    (humanity : Nature)
    (word : Person)
    (assumed inSupposit intrinsic accidental : Nature → Person → Prop)
    (incarnate : assumed humanity word)
    (personal : ∀ n p, assumed n p → inSupposit n p)
    (divine : ¬ intrinsic humanity word)
    (unity : ∀ n p, inSupposit n p → assumed n p → ¬ accidental n p) :
    (¬ intrinsic humanity word ∧ ¬ accidental humanity word) ∧ ¬ (∀ n p, ¬ intrinsic n p → accidental n p) := by
  have h := Aquinas.PersonalUnion.humanity_belongs_to_the_person humanity word assumed inSupposit intrinsic incarnate personal divine
  have no := unity _ _ h.1 incarnate
  exact ⟨⟨h.2,no⟩,fun choice => no (choice _ _ h.2)⟩

/-- III.2.6 arg. 4 and ad 4. A hand belonging to the concrete agent is instrumental and an axe apart from the agent is also instrumental. Damascene’s predicate of instrument therefore leaves the extra premise of mere external connection unproved. Cyril rejects reducing Emmanuel to the service of an instrument. -/
theorem the_hand_and_the_axe_exhibit_two_ways_of_being_an_instrument {Thing : Type}
    (hand axe : Thing)
    (instrument belongs : Thing → Prop)
    (member : instrument hand ∧ belongs hand)
    (implement : instrument axe ∧ ¬ belongs axe) :
    (∃ x, instrument x ∧ belongs x) ∧ (∃ x, instrument x ∧ ¬ belongs x) ∧ ¬ (∀ x, instrument x → ¬ belongs x) := by
  exact ⟨⟨hand,member⟩,⟨axe,implement⟩,fun all => all _ member.1 member.2⟩

/-- III.2.6 s.c. An accidental predicate can say how much, what quality, or in what state. The response received from Alexander III takes perfect humanity to say what Christ is. Its attribution would be lost if every predicate in the assumed humanity were confined to an accidental determination. -/
theorem perfect_humanity_is_a_what_predicate_in_alexanders_decretal {Predicate : Type}
    (human : Predicate)
    (answersWhat accidental : Predicate → Prop)
    (decree : answersWhat human)
    (category : ∀ p, accidental p → ¬ answersWhat p) :
    ¬ accidental human ∧ ¬ (∀ p, answersWhat p → accidental p) := by
  have exclude := fun h => category _ h decree
  exact ⟨exclude,fun all => exclude (all _ decree)⟩

/-- III.2.6 co. The marks attributed to the separating account include
    indwelling, agreement, instrumental cooperation, shared honor and
    shared names. The earlier countermodel realizes them on two subjects.
    It therefore refutes their collective sufficiency for hypostatic unity. -/
theorem the_five_forms_of_concord_together_leave_the_number_of_subjects_undetermined :
    ¬ (∀ (will honor name : Bool → Unit) (dwells operates : Bool → Bool → Prop),
      will false = will true → honor false = honor true → name false = name true →
      dwells false true → operates false true → (false : Bool) = true) := by
  obtain ⟨w,h,n,d,o,hw,hh,hn,hd,ho,ne⟩ := Aquinas.PersonalUnion.concordant_predicates_do_not_identify_subjects
  exact fun general => ne (general w h n d o hw hh hn hd ho)

/-- III.2.6 co. Aquinas distinguishes maintaining two natures after the union from maintaining one subsisting subject. The first reported account could retain two natures and divide the subjects; confusion could retain one subject while abolishing the difference of natures. The second account as he construes it satisfies both conditions. -/
theorem union_in_one_subject_preserves_both_tests_that_confusion_and_separation_fail {Account : Type}
    (orthodox confusion separation : Account)
    (twoNatures oneSubject : Account → Prop)
    (received : twoNatures orthodox ∧ oneSubject orthodox)
    (collapsed : oneSubject confusion ∧ ¬ twoNatures confusion)
    (divided : twoNatures separation ∧ ¬ oneSubject separation) :
    (twoNatures orthodox ∧ oneSubject orthodox) ∧ ¬ (∀ a, oneSubject a → twoNatures a) ∧ ¬ (∀ a, twoNatures a → oneSubject a) := by
  exact ⟨received,fun all => collapsed.2 (all _ collapsed.1),fun all => divided.2 (all _ divided.1)⟩

end Aquinas.PersonalBelongingAndAccidentalUnion
