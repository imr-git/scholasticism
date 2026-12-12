import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.ShameAndReproach
import Scholasticism.Aquinas.OneRegenerationAndRepeatedHealing

namespace Aquinas.ThePenitentialChoiceAndTheSpecialObjectOfAmendment

/-- III.85.1, arg. 1. The objector observes that the other sacraments are not virtues. Generalizing from them requires an additional premise about extending this property to penance. -/
theorem classification_among_the_sacraments_would_exclude_every_virtue_if_the_other_sacraments_supplied_an_exhaustive_analogy
    {X : Type}
    (penance baptism : X)
    (sacramental virtue : X → Prop)
    (members : sacramental penance ∧ sacramental baptism)
    (contrast : ¬ virtue baptism)
    (analogy : ∀ x y, sacramental x → sacramental y → ¬ virtue x → ¬ virtue y) :
    ¬ virtue penance := analogy _ _ members.2 members.1 contrast

/-- III.85.1, ad 1. Lombard IV.14 distinguishes inward virtue from the sacramental sign. Aquinas explains why penance admits this conjunction of aspects by the further premise that the person’s own acts supply its matter. -/
theorem penance_provides_a_virtuous_inner_act_and_an_outward_sign_where_baptism_itself_is_sacramental_without_being_a_virtue
    {A : Type}
    (inward outward baptism : A)
    (virtue sacramental saves justifies asMatter : A → Prop)
    (mental : virtue inward)
    (sign : sacramental outward)
    (washing : sacramental baptism ∧ ¬ virtue baptism)
    (both : ∀ x, (x = inward ∨ x = outward) → saves x ∧ justifies x)
    (humanActs : asMatter outward) :
    (virtue inward ∧ saves inward ∧ justifies inward) ∧ (asMatter outward ∧ sacramental outward) ∧ ¬ (∀ x, sacramental x → virtue x) := by
  have h := Lombard.a_virtuous_inward_act_and_an_outward_sacramental_sign_can_share_a_saving_end_in_distinct_respects inward outward baptism virtue sacramental saves justifies mental sign washing both
  exact ⟨h.1,⟨humanActs,h.2.1.1⟩,h.2.2.2⟩

/-- III.85.1, arg. 2. Aristotle treats shame as a passion, visible in the body, and discusses its relation to moral development. II–II.144.1 already distinguishes a laudable fear from perfected virtue. The objection extends the exclusion from shame to bodily sorrow for a shameful deed. -/
theorem the_exclusion_of_shame_from_perfected_virtue_supplies_a_comparison_that_still_needs_a_premise_applying_to_penitential_sorrow
    {A : Type}
    (shame sorrow : A)
    (laudable unsettled perfected bodilyPassion : A → Prop)
    (praise : laudable shame)
    (fear : unsettled shame)
    (perfection : ∀ a, perfected a → ¬ unsettled a)
    (tears : bodilyPassion sorrow)
    (excludes : ∀ a, bodilyPassion a → ¬ perfected a) :
    (∃ a, laudable a ∧ ¬ perfected a) ∧ ¬ perfected sorrow := ⟨Aquinas.ShameAndReproach.a_praiseworthy_fear_need_not_be_a_perfected_virtue laudable unsettled perfected shame praise fear perfection,excludes _ tears⟩

/-- III.85.1, ad 2. The reply distinguishes a reason to be ashamed of present wrongdoing from a reason to repent of an earlier act. It uses the possibility that a person once vicious is now virtuous. -/
theorem a_past_wrong_can_be_the_object_of_right_choice_in_someone_who_now_possesses_virtue
    {P : Type}
    (convert : P)
    (previouslyWrong nowWrong nowVirtuous mayRepent : P → Prop)
    (past : previouslyWrong convert)
    (amendment : nowVirtuous convert)
    (present : ∀ p, nowVirtuous p → ¬ nowWrong p)
    (properObject : ∀ p, previouslyWrong p → nowVirtuous p → mayRepent p) :
    (mayRepent convert ∧ nowVirtuous convert) ∧ ¬ nowWrong convert := ⟨⟨properObject _ past amendment,amendment⟩,present _ amendment⟩

/-- III.85.1, arg. 3. The objection alleges irrationality because the past is fixed. The argument depends on a particular account of what the penitent is trying to change. -/
theorem regret_would_be_futile_if_its_chosen_end_were_to_make_a_past_occurrence_never_have_happened
    {A : Type}
    (regret : A)
    (aimsToUndoPast impossibleAim foolish : A → Prop)
    (proposedEnd : aimsToUndoPast regret)
    (fixedPast : ∀ a, aimsToUndoPast a → impossibleAim a)
    (practical : ∀ a, impossibleAim a → foolish a) :
    foolish regret := practical _ (fixedPast _ proposedEnd)

/-- III.85.1, ad 3. Aquinas specifies offense against God and liability to punishment as consequences the penitent intends to remove. Removing a consequence leaves intact the truth that the deed occurred. -/
theorem reparation_can_address_an_outstanding_liability_even_while_the_offense_remains_a_fact_about_the_past
    {T : Type}
    (later : T)
    (deedOccurred liabilityRemoved liabilityOutstanding : T → Prop)
    (history : deedOccurred later)
    (reparation : liabilityRemoved later)
    (effect : ∀ t, liabilityRemoved t → ¬ liabilityOutstanding t) :
    (deedOccurred later ∧ ¬ liabilityOutstanding later) ∧ ¬ (∀ t, deedOccurred t → liabilityOutstanding t) := by
  have no := effect _ reparation
  exact ⟨⟨history,no⟩,fun h => no (h _ history)⟩

/-- III.85.1, s. c.. The counterauthority appeals to Aristotle on the aim of legislation and to the specific command to repent. Its immediate conclusion concerns an act of virtue. -/
theorem the_divine_precept_in_matthew_supports_classing_penance_among_acts_that_the_lawgiver_directs_to_virtue
    {A : Type}
    (repent : A)
    (commanded directsToVirtue virtuousAct : A → Prop)
    (matthew : commanded repent)
    (legislator : ∀ a, commanded a → directsToVirtue a)
    (classification : ∀ a, directsToVirtue a → virtuousAct a) :
    virtuousAct repent := classification _ (legislator _ matthew)

/-- III.85.1, co.. The positive proof takes moderated sorrow over one’s own fault with the intent to remove it. Its virtuous character turns on choice under right reason. A tearful bodily response by itself does not establish this voluntary end. -/
theorem sorrow_measured_by_reason_and_chosen_for_amendment_is_a_virtuous_act_distinguishable_from_a_mere_bodily_passion
    {A : Type}
    (choice passion : A)
    (mourns aimsAmend reasonable virtuous bodily : A → Prop)
    (sorrow : mourns choice)
    (purpose : aimsAmend choice)
    (measure : ∀ a, mourns a → aimsAmend a → reasonable a)
    (virtue : ∀ a, reasonable a → virtuous a)
    (expression : bodily passion ∧ ¬ aimsAmend passion) :
    virtuous choice ∧ ¬ (∀ a, bodily a → aimsAmend a) := ⟨Aquinas.Tertia.sorrow_for_a_past_act_can_be_voluntarily_ordered_to_its_amendment A choice mourns aimsAmend reasonable virtuous sorrow purpose measure virtue,fun h => expression.2 (h _ expression.1)⟩

/-- III.85.2, arg. 1. The objection appeals to 1 Corinthians 13 and Augustine on rightly ordered affections. It identifies penance without remainder with sorrow flowing directly from charity. -/
theorem the_symmetry_between_joy_at_good_and_sorrow_at_evil_would_suffice_if_the_act_of_penance_were_exhausted_by_displeasure
    {A : Type}
    (repentance : A)
    (fromCharity simpleAffection requiresSpecialVirtue : A → Prop)
    (source : fromCharity repentance)
    (reduction : ∀ a, fromCharity a → simpleAffection a)
    (exclusive : ∀ a, simpleAffection a → ¬ requiresSpecialVirtue a) :
    ¬ requiresSpecialVirtue repentance := fun h => exclusive _ (reduction _ source) h

/-- III.85.2, ad 1. The pleasure of charity in past good exemplifies its own elicited act. Working to repair an offense specifies a further act which charity commands by ordering it to its end. -/
theorem charity_can_command_a_reparative_act_whose_immediate_principle_is_a_distinct_virtue
    {A : Type}
    (amendment joy : A)
    (repairs elicitedByCharity commandedByCharity fromSpecialVirtue : A → Prop)
    (reparation : repairs amendment)
    (direction : ∀ a, repairs a → commandedByCharity a ∧ fromSpecialVirtue a)
    (gladness : elicitedByCharity joy ∧ ¬ fromSpecialVirtue joy) :
    (commandedByCharity amendment ∧ fromSpecialVirtue amendment) ∧ ¬ (∀ a, elicitedByCharity a → fromSpecialVirtue a) := ⟨direction _ reparation,fun h => gladness.2 (h _ gladness.1)⟩

/-- III.85.2, arg. 2. The objection invokes the distinction of habits through acts and objects. It construes the special matter required as an exclusive material class of faults. -/
theorem the_generality_of_the_faults_admitting_repentance_would_exclude_specificity_only_if_material_extension_determined_every_formal_distinction
    {H : Type}
    (penance : H)
    (specialHabit limitedMaterial allKinds : H → Prop)
    (range : allKinds penance)
    (disjoint : ∀ h, allKinds h → ¬ limitedMaterial h)
    (requirement : ∀ h, specialHabit h → limitedMaterial h) :
    ¬ specialHabit penance := fun h => disjoint _ range (requirement _ h)

/-- III.85.2, ad 2. Aquinas grants the material generality. The particular aspect concerns a fault as amendable through a human act cooperating with God. A common range of cases does not force equality of the aspects under which they are considered. -/
theorem the_same_range_of_offenses_can_be_considered_under_distinct_formal_aspects
    {H O R : Type}
    (penance other : H)
    (rangeOf : H → R)
    (aspect : H → O)
    (extension : rangeOf penance = rangeOf other)
    (distinction : aspect penance ≠ aspect other) :
    ¬ (∀ h k, rangeOf h = rangeOf k → aspect h = aspect k) := fun h => distinction (h _ _ extension)

/-- III.85.2, arg. 3. The objection transfers a maxim about expulsion by contraries to every causal mode in which prior fault can be removed. -/
theorem identifying_effective_removal_with_formal_contrariety_would_make_penance_the_opposite_of_every_vice
    {V : Type}
    (removes contrary : V → Prop)
    (extent : ∀ v, removes v)
    (maxim : ∀ v, removes v → contrary v) :
    ∀ v, contrary v := fun v => maxim v (extent v)

/-- III.85.2, ad 3. Aquinas distinguishes formal contrariety, illustrated by white and black in one subject, from cooperating in the effective removal of many remissible faults through grace. -/
theorem a_special_virtue_can_contribute_to_remission_of_a_fault_whose_opposite_habit_is_a_different_virtue
    {V : Type}
    (fault : V)
    (remissible cooperatesInRemoval formallyOpposed : V → Prop)
    (objectCase : remissible fault)
    (assistance : ∀ v, remissible v → cooperatesInRemoval v)
    (opposition : ¬ formallyOpposed fault) :
    cooperatesInRemoval fault ∧ ¬ (∀ v, cooperatesInRemoval v → formallyOpposed v) := by
  have h := assistance _ objectCase
  exact ⟨h,fun all => opposition (all _ h)⟩

/-- III.85.2, s. c.. The citation returns to the special precept concerning repentance and the inference from legislation about virtuous acts. The special object is work to repair an offense. -/
theorem a_precept_specifically_directed_to_amendment_supplies_the_counterauthoritys_reason_to_distinguish_the_corresponding_act
    {A : Type}
    (amend : A)
    (expresslyRequired speciallySpecified distinctAct : A → Prop)
    (command : expresslyRequired amend)
    (object : speciallySpecified amend)
    (mark : ∀ a, expresslyRequired a → speciallySpecified a → distinctAct a) :
    distinctAct amend := mark _ command object

/-- III.85.2, co.. I–II.54.2 explains how acts specified by their formal objects distinguish the species of corresponding habits. Aquinas here identifies the special object as past fault under the aspect of reparable offense against God. -/
theorem the_inherited_rule_for_distinguishing_habits_by_their_formal_objects_applies_to_the_work_of_amending_an_offense_against_god
    {H S O R : Type}
    (penance other : H)
    (species : H → S)
    (characteristic : S → O)
    (objectOf : H → O)
    (rangeOf : H → R)
    (form : ∀ x, objectOf x = characteristic (species x))
    (different : objectOf penance ≠ objectOf other)
    (shared : rangeOf penance = rangeOf other) :
    species penance ≠ species other ∧ ¬ (∀ h k, rangeOf h = rangeOf k → species h = species k) := by
  have d := Aquinas.MoralHabitDistinctions.formal_object_distinguishes_habits species characteristic objectOf penance other form different
  exact ⟨d,fun all => d (all _ _ shared)⟩

end Aquinas.ThePenitentialChoiceAndTheSpecialObjectOfAmendment
