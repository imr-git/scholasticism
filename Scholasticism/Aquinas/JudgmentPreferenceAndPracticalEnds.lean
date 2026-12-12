import Scholasticism.Aquinas.MoralChoice

namespace Aquinas.JudgmentPreferenceAndPracticalEnds

/-- I–II.13.1, s.c. and co. A choice has its act from appetite and its order from reason. The example of a courageous deed performed for love of God shows how one act can be attributed to two principles under these distinct descriptions. -/
theorem the_wills_movement_retains_its_subject_when_reason_orders_its_object {Act Power : Type}
    (choice courage : Act)
    (chosen pursues ordered appetitive rationalForm : Act → Prop)
    (elicits orders : Power → Act → Prop)
    (will reason fortitude charity : Power)
    (elements : ∀ a, chosen a → pursues a ∧ ordered a)
    (movement : ∀ a, pursues a → appetitive a)
    (formFromOrder : ∀ a, ordered a → rationalForm a)
    (decision : chosen choice)
    (seat : ∀ a, appetitive a → elicits will a)
    (ruleOfReason : ∀ a, rationalForm a → orders reason a)
    (bravery : elicits fortitude courage)
    (motive : orders charity courage)
    (different : fortitude ≠ charity) :
    (elicits will choice ∧ orders reason choice) ∧ ¬ (∀ u v a, elicits u a → orders v a → u = v) := by
  obtain ⟨app,rat⟩ := Aquinas.MoralChoice.choice_is_appetite_informed_by_reason chosen pursues ordered appetitive rationalForm choice elements movement formFromOrder decision
  exact ⟨⟨seat _ app,ruleOfReason _ rat⟩, fun all => different (all _ _ _ bravery motive)⟩

/-- I–II.13.1 arg. 1–2 and ad 1–2. Comparison and the practical judgment belong to reason. A subsequent choice can take up their very object without being either the comparison or its conclusion. -/
theorem a_judgment_can_conclude_comparison_and_precede_the_choice_it_explains {Act Good : Type}
    (comparison verdict decision : Act)
    (precedesAct : Act → Act → Prop)
    (objectOf : Act → Good)
    (deliberation : precedesAct comparison verdict)
    (follows : precedesAct verdict decision)
    (transitive : ∀ a b c, precedesAct a b → precedesAct b c → precedesAct a c)
    (irreflexive : ∀ a, ¬ precedesAct a a)
    (sameGood : objectOf verdict = objectOf decision) :
    comparison ≠ decision ∧ verdict ≠ decision ∧ ¬ (∀ a b, objectOf a = objectOf b → a = b) := by
  have earlier := transitive _ _ _ deliberation follows
  have diff : verdict ≠ decision := fun h => irreflexive decision (h ▸ follows)
  exact ⟨fun h => irreflexive decision (h ▸ earlier),diff,fun all => diff (all _ _ sameGood)⟩

/-- I–II.13.1 arg. 3 and ad 3. Ignorance pertains to what ought to be chosen. Distinguish identifying the fitting good from following one’s presentation in choosing. An erroneous presentation and a choice that follows it can coexist. -/
theorem ignorance_about_the_eligible_good_can_account_for_a_misdirected_choice {Good Person : Type}
    (agent : Person)
    (judged picked fitting : Person → Good)
    (knowsWhat : Person → Prop)
    (mistake : judged agent ≠ fitting agent)
    (follows : picked agent = judged agent)
    (knowledge : ∀ x, knowsWhat x → judged x = fitting x) :
    ¬ knowsWhat agent ∧ picked agent ≠ fitting agent ∧ picked agent = judged agent := by
  exact ⟨fun h => mistake (knowledge _ h),fun h => mistake (follows.symm.trans h),follows⟩

/-- I–II.13.2 arg. 1, arg. 2, s.c., co., ad 1 and ad 2. Aquinas distinguishes two perceived foods from two open alternatives for appetite in the same circumstances. His sheep pursues one for an end and refuses another. The condition on sensitive appetite is Aquinas’s philosophical premise. -/
theorem preferring_one_herb_in_behavior_need_not_require_two_appetitively_open_options {Agent Food : Type}
    (sheep : Agent)
    (one other : Food)
    (chooses animal : Agent → Prop)
    (openTo sees eats refuses : Agent → Food → Prop)
    (forEnd voluntary : Agent → Prop)
    (many : ∀ a, chooses a → ∃ x y, openTo a x ∧ openTo a y ∧ x ≠ y)
    (fixed : ∀ a x y, animal a → openTo a x → openTo a y → x = y)
    (brute : animal sheep)
    (grass : sees sheep one ∧ sees sheep other ∧ one ≠ other)
    (behavior : eats sheep one ∧ refuses sheep other)
    (appetite : forEnd sheep ∧ voluntary sheep) :
    (∃ x y, sees sheep x ∧ sees sheep y ∧ x ≠ y ∧ eats sheep x ∧ refuses sheep y) ∧ forEnd sheep ∧ voluntary sheep ∧ ¬ chooses sheep := by
  have no := Aquinas.MoralChoice.determination_to_one_excludes_choice chooses animal openTo sheep many fixed brute
  exact ⟨⟨one,other,grass.1,grass.2.1,grass.2.2,behavior⟩,appetite.1,appetite.2,no⟩

inductive ForkRoad where
  | first | second | third
  deriving DecidableEq

def remainingRoad (firstOpen secondOpen : Bool) : ForkRoad :=
  if firstOpen then .first else if secondOpen then .second else .third

/-- I–II.13.2 arg. 3 and ad 3. Elimination on an exhaustive three-way fork yields the third road. A fixed response to the first two failed tests gives the identical outcome. The path alone does not decide which mechanism produced it. -/
theorem the_third_road_can_result_from_inference_or_a_fixed_response
    (track : ForkRoad) (firstAbsent : track ≠ .first) (secondAbsent : track ≠ .second) :
    track = .third ∧ remainingRoad false false = track := by
  cases track with
  | first => exact (firstAbsent rfl).elim
  | second => exact (secondAbsent rfl).elim
  | third => exact ⟨rfl,rfl⟩

/-- I–II.13.2 arg. 3 and ad 3. The operation of a clock displays its maker’s art. Aquinas extends the comparison to natural operations through divine art. The inference from order of the operation to rational deliberation by the operating subject needs an additional premise. -/
theorem the_directing_art_can_explain_order_in_a_subject_that_lacks_deliberation {Director Subject : Type}
    (clock animal : Subject)
    (maker divine : Director)
    (directs : Director → Subject → Prop)
    (rationalSource : Director → Prop)
    (ordered deliberates : Subject → Prop)
    (transmission : ∀ d s, rationalSource d → directs d s → ordered s)
    (art : rationalSource maker ∧ directs maker clock)
    (nature : rationalSource divine ∧ directs divine animal)
    (mechanical : ¬ deliberates clock) :
    ordered clock ∧ ordered animal ∧ ¬ (∀ s, ordered s → deliberates s) := by
  have orderedClock := transmission _ _ art.1 art.2
  exact ⟨orderedClock,transmission _ _ nature.1 nature.2,fun all => mechanical (all clock orderedClock)⟩

/-- I–II.13.3 arg. 2, s.c., co. and ad 2. The physician assumes bodily health. Care of the soul can assess health or infirmity in relation to a further end. A principle of one inference can accordingly be matter for choice in another. The ultimate end supplies a principle throughout. -/
theorem health_as_a_medical_principle_can_be_considered_in_a_further_practical_inquiry {Good Inquiry : Type}
    (medicine care : Inquiry)
    (health lastEnd : Good)
    (chosen conclusion given eligible : Inquiry → Good → Prop)
    (decision : ∀ r g, chosen r g → conclusion r g)
    (start : ∀ r g, given r g → ¬ conclusion r g)
    (medicalEnd : given medicine health)
    (another : eligible care health)
    (further : ∀ r g, given r g → ¬ eligible r g)
    (ultimate : ∀ r, given r lastEnd) :
    (¬ chosen medicine health ∧ eligible care health ∧ medicine ≠ care) ∧ (∀ r, ¬ chosen r lastEnd) := by
  have no := Aquinas.MoralChoice.an_end_as_principle_is_not_chosen chosen conclusion given medicine health decision start medicalEnd
  exact ⟨⟨no,another,fun h => further care health (h ▸ medicalEnd) another⟩,fun r h => start _ _ (ultimate r) (decision _ _ h)⟩

/-- I–II.13.3 arg. 1–2 and both replies. A virtue gives the right subordinate end. Two genuine candidates ordered to happiness can be eligible without multiplying ultimate ends or requiring the selection of both. -/
theorem the_proper_ends_of_virtues_can_be_eligible_in_relation_to_happiness {Good : Type}
    (one other happiness : Good)
    (proper ultimate eligible : Good → Prop)
    (toward : Good → Good → Prop)
    (ends : proper one ∧ proper other)
    (distinct : one ≠ other)
    (order : ∀ g, proper g → toward g happiness)
    (deliberable : ∀ g, proper g → toward g happiness → eligible g)
    (last : ∀ g, ultimate g ↔ g = happiness) :
    (∃ x y, eligible x ∧ eligible y ∧ x ≠ y ∧ toward x happiness ∧ toward y happiness) ∧ (∀ x y, ultimate x → ultimate y → x = y) := by
  have h := order _ ends.1
  have k := order _ ends.2
  exact ⟨⟨one,other,deliberable _ ends.1 h,deliberable _ ends.2 k,distinct,h,k⟩,fun x y hx hy => ((last _).1 hx).trans ((last _).1 hy).symm⟩

end Aquinas.JudgmentPreferenceAndPracticalEnds
