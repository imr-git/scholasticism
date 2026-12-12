import Scholasticism.Aquinas.NaturalHungerCulpableDesireAndTheDistinctionOfEndsFromMeansDisputed

namespace Aquinas.ThreeMeasuresOfGravityAndGregorysFiveMotivesForEatingDisputed

/-- II-II.148.3, arg. 1. The objection invokes Chrysostom’s reading of Eden, the flood and Sodom. To measure guilt by a punishment one needs to establish which wrong is being punished. The text’s attribution of a judgment somewhere in an episode does not settle the identity. -/
theorem assigning_a_severe_penalty_to_gluttony_itself_requires_identifying_the_failing_for_which_the_penalty_was_imposed
    {E V : Type}
    (presentIn punishedFor : E → V → Prop)
    (episode : E)
    (gluttony other : V)
    (associated : presentIn episode gluttony)
    (judicial : punishedFor episode other)
    (distinct : gluttony ≠ other)
    (exclusive : ∀ x y, punishedFor episode x → punishedFor episode y → x = y) :
    presentIn episode gluttony ∧ ¬ punishedFor episode gluttony := ⟨associated,fun h => distinct (exclusive gluttony other h judicial)⟩

/-- II-II.148.3, arg. 2. The objection invokes a gloss on the Psalm ascribing further faults to appetite. The earlier distinction of causal reach from gravity by object applies to this inference. -/
theorem occasioning_further_faults_of_greater_weight_does_not_of_itself_make_a_fault_gravest_by_its_own_object
    {A : Type}
    (occasionsOtherFaults gravestByObject : A → Prop)
    (gluttony : A)
    (gloss : occasionsOtherFaults gluttony)
    (ordering : ¬ gravestByObject gluttony) :
    ¬ (∀ a, occasionsOtherFaults a → gravestByObject a) := Aquinas.GluttonyAndMeasure.generating_further_faults_and_being_gravest_by_object_are_distinct occasionsOtherFaults gravestByObject gluttony gloss ordering

/-- II-II.148.3, arg. 3. The objection combines the order of charity with Sirach’s warning about bodily harm. Inferring superlative gravity also needs a premise making all consideration of object and intention subordinate to injury of the recipient. -/
theorem the_priority_of_love_for_oneself_settles_the_rank_of_every_bodily_consequence_only_if_gravity_transfers_from_recipient_alone
    {A : Type}
    (harmsOneself gravestAfterOffenseAgainstGod : A → Prop)
    (excess : A)
    (sirach : harmsOneself excess)
    (rank : ∀ a, harmsOneself a → gravestAfterOffenseAgainstGod a) :
    gravestAfterOffenseAgainstGod excess := rank excess sirach

/-- II-II.148.3, s. c.. The contrary quotes Gregory on carnal faults. The prior account of gravity supplies a conditional comparison: a sin against a higher good outranks another by its direct matter, without settling everything about its effects. -/
theorem gregorys_claim_of_lesser_guilt_can_be_read_by_the_primary_comparison_of_goods_against_which_an_act_is_directed
    {A G : Type}
    (damages : A → G)
    (higherGood : G → G → Prop)
    (graver : A → A → Prop)
    (divineOffense bodilyExcess : A)
    (objects : higherGood (damages divineOffense) (damages bodilyExcess))
    (measure : ∀ x y, higherGood (damages x) (damages y) → graver x y) :
    graver divineOffense bodilyExcess := Aquinas.MoralSinGravity.the_goods_harmed_supply_a_primary_comparison damages higherGood graver divineOffense bodilyExcess objects measure

/-- II-II.148.3, ad 1. Aquinas attributes expulsion in Genesis to pride at the root and reads the later judgments as concerning faults that followed. A relational model records the two directions of these rival explanations as distinct from a direct identity of all the faults. -/
theorem a_fault_at_the_root_and_a_fault_later_occasioned_are_two_different_places_to_locate_a_biblical_judgment
    {V : Type}
    (occasions : V → V → Prop)
    (root appetite consequence : V)
    (genesis : occasions root appetite)
    (later : occasions appetite consequence)
    (different : root ≠ consequence) :
    ∃ x y, x ≠ y ∧ occasions x appetite ∧ occasions appetite y := ⟨root,consequence,different,genesis,later⟩

/-- II-II.148.3, ad 2. The reply restricts the principle about a superior cause to causes in their own right. An incidental occasion lacking the proper causal relation falls outside that rule. -/
theorem the_preeminence_ascribed_to_a_cause_per_se_does_not_follow_from_merely_furnishing_an_occasion
    {A : Type}
    (occasion perSeCause : A → A → Prop)
    (first second : A)
    (indirect : occasion first second)
    (incidental : ¬ perSeCause first second) :
    ¬ (∀ x y, occasion x y → perSeCause x y) := fun h => incidental (h first second indirect)

/-- II-II.148.3, ad 3. Aquinas distinguishes an incidental harm from what the agent seeks but allows an attributable bodily loss to aggravate the fault. Applying I–II.73.8 to the narrower case additionally assumes lack of foresight. -/
theorem an_unintended_unforeseen_bodily_effect_need_not_aggravate_while_a_further_imputable_consequence_still_can
    {A : Type}
    (intended foreseeable imputable aggravates : A → Prop)
    (bodilyEffect : A)
    (accident : ¬ intended bodilyEffect ∧ ¬ foreseeable bodilyEffect)
    (attribution : ∀ x, imputable x → intended x ∨ foreseeable x)
    (gravity : ∀ x, aggravates x → imputable x) :
    ¬ aggravates bodilyEffect := Aquinas.MoralSinGravity.a_consequence_outside_intent_and_foresight_need_not_aggravate intended foreseeable imputable aggravates bodilyEffect accident attribution gravity

/-- II-II.148.4, arg. 1. The objection classifies time, quantity and the other features as circumstances incapable of distinguishing kinds. A circumstance taken as the motive of the choice would defeat this unrestricted assumption. -/
theorem treating_every_circumstance_as_merely_accidental_excludes_gregorys_division_only_if_none_enters_the_motive
    {A : Type}
    (circumstance givesDistinctMotive : A → Prop)
    (haste : A)
    (temporal : circumstance haste)
    (motive : givesDistinctMotive haste) :
    ¬ (∀ a, circumstance a → ¬ givesDistinctMotive a) := fun h => h haste temporal motive

/-- II-II.148.4, arg. 2. The objection asks why place does not give a further species as time does. Just being describable as a circumstance is insufficient if no new motive is present. -/
theorem the_analogy_from_time_to_place_requires_each_circumstance_to_supply_a_distinct_motive_in_the_same_way
    {A : Type}
    (circumstance suppliesMotive : A → Prop)
    (place : A)
    (role : circumstance place)
    (limit : ¬ suppliesMotive place) :
    ¬ (∀ a, circumstance a → suppliesMotive a) := fun h => limit (h place role)

/-- II-II.148.4, arg. 3. The objector assumes that because virtues generally attend to circumstances their vices are classified in the same way. Attention to a circumstance and its supplying a specific motive need separate treatment. -/
theorem common_attention_to_circumstances_does_not_itself_require_a_single_way_of_dividing_the_faults_opposed_to_every_virtue
    {V : Type}
    (considersCircumstances circumstanceSpecifiesVice : V → Prop)
    (first second : V)
    (joint : considersCircumstances first ∧ considersCircumstances second)
    (distinguishes : circumstanceSpecifiesVice first ∧ ¬ circumstanceSpecifiesVice second) :
    considersCircumstances first ∧ considersCircumstances second ∧ first ≠ second := ⟨joint.1,joint.2,fun h => distinguishes.2 (h ▸ distinguishes.1)⟩

inductive GregoryMotive where
  | costlyKind | elaboratePreparation | excessiveAmount | prematureTime | eagerManner
  deriving DecidableEq

inductive IsidoreAspect where
  | what | howMuch | whenTaken | howTaken
  deriving DecidableEq

def isidoreAspect : GregoryMotive → IsidoreAspect
  | .costlyKind | .elaboratePreparation => .what
  | .excessiveAmount => .howMuch
  | .prematureTime => .whenTaken
  | .eagerManner => .howTaken

theorem gregorys_five_motives_cover_isidores_four_aspects_by_grouping_kind_and_preparation_as_what_is_sought : (∀ a : IsidoreAspect, ∃ g, isidoreAspect g = a) ∧ GregoryMotive.costlyKind ≠ .elaboratePreparation ∧ isidoreAspect .costlyKind = isidoreAspect .elaboratePreparation := by
  refine ⟨?_, by decide, rfl⟩
  intro a
  cases a with
  | what => exact ⟨.costlyKind, rfl⟩
  | howMuch => exact ⟨.excessiveAmount, rfl⟩
  | whenTaken => exact ⟨.prematureTime, rfl⟩
  | howTaken => exact ⟨.eagerManner, rfl⟩

/-- II-II.148.4, ad 1. The reply compares hurrying the time and pursuing a costly food. The circumstance supplies a distinct motive in each case. The argument applies the earlier account of specification in I–II.72.9, which already uses this pair of examples. -/
theorem impatience_with_delay_and_attraction_to_a_costly_kind_distinguish_species_when_motives_specify_them
    {A M S : Type}
    (motive : A → M)
    (species : A → S)
    (premature costly : A)
    (different : motive premature ≠ motive costly)
    (formal : ∀ x y, species x = species y → motive x = motive y) :
    species premature ≠ species costly := Aquinas.MoralSinSpecies.a_circumstance_can_supply_a_new_motive motive species premature costly different formal

/-- II-II.148.4, ad 2. The reply says that place in this division supplies no distinct motive concerning food. If the motive is the same and species is determined by that motive, the change of place introduces no additional species. -/
theorem changing_place_without_a_change_of_appetitive_motive_does_not_introduce_a_further_species_by_that_standard
    {A M S : Type}
    (motive : A → M)
    (speciesOfMotive : M → S)
    (here elsewhere : A)
    (same : motive here = motive elsewhere) :
    speciesOfMotive (motive here) = speciesOfMotive (motive elsewhere) := congrArg speciesOfMotive same

/-- II-II.148.4, ad 3. The reply extends the rule conditionally to other vices. The general argument applies whenever two motives are formally different even if the immediately preceding examples happened to concern eating. -/
theorem the_same_test_can_distinguish_species_in_a_different_vice_when_its_circumstances_supply_distinct_motives
    {A M S : Type}
    (motive : A → M)
    (species : A → S)
    (first second : A)
    (different : motive first ≠ motive second)
    (formal : ∀ x y, species x = species y → motive x = motive y) :
    species first ≠ species second := Aquinas.MoralSinSpecies.a_circumstance_can_supply_a_new_motive motive species first second different formal

end Aquinas.ThreeMeasuresOfGravityAndGregorysFiveMotivesForEatingDisputed
