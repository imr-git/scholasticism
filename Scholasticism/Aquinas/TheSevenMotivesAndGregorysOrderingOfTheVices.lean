import Scholasticism.Aquinas.TheFourPrincipalPassions
import Scholasticism.Aquinas.AHeadAsAnOriginAndAsAnEndThatDirects

namespace Aquinas.TheSevenMotivesAndGregorysOrderingOfTheVices

open Aquinas.MoralPassions Aquinas.MoralPassionOrder

/-- Four objects sought directly, and three ways a connected difficulty
makes a spiritual or another person's good unwelcome. -/
inductive Motive where
  | acclaim | sustenance | propagation | possessions | ownBurden | rivalGood | retaliation
  deriving DecidableEq

inductive ChiefVice where
  | vainglory | gluttony | lust | avarice | sloth | envy | anger
  deriving DecidableEq

def byMotive : Motive → ChiefVice
  | .acclaim => .vainglory
  | .sustenance => .gluttony
  | .propagation => .lust
  | .possessions => .avarice
  | .ownBurden => .sloth
  | .rivalGood => .envy
  | .retaliation => .anger

def motiveOf : ChiefVice → Motive
  | .vainglory => .acclaim
  | .gluttony => .sustenance
  | .lust => .propagation
  | .avarice => .possessions
  | .sloth => .ownBurden
  | .envy => .rivalGood
  | .anger => .retaliation

/-- I-II.84.4, arg. 1. The objector transfers the cardinal distribution to vices. Four proposed heads exhaust the vices only given the premise that every chief vice is opposed to one of those virtues in the stipulated one-to-one way. -/
theorem deriving_the_number_of_chief_vices_from_four_cardinal_virtues_requires_coverage_and_uniqueness_of_their_opposites
    {V H : Type}
    (prudence justice fortitude temperance : H)
    (opposite : H → V)
    (listed : V → Prop)
    (coverage : ∀ v, listed v → (∃ h, (h = prudence ∨ h = justice ∨ h = fortitude ∨ h = temperance) ∧ opposite h = v)) :
    ∀ v, listed v → v = opposite prudence ∨ v = opposite justice ∨ v = opposite fortitude ∨ v = opposite temperance := by
  intro v hv
  obtain ⟨h, alternatives, hvh⟩ := coverage v hv
  rcases alternatives with h | h | h | h <;> subst_vars <;> simp

/-- I-II.84.4, ad 1. A common rule of rational measure can regulate pursuit of food and of possessions. The two mutable goods by which vices are classified still differ. -/
theorem ordering_virtue_by_reason_and_classifying_vice_by_desired_mutable_objects_can_distinguish_two_vices_under_one_rational_norm
    {A G N : Type}
    (foodAct moneyAct : A)
    (food property : G)
    (reason : N)
    (objectOf : A → G)
    (normOf : A → N)
    (goals : objectOf foodAct = food ∧ objectOf moneyAct = property)
    (different : food ≠ property)
    (measure : normOf foodAct = reason ∧ normOf moneyAct = reason) :
    (normOf foodAct = normOf moneyAct ∧ objectOf foodAct ≠ objectOf moneyAct) ∧ ¬ (∀ a b, normOf a = normOf b → objectOf a = objectOf b) := by
  have n := measure.1.trans measure.2.symm
  have h := fun (e : objectOf foodAct = objectOf moneyAct) => different (goals.1.symm.trans (e.trans goals.2))
  exact ⟨⟨n,h⟩,fun all => h (all _ _ n)⟩

/-- I-II.84.4, arg. 2. The objection compares the four principal passions with the names on the moral list. The proof uses the earlier fourfold division to recover the two genuine omissions. -/
theorem hope_and_fear_satisfy_the_prior_definition_of_principal_passions_even_though_neither_names_a_member_of_the_list_of_vices
    {P : Type}
    (hopeName fearName : P)
    (onList : P → Prop)
    (omitted : ¬ onList hopeName ∧ ¬ onList fearName) :
    ((∃ v t, principal v t = Passion.hope) ∧ (∃ v t, principal v t = Passion.fear)) ∧ ¬ onList hopeName ∧ ¬ onList fearName := by
  have h := (Aquinas.TheFourPrincipalPassions.the_four_headings_distinguish_repose_from_completion_within_appetitive_movement .hope).mpr (Or.inr (Or.inl rfl))
  have f := (Aquinas.TheFourPrincipalPassions.the_four_headings_distinguish_repose_from_completion_within_appetitive_movement .fear).mpr (Or.inr (Or.inr rfl))
  exact ⟨⟨h,f⟩,omitted⟩

/-- I-II.84.4, ad 2. The reply explains why hope and fear can be principal under the future heading while pleasure and sorrow retain explanatory priority as endpoints of movements. -/
theorem a_future_good_or_evil_can_be_an_intermediate_object_while_the_appetitive_movement_terminates_in_pleasure_or_sorrow
    {P : Type}
    (hope fear joy sorrow : P)
    (movesToward endpointOf : P → P → Prop)
    (repose : P → Prop)
    (motions : movesToward hope joy ∧ movesToward fear sorrow)
    (terminals : repose joy ∧ repose sorrow)
    (rule : ∀ x y, movesToward x y → repose y → endpointOf y x) :
    endpointOf joy hope ∧ endpointOf sorrow fear := ⟨rule _ _ motions.1 terminals.1,rule _ _ motions.2 terminals.2⟩

/-- I-II.84.4, arg. 3. The conditional premise connecting the two ranks does the work in this objection. Question 25 supplies the actual exclusion of anger from the four passion headings. -/
theorem excluding_anger_as_a_capital_vice_would_follow_if_the_rank_of_every_vice_required_the_same_rank_in_its_corresponding_passion
    {V : Type}
    (angerVice : V)
    (capital : V → Prop)
    (transfer : capital angerVice → (∃ v t, principal v t = Passion.anger)) :
    ¬ capital angerVice := by
  intro h
  have c := (Aquinas.TheFourPrincipalPassions.the_four_headings_distinguish_repose_from_completion_within_appetitive_movement .anger).mp (transfer h)
  exact (by decide : ¬ ((Passion.anger = .joy ∨ Passion.anger = .sorrow) ∨ (Passion.anger = .hope ∨ Passion.anger = .fear))) c

/-- I-II.84.4, ad 3. The reply identifies the special motive of anger as a response under a description of retributive justice. The proof presupposes only appearance to the agent. -/
theorem the_appearance_of_justice_can_distinguish_retaliatory_anger_from_quiet_envy_even_when_both_respond_to_anothers_good
    {A : Type}
    (angry envious : A)
    (concernsOther apparentJustice seeksRedress : A → Prop)
    (responses : concernsOther angry ∧ concernsOther envious)
    (appearance : apparentJustice angry)
    (motive : ∀ a, apparentJustice a → seeksRedress a)
    (quiet : ¬ seeksRedress envious) :
    (concernsOther angry ∧ concernsOther envious) ∧ (seeksRedress angry ∧ ¬ seeksRedress envious) ∧ angry ≠ envious := by
  have h := motive _ appearance
  exact ⟨responses,⟨h,quiet⟩,fun eq => quiet (eq ▸ h)⟩

/-- I-II.84.4, arg. 4. The objection assumes that every vice called a first beginning has the same list status as avarice. -/
theorem including_both_roots_in_the_seven_would_follow_only_if_initial_status_in_either_order_were_sufficient_for_membership
    {V : Type}
    (greed pride : V)
    (beginning listed : V → Prop)
    (two : beginning greed ∧ beginning pride)
    (known : listed greed)
    (parity : ∀ x y, beginning x → beginning y → listed x → listed y) :
    listed pride := parity _ _ two.1 two.2 known

/-- I-II.84.4, ad 4. Gregory makes pride queen. The distinction rests on the nature of the organizing ends, which leaves room for the material role of wealth. -/
theorem the_universal_end_can_stand_above_the_list_while_one_specific_end_on_the_list_also_supplies_resources_for_execution
    {V : Type}
    (pride greed : V)
    (universalAim particularAim providesMeans listed : V → Prop)
    (scope : universalAim pride ∧ particularAim greed)
    (queen : ∀ v, universalAim v → ¬ listed v)
    (rank : ∀ v, particularAim v → listed v)
    (wealth : providesMeans greed) :
    (¬ listed pride ∧ listed greed ∧ providesMeans greed) ∧ pride ≠ greed := by
  have n := queen _ scope.1
  have g := rank _ scope.2
  exact ⟨⟨n,g,wealth⟩,fun eq => n (eq.symm ▸ g)⟩

/-- I-II.84.4, arg. 5. The objection gives a mistaken act and an illicit means chosen for the good of giving alms. The alleged counterexample concerns exhaustive causal explanation of every occurrence. -/
theorem a_fault_from_ignorance_or_a_good_further_intention_would_refute_an_exceptionless_list_if_it_lacked_every_capital_origin
    {A : Type}
    (mistake alms : A)
    (fault fromCapital goodFurtherEnd : A → Prop)
    (ignorance : fault mistake ∧ ¬ fromCapital mistake)
    (intention : goodFurtherEnd alms ∧ fault alms) :
    (goodFurtherEnd alms ∧ fault alms) ∧ ¬ (∀ a, fault a → fromCapital a) := ⟨intention,fun all => ignorance.2 (all _ ignorance.1)⟩

/-- I-II.84.4, ad 5. The reply first concedes that a frequent classification admits exceptions. Its second answer traces culpable ignorance through neglected instruction and applies the prohibition of doing evil for a good result. -/
theorem giving_alms_as_a_further_intention_cannot_justify_a_wrongful_means_and_negligent_ignorance_can_be_traced_to_the_difficulty_of_learning
    {A : Type}
    (choice : A)
    (aimsAtGood wrongMeans justified neglectsStudy avoidsBurden fromSloth : A → Prop)
    (plan : aimsAtGood choice ∧ wrongMeans choice)
    (norm : ∀ a, wrongMeans a → ¬ justified a)
    (omitted : neglectsStudy choice)
    (cost : ∀ a, neglectsStudy a → avoidsBurden a)
    (source : ∀ a, avoidsBurden a → fromSloth a) :
    (aimsAtGood choice ∧ ¬ justified choice ∧ fromSloth choice) ∧ ¬ (∀ a, aimsAtGood a → justified a) := by
  have n := norm _ plan.2
  exact ⟨⟨plan.1,n,source _ (cost _ omitted)⟩,fun all => n (all _ plan.1)⟩

/-- I-II.84.4, s. c.. Gregory’s seven transmitted names are represented in the model by seven distinct classificatory roles. The mapping uses Aquinas’s specification of Gregory’s sadness as sloth. -/
theorem each_of_the_seven_entries_in_the_gregorian_list_is_represented_once_under_the_articles_classification_by_motive
    (v : ChiefVice) :
    ∃! motive : Motive, byMotive motive = v := by
  refine ⟨motiveOf v,by cases v <;> rfl,?_⟩
  intro y hy
  rw [← hy]
  cases y <;> rfl

/-- I-II.84.4, co.. Four goods are sought directly: praise, nourishment, generation and possessions. The earlier threefold division supplies sloth, envy and anger from different reactions to a good experienced as unwelcome. -/
theorem the_direct_choices_of_acclaim_bodily_or_external_goods_and_the_three_responses_to_difficulty_yield_seven_different_explanatory_ends
    {A : Type}
    (caseAct : A)
    (own quiet retaliatory sloth envy anger : A → Prop)
    (division : own caseAct ∨ quiet caseAct ∨ retaliatory caseAct)
    (ownRule : ∀ a, own a → sloth a)
    (quietRule : ∀ a, quiet a → envy a)
    (angryRule : ∀ a, retaliatory a → anger a) :
    ((byMotive .acclaim = .vainglory ∧ byMotive .sustenance = .gluttony) ∧ (byMotive .propagation = .lust ∧ byMotive .possessions = .avarice)) ∧ (sloth caseAct ∨ envy caseAct ∨ anger caseAct) := by
  have r := Aquinas.MoralCapitalVices.sorrow_at_goods_can_take_three_different_directions own quiet retaliatory sloth envy anger caseAct division ownRule quietRule angryRule
  exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,r⟩

end Aquinas.TheSevenMotivesAndGregorysOrderingOfTheVices
