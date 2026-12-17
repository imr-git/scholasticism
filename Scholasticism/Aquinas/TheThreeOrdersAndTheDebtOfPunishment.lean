import Scholasticism.Aquinas.MoralPenalDebt
import Scholasticism.Aquinas.TheObstacleTheDepartureAndTheReturn

namespace Aquinas.TheThreeOrdersAndTheDebtOfPunishment

/-- I-II.87.1, arg. 1. The objection measures the effect from the project of the agent. The inference requires every proper effect to fall within that project. -/
theorem lack_of_intention_excludes_a_proper_effect_only_when_proper_effect_is_measured_from_the_agents_intention
    {E : Type}
    (debt : E)
    (proper intended : E → Prop)
    (outside : ¬ intended debt)
    (rule : ∀ e, proper e → intended e) :
    ¬ proper debt := fun h => outside (rule _ h)

/-- I-II.87.1, ad 1. Intention belongs to the particular good sought. Liability follows from a separate description of this act as a disorder. -/
theorem liability_can_follow_from_an_acts_disorder_even_when_the_agent_intends_neither_the_disorder_nor_its_penal_consequence
    {A : Type}
    (act : A)
    (disordered liable intendsDefect intendsDebt : A → Prop)
    (defect : disordered act)
    (norm : ∀ a, disordered a → liable a)
    (incidental : ¬ intendsDefect act ∧ ¬ intendsDebt act) :
    (liable act ∧ ¬ intendsDefect act ∧ ¬ intendsDebt act) ∧ ¬ (∀ a, liable a → intendsDebt a) := by
  have h := norm _ defect
  exact ⟨⟨h,incidental⟩,fun rule => incidental.2 (rule _ h)⟩

/-- I-II.87.1, arg. 2. The objector moves from the evil fault to the goodness of a just penalty. This concerns the just act that imposes the penalty. -/
theorem treating_the_just_penalty_as_a_good_rules_out_its_direct_production_as_a_good_by_the_moral_fault
    {E : Type}
    (fault judgment : E)
    (evil good : E → Prop)
    (producesAsGood : E → E → Prop)
    (wrong : evil fault)
    (order : good judgment)
    (contrary : ∀ x y, evil x → good y → ¬ producesAsGood x y) :
    ¬ producesAsGood fault judgment := contrary _ _ wrong order

/-- I-II.87.1, ad 2. Dionysius uses just exclusion from holy things to distinguish being rightly punished from deserving punishment. The fault disposes the subject to the subsequent judgment. -/
theorem the_just_imposition_and_the_liability_it_answers_can_have_distinct_causes_and_opposite_moral_predications
    {E : Type}
    (fault debt sentence : E)
    (good evil : E → Prop)
    (direct occasions : E → E → Prop)
    (liability : direct fault debt)
    (desert : evil debt)
    (administration : good sentence)
    (opposed : ∀ e, good e → ¬ evil e)
    (disposal : ∀ x y, direct x y → occasions x sentence) :
    (direct fault debt ∧ occasions fault sentence) ∧ debt ≠ sentence := by
  exact ⟨⟨liability,disposal _ _ liability⟩,fun eq => opposed _ administration (eq ▸ desert)⟩

/-- I-II.87.1, arg. 3. The Confessions describes unwilling study. The pupil’s own resistance is penal even though God uses the education for the pupil’s benefit. A further penalty does not follow from penal suffering alone. -/
theorem augustines_disordered_pupil_witnesses_a_penalty_in_the_disordered_mind_itself_before_any_further_judgment_is_considered
    {P : Type}
    (pupil : P)
    (resistsStudy disordered suffers goodReceived : P → Prop)
    (resistance : resistsStudy pupil)
    (disorder : ∀ p, resistsStudy p → disordered p)
    (inward : ∀ p, disordered p → suffers p)
    (education : goodReceived pupil) :
    (suffers pupil ∧ goodReceived pupil) ∧ ¬ (∀ p, suffers p → ¬ goodReceived p) := by
  have pain := inward _ (disorder _ resistance)
  exact ⟨⟨pain,education⟩,fun all => all _ pain education⟩

/-- I-II.87.1, ad 3. Remorse belongs to the violated order of reason. The same act also violates an order of law. Distinguishing these grounds removes the premise of the supposed regress. -/
theorem one_act_can_ground_distinct_penal_relations_without_either_penalty_having_to_cause_the_other
    {E : Type}
    (wrong remorse judgment : E)
    (grounds : E → E → Prop)
    (rational legal : E → Prop)
    (self : rational wrong)
    (law : legal wrong)
    (reasonOrder : ∀ w, rational w → grounds w remorse)
    (lawOrder : ∀ w, legal w → grounds w judgment)
    (independent : ¬ grounds remorse judgment) :
    (grounds wrong remorse ∧ grounds wrong judgment) ∧ ¬ (∀ w, grounds w remorse → grounds w judgment → grounds remorse judgment) := by
  have r := reasonOrder _ self
  have l := lawOrder _ law
  exact ⟨⟨r,l⟩,fun all => independent (all _ r l)⟩

/-- I-II.87.1, s. c.. Romans 2:9 speaks of distress for the one doing evil, and extends the scope to Jew and Greek. The argument concerns God’s judgment by deeds. -/
theorem pauls_judgment_on_the_worker_of_evil_and_his_denial_of_partiality_apply_the_same_rule_across_two_peoples
    {P : Type}
    (Jew Greek : P)
    (doesEvil distress : P → Prop)
    (first : doesEvil Jew)
    (second : doesEvil Greek)
    (verdict : ∀ p, doesEvil p → distress p) :
    (distress Jew ∧ distress Greek) ∧ ¬ (∀ p, doesEvil p → ¬ distress p) := by
  have j := verdict _ first
  exact ⟨⟨j,verdict _ second⟩,fun all => all _ first j⟩

/-- I-II.87.1, co.. Aquinas distinguishes rational, human and divine orders by their governing principles. Given violation of all three, there is a corresponding debt in each. The principle concerns the orders actually violated. -/
theorem the_three_orders_can_ground_distinct_debts_in_one_act_without_identifying_conscience_with_the_public_or_divine_judge
    {A R : Type}
    (act : A)
    (reason civil divine : R)
    (violates incurs : A → R → Prop)
    (internal : R → Prop)
    (disorders : violates act reason ∧ violates act civil ∧ violates act divine)
    (norm : ∀ a r, violates a r → incurs a r)
    (conscience : internal reason)
    (external : ¬ internal civil) :
    (incurs act reason ∧ incurs act civil ∧ incurs act divine) ∧ reason ≠ civil := by
  have h := Aquinas.MoralPenalDebt.a_violated_order_accounts_for_a_corresponding_debt violates incurs act reason civil divine disorders norm
  exact ⟨h,fun eq => external (eq ▸ conscience)⟩

end Aquinas.TheThreeOrdersAndTheDebtOfPunishment
