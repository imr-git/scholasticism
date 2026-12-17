import Scholasticism.Aquinas.TheActTheLimpAndTheMotivePower

namespace Aquinas.TheClosedWindowAndTheWithdrawalOfLight

/-- I-II.79.3, arg. 1. Augustine’s third of the Eighty-Three Questions argues from the fault of intentionally making another person worse and divine wisdom. The objection takes every instance of hardening in that sense. -/
theorem augustines_exclusion_of_divine_authorship_of_moral_deterioration_reaches_hardening_when_hardening_is_taken_as_the_wrong_of_the_agent
    {E : Type}
    (hardening : E)
    (worsens authored : E → Prop)
    (moralReading : worsens hardening)
    (augustine : ∀ e, worsens e → ¬ authored e) :
    ¬ authored hardening := augustine _ moralReading

/-- I-II.79.3, ad 1. Aquinas distinguishes the culpable condition a person brings about from the deprivation subsequently incurred under judgment. -/
theorem the_withdrawal_incurred_after_a_prior_fault_is_a_penalty_without_being_the_origin_of_the_persons_moral_deterioration
    {E : Type}
    (fault withholding : E)
    (prior : E → E → Prop)
    (morallyWorsens penalty originOfCorruption : E → Prop)
    (order : prior fault withholding)
    (source : morallyWorsens fault)
    (judgment : penalty withholding)
    (origin : ∀ x, originOfCorruption x → ¬ (∃ y, morallyWorsens y ∧ prior y x)) :
    (penalty withholding ∧ ¬ originOfCorruption withholding) ∧ ¬ (∀ x, penalty x → originOfCorruption x) := by
  have n := fun h => origin withholding h ⟨fault,source,order⟩
  exact ⟨⟨judgment,n⟩,fun all => n (all _ judgment)⟩

/-- I-II.79.3, arg. 2. The objection applies the distinction associated with Fulgentius to Sirach 3. The judgment has the heart’s iniquity as its object. -/
theorem the_warning_to_the_hardened_heart_in_sirach_can_yield_non_authorship_of_the_fault_that_is_punished
    {E : Type}
    (resistance : E)
    (punished culpable authored : E → Prop)
    (sirach : punished resistance)
    (scope : culpable resistance)
    (fulgentius : ∀ e, punished e → culpable e → ¬ authored e) :
    punished resistance ∧ ¬ authored resistance := ⟨sirach,fulgentius _ sirach scope⟩

/-- I-II.79.3, ad 2. Aquinas confines the objection to hardening as fault. Fulgentius names prior iniquity and the following severity of the judge in his source passage. -/
theorem fulgentiuss_exclusion_of_authorship_of_the_punished_iniquity_does_not_exclude_authorship_of_the_just_judgment
    {E : Type}
    (sentence resistance : E)
    (judgeOrdains culpable penalty : E → Prop)
    (judgment : judgeOrdains sentence)
    (penal : penalty sentence)
    (iniquity : culpable resistance)
    (fulgentius : ∀ e, culpable e → ¬ judgeOrdains e) :
    (judgeOrdains sentence ∧ ¬ judgeOrdains resistance) ∧ sentence ≠ resistance := by
  have l := Lombard.the_penalty_of_death_does_not_make_its_judge_author_of_the_deserving_fault sentence resistance judgeOrdains culpable penalty judgment penal iniquity fulgentius
  exact ⟨⟨l.1.1,l.2.2⟩,l.2.1⟩

/-- I-II.79.3, arg. 3. The objection juxtaposes Wisdom 2:21 and 2 Corinthians 4:4. It excludes divine causation by assuming that contrary agents could not have any causal relation to the same outcome. -/
theorem attributing_blindness_to_the_agents_malice_and_to_the_adversary_rules_out_divine_judgment_only_under_an_exclusive_causal_description
    {C E : Type}
    (human adversary god : C)
    (blindness : E)
    (causes : C → E → Prop)
    (contrary : C → C → Prop)
    (wisdom : causes human blindness)
    (paul : causes adversary blindness)
    (opposition : contrary human god ∧ contrary adversary god)
    (exclusion : ∀ x y z, contrary x y → causes x z → ¬ causes y z) :
    (causes human blindness ∧ causes adversary blindness) ∧ ¬ causes god blindness := ⟨⟨wisdom,paul⟩,exclusion _ _ _ opposition.1 wisdom⟩

/-- I-II.79.3, ad 3. Aquinas distinguishes the agent who incurs the penalty by personal malice and the adversary who induces the fault, leaving the judgment itself a further causal respect. -/
theorem inducement_to_fault_and_the_desert_of_a_penalty_supply_two_steps_in_the_attribution_of_blinding_to_the_adversary
    {C E : Type}
    (adversary : C)
    (malice blindness : E)
    (induces : C → E → Prop)
    (penalFor : E → E → Prop)
    (mediated : C → E → Prop)
    (temptation : induces adversary malice)
    (desert : penalFor blindness malice)
    (chain : ∀ c e p, induces c e → penalFor p e → mediated c p) :
    (∃ e, induces adversary e ∧ penalFor blindness e) ∧ mediated adversary blindness := ⟨⟨malice,temptation,desert⟩,chain _ _ _ temptation desert⟩

/-- I-II.79.3, s. c.. Isaiah 6:10 issues a charge and Romans 9:17–18 sets Pharaoh in the argument about hardening. The text has not yet specified the distinction between aversion and judicial deprivation. -/
theorem the_prophetic_charge_to_make_blind_and_pauls_contrast_of_mercy_and_hardening_require_some_attribution_without_yet_specifying_its_respect
    {P : Type}
    (pharaoh : P)
    (citedForHardening attributedHardening : P → Prop)
    (aspect : P → Prop)
    (pharaohCase : citedForHardening pharaoh)
    (paulineRule : ∀ p, citedForHardening p → attributedHardening p) :
    (∃ p, attributedHardening p) ∧ ((∀ p, attributedHardening p → aspect p) → aspect pharaoh) := by
  have a := paulineRule _ pharaohCase
  exact ⟨⟨pharaoh,a⟩,fun scope => scope _ a⟩

/-- I-II.79.3, co.. Aquinas applies John 1:9 by analogy. In the dark house the obstacle blocks a naturally illuminating cause. The theological case adds voluntary judgment to the agent’s obstacle, while attributing adhesion to evil to the agent. -/
theorem the_person_who_closes_a_window_and_the_sun_acting_by_nature_differ_from_an_agent_who_withholds_light_by_judgment
    {A C : Type}
    (caseAct : A)
    (human god sun : C)
    (clings withheld : A → Prop)
    (causeOfAversion causeOfWithdrawal : A → C → Prop)
    (byJudgment : C → Prop)
    (adhesion : clings caseAct)
    (withdrawal : withheld caseAct)
    (source : ∀ x, clings x → causeOfAversion x human)
    (judgment : ∀ x, withheld x → causeOfWithdrawal x god)
    (contrast : byJudgment god ∧ ¬ byJudgment sun) :
    (causeOfAversion caseAct human ∧ causeOfWithdrawal caseAct god) ∧ (god ≠ sun ∧ ¬ (∀ c, causeOfWithdrawal caseAct c → ¬ byJudgment c)) := by
  have a := Aquinas.MoralDivineCausality.hardening_has_an_active_and_a_privative_aspect clings withheld causeOfAversion causeOfWithdrawal caseAct human god adhesion withdrawal source judgment
  exact ⟨a,fun e => contrast.2 (e ▸ contrast.1),fun all => all _ a.2 contrast.1⟩

end Aquinas.TheClosedWindowAndTheWithdrawalOfLight
