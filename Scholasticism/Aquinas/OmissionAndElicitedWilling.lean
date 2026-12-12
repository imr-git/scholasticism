import Scholasticism.Aquinas.OriginsOfVoluntaryMotion

namespace Aquinas.OmissionAndElicitedWilling

/-- I–II.6.3 arg. 1, co. and ad 1. Causal dependence of this wreck, ability and office together establish indirect attribution. -/
theorem a_failure_to_steer_can_be_attributed_without_a_positive_act_of_steering {Event Person : Type}
    (pilot : Person)
    (wreck : Event)
    (canPrevent duty throughOmission liable : Person → Event → Prop)
    (steers : Person → Prop)
    (able : canPrevent pilot wreck)
    (appointed : duty pilot wreck)
    (cause : throughOmission pilot wreck)
    (idle : ¬ steers pilot)
    (attribution : ∀ p e, canPrevent p e → duty p e → throughOmission p e → liable p e) :
    liable pilot wreck ∧ ¬ (∀ p e, liable p e → steers p) := by
  obtain ⟨answerable, suspended⟩ := Aquinas.MoralVoluntary.omission_imputable_without_positive_act canPrevent duty throughOmission liable steers pilot wreck able appointed cause idle attribution
  exact ⟨answerable, fun positive => suspended (positive pilot wreck answerable)⟩

/-- I–II.6.3 co. A capable bystander and an incapacitated officer can both be absent at a wreck without meeting the two conditions. -/
theorem inability_and_absence_of_office_each_defeat_attribution_through_negligence {Person : Type}
    (bystander officer : Person)
    (able entrusted neglect : Person → Prop)
    (necessary : ∀ p, neglect p → able p ∧ entrusted p)
    (available : able bystander)
    (outsider : ¬ entrusted bystander)
    (commission : entrusted officer)
    (incapacity : ¬ able officer) :
    (able bystander ∧ ¬ neglect bystander) ∧ (entrusted officer ∧ ¬ neglect officer) := by
  exact ⟨⟨available, fun h => outsider (necessary bystander h).2⟩,
    commission, fun h => incapacity (necessary officer h).1⟩

/-- Three attitudes to reading in I–II.6.3 ad 2. -/
inductive Attitude where
  | willsToRead
  | willsToRefrain
  | suspends
  deriving DecidableEq

/-- I–II.6.3 arg. 2 and ad 2. Nolo legere affirms the contrary volition. Negating the first volition also admits suspension. -/
theorem a_positive_refusal_and_a_suspension_are_two_ways_of_not_willing_to_read :
    Attitude.willsToRefrain ≠ Attitude.willsToRead ∧ Attitude.suspends ≠ Attitude.willsToRead ∧ Attitude.suspends ≠ Attitude.willsToRefrain := by
  decide

/-- I–II.6.3 s.c. An available omission can be within the agent’s control in the same sense as an available positive exercise. -/
theorem control_over_willing_and_refraining_extends_to_the_omitted_exercise {Course : Type}
    (perform abstain will suspend : Course)
    (controlled voluntary : Course → Prop)
    (outward : controlled perform ∧ controlled abstain)
    (inward : controlled will ∧ controlled suspend)
    (criterion : ∀ c, controlled c → voluntary c) :
    (voluntary perform ∧ voluntary abstain) ∧ (voluntary will ∧ voluntary suspend) := by
  exact ⟨⟨criterion _ outward.1, criterion _ outward.2⟩, criterion _ inward.1, criterion _ inward.2⟩

/-- I–II.6.3 arg. 3 and ad 3. The occasion to attend need not contain an actual exercise of attention. -/
theorem the_opportunity_for_consideration_can_make_inattention_itself_imputable {Time : Type}
    (occasion : Time)
    (due possible attending attributable : Time → Prop)
    (timely : due occasion)
    (power : possible occasion)
    (omission : ¬ attending occasion)
    (ruleOmit : ∀ t, due t → possible t → ¬ attending t → attributable t) :
    attributable occasion ∧ ¬ (∀ t, attributable t → attending t) := by
  have h := ruleOmit occasion timely power omission
  exact ⟨h, fun all => omission (all occasion h)⟩

/-- I–II.6.4 co. and I–II.6.5 ad 1. One can will to walk while the bodily execution of that command is prevented. -/
theorem restraint_of_an_executive_power_can_leave_the_elicited_command_intact {Act : Type}
    (willing walking : Act)
    (elicited inclined forced blocked executes : Act → Prop)
    (commands : Act → Act → Prop)
    (will : elicited willing)
    (command : commands willing walking)
    (restraint : blocked walking)
    (impediment : ∀ x, blocked x → ¬ executes x)
    (source : ∀ x, elicited x → inclined x)
    (violence : ∀ x, forced x → ¬ inclined x) :
    commands willing walking ∧ ¬ forced willing ∧ ¬ executes walking := by
  exact ⟨command, Aquinas.MoralVoluntary.elicited_willing_excludes_coercion elicited inclined forced willing source violence will, impediment walking restraint⟩

/-- I–II.6.4 arg. 1 and ad 1. Proverbs supplies divine motion. Aquinas’s account of an elicited act supplies the exclusion of force. -/
theorem the_turning_of_the_kings_heart_can_move_the_will_without_coercing_its_act {Act : Type}
    (turn : Act)
    (movedByGod elicited inclined forced : Act → Prop)
    (proverb : movedByGod turn)
    (willing : elicited turn)
    (source : ∀ x, elicited x → inclined x)
    (violence : ∀ x, forced x → ¬ inclined x) :
    movedByGod turn ∧ ¬ (∀ x, movedByGod x → forced x) := by
  have noForce := Aquinas.MoralVoluntary.elicited_willing_excludes_coercion elicited inclined forced turn source violence willing
  exact ⟨proverb, fun all => noForce (all turn proverb)⟩

/-- I–II.6.4 arg. 2 and ad 2. Natural aptitude for a received form supplies a counterinstance to the major premise. -/
theorem passive_reception_of_a_fitting_change_defeats_the_general_rule_from_passivity_to_force {Change : Type}
    (change : Change)
    (received fits forced : Change → Prop)
    (patient : received change)
    (apt : fits change)
    (contrary : ∀ c, forced c → ¬ fits c) :
    received change ∧ ¬ forced change ∧ ¬ (∀ c, received c → forced c) := by
  have free : ¬ forced change := fun h => contrary change h apt
  exact ⟨patient, free, fun all => free (all change patient)⟩

/-- I–II.6.4 arg. 3 and ad 3. Passion or a corrupt habit makes the object appear suitable while its objective disorder remains. -/
theorem an_apparent_good_can_explain_a_willing_opposed_to_rational_nature {Good : Type}
    (object : Good)
    (passion habit appearsGood rationallyFitting pursued : Good → Prop)
    (condition : passion object ∨ habit object)
    (passionate : ∀ g, passion g → appearsGood g)
    (habitual : ∀ g, habit g → appearsGood g)
    (choice : pursued object)
    (disorder : ¬ rationallyFitting object) :
    (appearsGood object ∧ pursued object) ∧ ¬ rationallyFitting object ∧ ¬ (∀ g, appearsGood g → rationallyFitting g) := by
  have seeming := condition.elim (passionate object) (habitual object)
  exact ⟨⟨seeming, choice⟩, disorder, fun all => disorder (all object seeming)⟩

/-- I–II.6.4 s.c. The premise on necessity is restricted to the necessity relevant to compulsion. -/
theorem augustines_exclusion_of_necessity_blocks_the_inference_to_compulsion {Act : Type}
    (willed forced necessary : Act → Prop)
    (augustine : ∀ a, willed a → ¬ necessary a)
    (constraint : ∀ a, forced a → necessary a) :
    ∀ a, willed a → ¬ forced a := by
  exact fun a w f => augustine a w (constraint a f)

/-- I–II.6.3 arg. 1. The objection is valid under its restriction of dependence to direct production. -/
theorem a_direct_production_rule_would_exclude_every_omission_without_positive_willing {Act : Type}
    (a : Act)
    (voluntary fromWill positive : Act → Prop)
    (definitionV : ∀ x, voluntary x → fromWill x)
    (onlyDirect : ∀ x, fromWill x → positive x)
    (idle : ¬ positive a) :
    ¬ voluntary a := by
  exact fun v => idle (onlyDirect a (definitionV a v))

/-- I–II.6.4 arg. 3. The inference turns on which nature a movement opposes. -/
theorem the_objection_from_sin_needs_objective_disorder_to_imply_opposition_to_the_will {Act : Type}
    (sinful : Act)
    (againstRational againstInclination forced : Act → Prop)
    (disordered : againstRational sinful)
    (transfer : ∀ a, againstRational a → againstInclination a)
    (violence : ∀ a, againstInclination a → forced a) :
    forced sinful := by
  exact violence sinful (transfer sinful disordered)

end Aquinas.OmissionAndElicitedWilling
