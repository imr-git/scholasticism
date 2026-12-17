import Scholasticism.Aquinas.MoralGoodWill

namespace Aquinas.WhyTheActIsWilledAndWhatItsIntentionMeasures

/-- I–II.19.7 co. and ad 2. An act, a new intention and a renewed willing are distinguished. What is added can ground the renewed choice without ever having been a reason for the former one. -/
theorem a_later_dedication_can_give_the_reason_for_a_renewed_willing_alone {Stage : Type}
    (original newAim renewal : Stage)
    (before givesReason : Stage → Stage → Prop)
    (sequence : before original newAim)
    (causalOrder : ∀ x y, givesReason x y → before x y)
    (asymmetric : ∀ x y, before x y → ¬ before y x)
    (renewed : givesReason newAim renewal) :
    ¬ givesReason newAim original ∧ givesReason newAim renewal ∧ original ≠ renewal := by
  have earlier := Aquinas.MoralGoodWill.later_intention_does_not_retroactively_inform before givesReason original newAim sequence causalOrder asymmetric
  exact ⟨earlier,renewed,fun eq => earlier (eq ▸ renewed)⟩

/-- I–II.19.7 arg. 1, co., ad 1. When fasting is chosen for God, the intended end explains the choice. A change of reason for fasting can change the morally relevant description while retaining the same exterior kind of work. -/
theorem a_causally_prior_end_enters_the_description_under_which_fasting_is_willed {Aspect Choice : Type}
    (devout vain : Choice)
    (fasting forGod forPraise : Choice → Prop)
    (description : Choice → Aspect)
    (work : fasting devout ∧ fasting vain)
    (grounds : forGod devout ∧ forPraise vain)
    (distinguish : ∀ a b, forGod a → forPraise b → description a ≠ description b) :
    (fasting devout ∧ fasting vain) ∧ description devout ≠ description vain ∧ ¬ (∀ a b, fasting a → fasting b → description a = description b) := by
  have d := distinguish _ _ grounds.1 grounds.2
  exact ⟨work,d,fun allFast => d (allFast _ _ work.1 work.2)⟩

/-- I–II.19.7 arg. 2–3 and replies. The almsgiver seeking praise and the thief proposing alms supply counterexamples in opposite directions. The integrity condition applies to what is willed and why. -/
theorem a_good_end_and_a_good_deed_can_each_occur_in_a_defective_choice {Choice : Type}
    (donor thief : Choice)
    (rightDeed rightAim rightWill : Choice → Prop)
    (praise : rightDeed donor ∧ ¬ rightAim donor)
    (alms : ¬ rightDeed thief ∧ rightAim thief)
    (integrity : ∀ c, rightWill c ↔ rightDeed c ∧ rightAim c) :
    (¬ rightWill donor ∧ ¬ rightWill thief) ∧ ¬ (∀ c, rightDeed c → rightWill c) ∧ ¬ (∀ c, rightAim c → rightWill c) := by
  have d : ¬ rightWill donor := fun h => praise.2 ((integrity _).1 h).2
  have t : ¬ rightWill thief := fun h => alms.1 ((integrity _).1 h).1
  exact ⟨⟨d,t⟩,fun allD => d (allD _ praise.1),fun allA => t (allA _ alms.2)⟩

/-- I–II.19.7 s.c. The authority as used by Aquinas concerns what God rewards. His theological premise is that whatever receives such reward contains good. In Confessions XIII.26 the gift and the fruit of giving it well are distinguished. -/
theorem reward_for_the_givers_intention_bears_on_the_goodness_of_the_willing {Deed End : Type}
    (gift : Deed)
    (motive : End)
    (rewardsOnAccountOf goodInRespectOf : Deed → End → Prop)
    (acknowledged : rewardsOnAccountOf gift motive)
    (theological : ∀ a e, rewardsOnAccountOf a e → goodInRespectOf a e) :
    ∃ e, rewardsOnAccountOf gift e ∧ goodInRespectOf gift e := by
  exact ⟨motive,acknowledged,theological _ _ acknowledged⟩

/-- I–II.19.8 co. Ten pounds cannot pay a hundred-pound price even when the buyer aims at obtaining the whole good. This leaves open the distinct value of the intended end. -/
theorem ten_pounds_do_not_meet_a_hundred_pound_price :
    (10 : Nat) < 100 ∧ ¬ (∃ change : Nat, 10 = 100 + change) := by
  constructor
  · decide
  · rintro ⟨change, eq⟩
    omega

/-- I–II.19.8 co. An exterior failure has two possible explanations. The journey instantiates an uncontrollable obstacle even when the chosen means is proportionate. No intrinsic deficiency of the intention is inferred. -/
theorem an_impeded_road_to_rome_limits_execution_even_with_a_fitting_means {Plan : Type}
    (route : Plan)
    (intends proportionate blocked arrives : Plan → Prop)
    (destination : intends route)
    (apt : proportionate route)
    (obstacle : blocked route)
    (prevents : ∀ r, blocked r → ¬ arrives r) :
    (intends route ∧ proportionate route ∧ ¬ arrives route) ∧ ¬ (∀ r, intends r → arrives r) := by
  have ex := Aquinas.MoralGoodWill.intended_magnitude_does_not_ensure_execution intends blocked arrives route destination obstacle prevents
  exact ⟨⟨destination,apt,prevents _ obstacle⟩,ex⟩

/-- I–II.19.8 arg. 2 and co. Formal participation of the means in the strong motive is compatible with weaker willingness for the means considered in itself. Intensity as intended object and intensity actually exercised need separate predicates. -/
theorem intense_desire_for_health_can_motivate_a_weaker_desire_to_take_the_medicine {Object : Type}
    (health medicine : Object)
    (strength : Object → Nat)
    (moves : Object → Object → Prop)
    (therapy : moves health medicine)
    (reluctance : strength medicine < strength health) :
    (moves health medicine ∧ strength medicine < strength health) ∧ ¬ (∀ a b, moves a b → strength a ≤ strength b) := by
  exact ⟨⟨therapy,reluctance⟩,fun law => (Nat.not_le_of_lt reluctance) (law _ _ therapy)⟩

/-- I–II.19.8 co. Consider an agent who aims at the exercise of an intensity which is not reached. Aquinas measures merit by actual intensity in this respect. The example distinguishes intending much merit from meriting that much. -/
theorem wanting_to_act_intensely_does_not_supply_the_intensity_that_measures_merit {Person : Type}
    (agent : Person)
    (intended exercised measureOfMerit : Person → Nat)
    (fallsShort : exercised agent < intended agent)
    (measure : ∀ a, measureOfMerit a = exercised a) :
    measureOfMerit agent < intended agent ∧ ¬ (∀ a, measureOfMerit a = intended a) := by
  rw [← measure agent] at fallsShort
  exact ⟨fallsShort,fun h => (Nat.ne_of_lt fallsShort) (h _)⟩

/-- I–II.19.8 arg. 1, s.c. and ad 1–3. The gloss on Matthew concerns the intention considered by God. A defective means can coexist with a good aim and a malicious aim can itself spoil a choice. Neither claim makes a good aim sufficient for a good complete act. -/
theorem the_intention_can_be_judged_even_when_the_good_it_aims_at_is_not_accomplished {Choice : Type}
    (illChosen malicious : Choice)
    (goodAim acceptableMeans goodWill aimConsidered : Choice → Prop)
    (caseOfMeans : goodAim illChosen ∧ ¬ acceptableMeans illChosen)
    (caseOfAim : ¬ goodAim malicious)
    (judges : ∀ c, goodAim c → aimConsidered c)
    (requiresBoth : ∀ c, goodWill c → acceptableMeans c ∧ goodAim c) :
    (aimConsidered illChosen ∧ ¬ goodWill illChosen) ∧ ¬ goodWill malicious ∧ ¬ (∀ c, goodAim c → goodWill c) := by
  have d : ¬ goodWill illChosen := fun h => caseOfMeans.2 (requiresBoth _ h).1
  exact ⟨⟨judges _ caseOfMeans.1,d⟩,fun h => caseOfAim (requiresBoth _ h).2,fun law => d (law _ caseOfMeans.1)⟩

end Aquinas.WhyTheActIsWilledAndWhatItsIntentionMeasures
