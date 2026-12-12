import Scholasticism.Aquinas.TheComparisonOfPracticalReasonsAndTheAcceptanceOfAMeans
import Scholasticism.Aquinas.BeingAndWill

namespace Aquinas.Prima

/-- ST I. 83.4, arg. 1 Thelesis, boulesis and choice. -/
theorem a_determinate_wish_for_an_impossible_object_is_not_a_choice_of_means_within_ones_power
    (Object : Type)
    (unattainable means : Object)
    (wished canDo chosen : Object → Prop)
    (wish : wished unattainable ∧ ¬ canDo unattainable)
    (action : chosen means)
    (possible : ∀ x, chosen x → canDo x)
    : (wished unattainable ∧ ¬ chosen unattainable) ∧ means ≠ unattainable ∧ ¬ (∀ x, wished x → chosen x) := by
  have n := fun h => wish.2 (possible _ h)
  exact ⟨⟨wish.1,n⟩,fun e => n (e ▸ action),fun all => n (all _ wish.1)⟩

/-- ST I. 83.4, arg. 2 The end and what leads to it. -/
theorem the_object_sought_for_its_own_sake_and_the_object_sought_as_a_means_distinguish_acts_before_distinguishing_powers
    (Act Object Power : Type)
    (wish choice : Act)
    (health treatment : Object)
    (will : Power)
    (objectOf : Act → Object)
    (belongs : Act → Power)
    (termini : objectOf wish = health ∧ objectOf choice = treatment)
    (contrast : health ≠ treatment)
    (oneSource : belongs wish = will ∧ belongs choice = will)
    : wish ≠ choice ∧ belongs wish = belongs choice ∧ ¬ (∀ a b, a ≠ b → belongs a ≠ belongs b) := by
  have d := fun e : wish = choice => contrast (termini.1.symm.trans ((congrArg objectOf e).trans termini.2))
  have s := oneSource.1.trans oneSource.2.symm
  exact ⟨d,s,fun all => all _ _ d s⟩

/-- ST I. 83.4, arg. 3 The proposed parallel with the intellects. -/
theorem an_active_and_a_receptive_intellectual_office_do_not_by_counting_alone_yield_two_appetitive_faculties
    (Cognitive Appetitive : Type)
    (agent receptive : Cognitive)
    (will : Appetitive)
    (counterpart : Cognitive → Appetitive)
    (division : agent ≠ receptive)
    (orderRule : counterpart agent = will ∧ counterpart receptive = will)
    : counterpart agent = counterpart receptive ∧ ¬ (∀ x y, counterpart x = counterpart y → x = y) := by
  have h := orderRule.1.trans orderRule.2.symm
  exact ⟨h,fun all => division (all _ _ h)⟩

/-- ST I. 83.4, s. c. The Christological context of John’s identity. -/
theorem the_assumed_rational_humanity_has_a_natural_will_distinct_from_the_divine_will_in_damascenes_argument
    (Nature Power : Type)
    (human divine : Nature)
    (belongs : Power → Nature → Prop)
    (intact : Nature → Prop)
    (humanity : intact human)
    (deity : intact divine)
    (naturalPower : ∀ n, intact n → (∃ w, belongs w n))
    (proper : ∀ w x y, belongs w x → belongs w y → x = y)
    (distinction : human ≠ divine)
    : (∃ h d, belongs h human ∧ belongs d divine ∧ h ≠ d) ∧ ¬ (∃ w, belongs w human ∧ belongs w divine) := by
  have two := Aquinas.BeingAndWill.the_two_natures_require_distinct_natural_wills human divine belongs intact humanity deity naturalPower proper distinction
  exact ⟨two,fun ⟨w,h,d⟩ => distinction (proper _ _ _ h d)⟩

/-- ST I. 83.4, co. Principle and conclusion, end and means. -/
theorem one_power_for_understanding_and_reasoning_supports_one_power_for_willing_and_choosing_given_the_proportion_of_their_acts
    (Act Stage : Type)
    (endAct meansAct : Act)
    (simple discursive : Stage)
    (cognitivePartner : Act → Stage)
    (cognitivePower : Stage → Stage)
    (appetitivePower : Act → Act)
    (proportion : Stage → Act)
    (firstOffice : cognitivePartner endAct = simple)
    (secondOffice : cognitivePartner meansAct = discursive)
    (offices : simple ≠ discursive)
    (unity : cognitivePower simple = cognitivePower discursive)
    (proportionate : ∀ a, appetitivePower a = proportion (cognitivePower (cognitivePartner a)))
    : endAct ≠ meansAct ∧ appetitivePower endAct = appetitivePower meansAct ∧ ¬ (∀ x y, appetitivePower x = appetitivePower y → x = y) := by
  have d := fun e : endAct = meansAct => offices (firstOffice.symm.trans ((congrArg cognitivePartner e).trans secondOffice))
  have s := willing_and_choosing_share_the_same_appetitive_power Act Stage endAct meansAct simple discursive cognitivePartner cognitivePower appetitivePower proportion firstOffice secondOffice unity proportionate
  exact ⟨d,s,fun all => d (all _ _ s)⟩

/-- ST I. 83.4, ad 1 An act directed to this object. -/
theorem a_directed_wish_has_a_determinate_object_while_employing_the_existing_power_to_will
    (Act Object Power : Type)
    (first second : Act)
    (health rest : Object)
    (will : Power)
    (objectOf : Act → Object)
    (powerOf : Act → Power)
    (wishes : objectOf first = health ∧ objectOf second = rest)
    (distinct : health ≠ rest)
    (acts : powerOf first = will ∧ powerOf second = will)
    : first ≠ second ∧ powerOf first = powerOf second ∧ ¬ (∀ a b, powerOf a = powerOf b → objectOf a = objectOf b) := by
  have diff := fun e : objectOf first = objectOf second => distinct (wishes.1.symm.trans (e.trans wishes.2))
  have s := acts.1.trans acts.2.symm
  exact ⟨fun e => diff (congrArg objectOf e),s,fun all => diff (all _ _ s)⟩

/-- ST I. 83.4, ad 2 How the earlier intellectual result is used. -/
theorem distinct_acts_of_will_can_have_a_single_power_just_as_a_principle_and_its_conclusion_are_known_by_one_intellect
    (Power Stage : Type)
    (reason understanding : Power)
    (principle conclusion : Stage)
    (office : Stage → Power)
    (appetiteFor : Power → Power)
    (start : office principle = understanding)
    (finish : office conclusion = reason)
    (continued : office principle = office conclusion)
    : reason = understanding ∧ appetiteFor reason = appetiteFor understanding := by
  have h := reasoning_starts_and_ends_in_the_power_of_understanding Power Stage reason understanding principle conclusion office start finish continued
  exact ⟨h,congrArg appetiteFor h⟩

/-- ST I. 83.4, ad 3 Why no further possible will is needed. -/
theorem the_intellects_presentation_of_an_object_can_move_the_will_without_duplicating_the_intellectual_pair_within_appetite
    (Power Object : Type)
    (active receptive will : Power)
    (good : Object)
    (makesIntelligible receives presents moves : Power → Object → Prop)
    (moverFor : Object → Power → Prop)
    (roles : makesIntelligible active good ∧ receives receptive good)
    (availability : ∀ p x, receives p x → presents p x)
    (object : ∀ p x, presents p x → moverFor x will)
    (response : ∀ x, moverFor x will → moves will x)
    (distinction : active ≠ receptive)
    : (presents receptive good ∧ moverFor good will ∧ moves will good) ∧ (∃ p q, p ≠ q ∧ makesIntelligible p good ∧ receives q good) := by
  have present := availability _ _ roles.2
  have endCause := object _ _ present
  exact ⟨⟨present,endCause,response _ endCause⟩,⟨active,receptive,distinction,roles⟩⟩

end Aquinas.Prima
