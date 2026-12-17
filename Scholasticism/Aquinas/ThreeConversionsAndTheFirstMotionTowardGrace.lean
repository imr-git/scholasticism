import Scholasticism.Aquinas.NaturalHappinessConfirmationAndTheFirstVision
import Scholasticism.Aquinas.AngelicEnd
import Scholasticism.Aquinas.MoralNeedForGrace

namespace Aquinas.Prima

/-- ST I. 62.2, arg. 1 What does turning to God mean?. -/
theorem the_objectors_argument_from_natural_love_reaches_glory_only_if_the_conversion_in_question_falls_under_natural_power
    (Kind : Type)
    (vision : Kind)
    (towardGod naturallyPossible needsElevation : Kind → Prop)
    (endInView : towardGod vision)
    (proposed : ∀ g, towardGod g → naturallyPossible g)
    (sufficient : ∀ g, naturallyPossible g → ¬ needsElevation g)
    : naturallyPossible vision ∧ ¬ needsElevation vision := by
  have n := proposed _ endInView
  exact ⟨n,sufficient _ n⟩

/-- ST I. 62.2, arg. 2 The inference from an unimpeded will. -/
theorem the_absence_of_an_opposing_tendency_excludes_a_need_for_help_only_under_the_objectors_account_of_difficulty
    (Person : Type)
    (angel : Person)
    (needsHelp difficult opposed : Person → Prop)
    (ease : ¬ opposed angel)
    (rule : ∀ x, needsHelp x → difficult x)
    (proposed : ∀ x, difficult x → opposed x)
    : ¬ difficult angel ∧ ¬ needsHelp angel := by
  have n : ¬ difficult angel := fun d => ease (proposed _ d)
  exact ⟨n,fun h => n (rule _ h)⟩

/-- ST I. 62.2, arg. 3 The regress in the appeal to Zechariah. -/
theorem a_required_prior_preparation_of_the_same_kind_at_every_stage_excludes_any_first_stage_of_preparation
    (Kind : Type)
    (prepares : Kind → Prop)
    (earlier : Kind → Kind → Prop)
    (repeatRule : ∀ t, prepares t → (∃ s, prepares s ∧ earlier s t))
    : ¬ (∃ t, prepares t ∧ (∀ s, prepares s → ¬ earlier s t)) := by
  rintro ⟨t,p,first⟩
  obtain ⟨s,q,lt⟩ := repeatRule _ p
  exact first _ q lt

/-- ST I. 62.2, s. c. The gift in Romans 6. -/
theorem if_an_unaided_turning_would_suffice_for_unaided_attainment_the_gratuity_of_eternal_life_excludes_the_unaided_turning
    (Person : Type)
    (angel : Person)
    (unaidedTurn unaidedLife gift : Person → Prop)
    (scripture : gift angel)
    (gratuity : ∀ x, gift x → ¬ unaidedLife x)
    (sufficient : ∀ x, unaidedTurn x → unaidedLife x)
    : ¬ unaidedLife angel ∧ ¬ unaidedTurn angel := by
  have g := gratuity _ scripture
  exact ⟨g,fun t => g (sufficient _ t)⟩

/-- ST I. 62.2, co. Fire acting in nutrition. -/
theorem the_instrumental_activity_of_fire_can_contribute_to_living_flesh_beyond_what_heating_can_produce_by_its_own_principle
    (Kind : Type)
    (warmth flesh : Kind)
    (naturalToFire reachedUnderSoul : Kind → Prop)
    (heat : naturalToFire warmth)
    (living : reachedUnderSoul flesh)
    (limit : ¬ naturalToFire flesh)
    : warmth ≠ flesh ∧ (∃ g, reachedUnderSoul g ∧ ¬ naturalToFire g) := by
  exact ⟨fun e => limit (e ▸ heat),flesh,living,limit⟩

/-- ST I. 62.2, co. Natural proportion and the source of the higher motion. -/
theorem conversion_toward_essential_vision_requires_an_elevating_agent_even_where_the_turning_will_is_genuinely_active
    (Person : Type)
    (angel : Person)
    (turns capable helped voluntary : Person → Prop)
    (turning : turns angel)
    (motion : ∀ x, turns x → capable x ∨ helped x)
    (proportion : ¬ capable angel)
    (consent : ∀ x, turns x → voluntary x)
    : (voluntary angel ∧ helped angel) ∧ ¬ (∀ x, turns x → capable x) := by
  have g := conversion_to_glory_requires_grace Person angel turns capable helped motion proportion turning
  exact ⟨⟨consent _ turning,g⟩,fun f => proportion (f _ turning)⟩

/-- ST I. 62.2, ad 1 The same God as principle and as beatifying object. -/
theorem two_goods_from_one_divine_source_do_not_put_the_vision_of_that_source_within_the_angels_natural_power
    (Person Kind : Type)
    (god angel : Person)
    (being vision : Kind)
    (supplies withinNature : Person → Kind → Prop)
    (natural supernatural : Kind → Prop)
    (lovesPrinciple : Person → Person → Prop)
    (gifts : supplies god being ∧ supplies god vision)
    (difference : natural being ∧ supernatural vision)
    (excess : ∀ x g, supernatural g → ¬ withinNature x g)
    (principle : ∀ x, supplies god being → lovesPrinciple x god)
    : (lovesPrinciple angel god ∧ supplies god vision) ∧ ¬ withinNature angel vision := by
  have h := the_source_of_all_natural_goods_and_the_giver_of_supernatural_beatitude_can_be_one_while_natural_power_is_insufficient_for_the_second_good Person Kind god angel being vision supplies withinNature natural supernatural gifts difference excess
  exact ⟨⟨principle _ h.1.1,h.1.2⟩,h.2.1⟩

/-- ST I. 62.2, ad 2 Two sources of difficulty. -/
theorem an_angel_and_a_human_can_require_help_for_the_same_supernatural_end_although_only_one_has_the_added_impediment
    (Person : Type)
    (angel human : Person)
    (aboveNature impeded aidedReach difficult : Person → Prop)
    (ends : aboveNature angel ∧ aboveNature human)
    (obstacles : ¬ impeded angel ∧ impeded human)
    (help : aidedReach angel ∧ aidedReach human)
    (higher : ∀ x, aboveNature x → aidedReach x → difficult x)
    : (difficult angel ∧ difficult human) ∧ ¬ (∀ x, difficult x → impeded x) := by
  have a := higher _ ends.1 help.1
  exact ⟨⟨a,higher _ ends.2 help.2⟩,fun f => obstacles.1 (f _ a)⟩

/-- ST I. 62.2, ad 3 The three conversions. -/
theorem preparation_can_be_divinely_moved_before_habitual_grace_while_merit_and_fruition_have_distinct_graced_principles
    (Kind : Type)
    (first merit fruition : Kind)
    (prepares turns moved meritorious enjoys habitual perfected : Kind → Prop)
    (prep : prepares first ∧ ¬ habitual first)
    (returnToGod : ∀ x, prepares x → turns x)
    (firstMover : ∀ x, turns x → moved x)
    (reward : meritorious merit)
    (fruit : enjoys fruition)
    (ruleMerit : ∀ x, meritorious x → habitual x)
    (ruleJoy : ∀ x, enjoys x → perfected x)
    : (moved first ∧ ¬ habitual first) ∧ (habitual merit ∧ perfected fruition) ∧ ¬ (∀ x, prepares x → habitual x) := by
  have g := Aquinas.MoralNeedForGrace.preparation_for_grace_itself_requires_divine_motion prepares turns moved first prep.1 returnToGod firstMover
  exact ⟨⟨g,prep.2⟩,⟨ruleMerit _ reward,ruleJoy _ fruit⟩,fun f => prep.2 (f _ prep.1)⟩

end Aquinas.Prima
