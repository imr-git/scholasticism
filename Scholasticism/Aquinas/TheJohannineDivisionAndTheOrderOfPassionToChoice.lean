import Scholasticism.Aquinas.WeaknessCainAndTheTwoDirectionsOfLove

namespace Aquinas.TheJohannineDivisionAndTheOrderOfPassionToChoice

/-- I-II.77.5, arg. 1. The objection compares 1 Timothy 6:10 and the Johannine third member. Its conclusion depends on restricting the sense of cupiditas throughout. -/
theorem taking_cupiditas_as_the_only_root_would_exclude_pride_if_cupiditas_were_in_every_case_confined_to_possessions
    {P : Type}
    (pride : P)
    (desireForPossessions root : P → Prop)
    (strictSense : ∀ p, root p → desireForPossessions p)
    (difference : ¬ desireForPossessions pride) :
    ¬ root pride := fun h => difference (strictSense _ h)

/-- I-II.77.5, ad 1. Taking cupiditas generally for appetite for any good includes the object of pride. Aquinas refers the special sense of avarice as root forward to question 84. -/
theorem desire_for_excellence_can_be_cupiditas_in_the_general_sense_while_remembering_that_avarice_is_a_particular_vice
    {P : Type}
    (pride : P)
    (seeksGood generalCupidity avarice : P → Prop)
    (ambition : seeksGood pride ∧ ¬ avarice pride)
    (general : ∀ p, seeksGood p → generalCupidity p) :
    (generalCupidity pride ∧ ¬ avarice pride) ∧ ¬ (∀ p, generalCupidity p → avarice p) := by
  have c := general _ ambition.1
  exact ⟨⟨c,ambition.2⟩,fun all => ambition.2 (all _ c)⟩

/-- I-II.77.5, arg. 2. The second elder is again the addressee at Daniel 13:56. The objection appeals to visible beauty stirring bodily desire. -/
theorem the_visual_occasion_of_the_elders_disordered_desire_would_collapse_the_two_classes_only_if_the_sense_that_arouses_desire_defined_its_object
    {P : Type}
    (elder : P)
    (seesBeauty flesh classifiedEyes : P → Prop)
    (scene : seesBeauty elder ∧ flesh elder)
    (criterion : ∀ p, seesBeauty p → classifiedEyes p) :
    ∃ p, flesh p ∧ classifiedEyes p := ⟨elder,scene.2,criterion _ scene.1⟩

/-- I-II.77.5, ad 2. The sensory occasion does not fix the formal object. Aquinas distinguishes the apprehension that is itself sought from bodily pleasure such as touch. -/
theorem seeing_a_beautiful_object_can_arouse_bodily_desire_while_the_pleasure_sought_remains_different_from_the_act_of_looking
    {A : Type}
    (bodily curious : A)
    (occasionedBySight seeksApprehension seeksTouch eyes : A → Prop)
    (bodilyCase : occasionedBySight bodily ∧ seeksTouch bodily ∧ ¬ seeksApprehension bodily)
    (curiousCase : occasionedBySight curious ∧ seeksApprehension curious)
    (definitionEyes : ∀ a, eyes a ↔ seeksApprehension a) :
    ((seeksTouch bodily ∧ ¬ eyes bodily) ∧ eyes curious) ∧ ¬ (∀ a, occasionedBySight a → eyes a) := by
  have n := fun e => bodilyCase.2.2 ((definitionEyes bodily).mp e)
  exact ⟨⟨⟨bodilyCase.2.1,n⟩,(definitionEyes _).mpr curiousCase.2⟩,fun all => n (all _ bodilyCase.1)⟩

/-- I-II.77.5, arg. 3. The objection expects a parallel enumeration for each sense through which pleasure can arise. -/
theorem classifying_every_sensory_pleasure_by_its_own_input_would_require_a_separate_head_for_hearing
    {S : Type}
    (hearing : S)
    (affordsPleasure ownClass : S → Prop)
    (audible : affordsPleasure hearing)
    (division : ∀ s, affordsPleasure s → ownClass s) :
    ownClass hearing := division _ audible

/-- I-II.77.5, ad 3. The reply accounts for the transferred expression by the special scope of sight in cognition. Augustine uses the name of seeing for things learned through the other senses. -/
theorem the_use_of_seeing_for_knowledge_obtained_through_hearing_does_not_turn_hearing_into_literal_sight
    {S : Type}
    (hearing sight : S)
    (apprehends calledSeeing : S → Prop)
    (heard : apprehends hearing)
    (extension : ∀ s, apprehends s → calledSeeing s)
    (different : hearing ≠ sight) :
    (calledSeeing hearing ∧ hearing ≠ sight) ∧ ¬ (∀ s, calledSeeing s → s = sight) := by
  have c := extension _ heard
  exact ⟨⟨c,different⟩,fun all => different (all _ c)⟩

/-- I-II.77.5, arg. 4. The objection supposes avoidance can enter the classification only by an independent listing. -/
theorem a_division_listing_only_pursued_goods_would_omit_fear_if_every_motive_required_a_separate_immediate_entry
    {M : Type}
    (fear : M)
    (averts pursues listed : M → Prop)
    (flight : averts fear ∧ ¬ pursues fear)
    (restriction : ∀ m, listed m → pursues m) :
    averts fear ∧ ¬ listed fear := ⟨flight.1,fun h => flight.2 (restriction _ h)⟩

/-- I-II.77.5, ad 4. The reply uses the object of fear as the privation of a loved good. Enumeration of the antecedent appetites can therefore include the derivative aversions. -/
theorem flight_from_a_threat_can_come_under_a_division_of_pursued_goods_through_the_good_whose_loss_is_feared
    {M G : Type}
    (fear : M)
    (good : G)
    (fearsLossOf : M → G → Prop)
    (includedGood : G → Prop)
    (accountedFor : M → Prop)
    (objectOfFear : fearsLossOf fear good)
    (classified : includedGood good)
    (reduction : ∀ m g, fearsLossOf m g → includedGood g → accountedFor m) :
    (∃ g, fearsLossOf fear g ∧ includedGood g) ∧ accountedFor fear := ⟨⟨good,objectOfFear,classified⟩,reduction _ _ objectOfFear classified⟩

/-- I-II.77.5, s. c.. First John 2:16 lists the three forms. First John 5:19 supplies the claim about the world being in evil. Aquinas applies these under a moral sense of world. -/
theorem the_two_johannine_passages_supply_different_premises_for_the_threefold_classification_of_disordered_worldliness
    {A : Type}
    (fault worldly flesh eyes pride : A → Prop)
    (scope : ∀ a, fault a → worldly a)
    (three : ∀ a, worldly a → flesh a ∨ eyes a ∨ pride a) :
    ∀ a, fault a → flesh a ∨ eyes a ∨ pride a := fun a f => three a (scope a f)

/-- I-II.77.5, co.. Bodily preservation, delight in apprehension, and disordered excellence yield the three classes. An alternative reading concerns desire for the possessions presented to sight. -/
theorem the_threefold_division_of_arduous_and_unqualified_goods_admits_two_readings_of_what_the_eyes_desire
    {A : Type}
    (act curious acquisitive : A)
    (bodily imagined arduous flesh eyes pride seeksKnowing seeksThings : A → Prop)
    (objectClass : bodily act ∨ imagined act ∨ arduous act)
    (natural : ∀ a, bodily a → flesh a)
    (sensible : ∀ a, imagined a → eyes a)
    (excellence : ∀ a, arduous a → pride a)
    (readings : seeksKnowing curious ∧ seeksThings acquisitive)
    (curiosity : ∀ a, seeksKnowing a → eyes a)
    (acquisition : ∀ a, seeksThings a → eyes a) :
    (flesh act ∨ eyes act ∨ pride act) ∧ (eyes curious ∧ eyes acquisitive) := by
  have t := Aquinas.MoralWeakness.the_threefold_division_follows_the_good_sought bodily imagined arduous flesh eyes pride act objectClass natural sensible excellence
  exact ⟨t,curiosity _ readings.1,acquisition _ readings.2⟩

/-- I-II.77.6, arg. 1. The objection transfers increase in a per se physical effect to increase in moral gravity. -/
theorem the_heat_analogy_yields_increased_gravity_only_if_blaming_an_act_scales_as_a_direct_effect_of_impulse
    {A : Type}
    (weaker stronger : A)
    (impulse gravity : A → Nat)
    (intensity : impulse weaker < impulse stronger)
    (scaling : ∀ x y, impulse x < impulse y → gravity x < gravity y) :
    gravity weaker < gravity stronger := scaling _ _ intensity

/-- I-II.77.6, ad 1. The reply locates passion’s immediate causality in turning toward an object, and principal assessment of gravity in the aversion that follows incidentally. -/
theorem greater_pull_toward_the_desired_object_can_coexist_with_less_fully_voluntary_aversion_from_the_last_end
    {A : Type}
    (weaker stronger : A)
    (impulse gravity : A → Nat)
    (increased : impulse weaker < impulse stronger)
    (lessFree : gravity stronger < gravity weaker) :
    (impulse weaker < impulse stronger ∧ gravity stronger < gravity weaker) ∧ ¬ (∀ x y, impulse x < impulse y → gravity x < gravity y) := ⟨⟨increased,lessFree⟩,fun all => Nat.lt_asymm lessFree (all _ _ increased)⟩

/-- I-II.77.6, arg. 2. The objector assumes a parallel from greater merit in an act of mercy to greater fault in an act incited by passion. -/
theorem the_example_of_helping_the_poor_from_mercy_bears_on_wrong_passion_only_if_good_and_bad_passions_stand_in_the_same_order_to_choice
    {P : Type}
    (mercy disordered : P)
    (increasesPraise increasesBlame analogous : P → Prop)
    (merciful : increasesPraise mercy)
    (transfer : ∀ p q, increasesPraise p → analogous q → increasesBlame q)
    (assumption : analogous disordered) :
    increasesBlame disordered := transfer _ _ merciful assumption

/-- I-II.77.6, ad 2. Aquinas distinguishes mercy consequent upon sound judgment from action driven by an antecedent impulse. The same outward aid can be given in both cases. -/
theorem emotion_following_the_judgment_of_mercy_and_emotion_preempting_that_judgment_have_different_bearings_on_the_praise_of_assistance
    {A : Type}
    (considered impulsive : A)
    (aids followsJudgment preempts fullPraise : A → Prop)
    (facts : (aids considered ∧ followsJudgment considered) ∧ (aids impulsive ∧ preempts impulsive))
    (consequence : ∀ a, followsJudgment a → fullPraise a)
    (antecedence : ∀ a, preempts a → ¬ fullPraise a) :
    (fullPraise considered ∧ ¬ fullPraise impulsive) ∧ ¬ (∀ a, aids a → fullPraise a) := by
  have n := antecedence _ facts.2.2
  exact ⟨⟨consequence _ facts.1.2,n⟩,fun all => n (all _ facts.2.1)⟩

/-- I-II.77.6, arg. 3. The objection moves from a will strongly moved to an intensity attributable to the will as its own. -/
theorem equating_the_force_of_motion_with_intensity_of_a_freely_rational_choice_would_make_passional_impulse_an_aggravation
    {A : Type}
    (act : A)
    (incited intense aggravates : A → Prop)
    (onset : incited act)
    (movement : ∀ a, incited a → intense a)
    (rule : ∀ a, intense a → aggravates a) :
    aggravates act := rule _ (movement _ onset)

/-- I-II.77.6, ad 3. The reply distinguishes strength of motion from the voluntary origin relevant to imputation. -/
theorem a_strong_motion_of_will_caused_by_passion_need_not_be_as_much_its_own_as_one_arising_from_deliberate_judgment
    {A : Type}
    (excited reasoned : A)
    (intense attributableToJudgment : A → Prop)
    (motions : intense excited ∧ intense reasoned)
    (origins : ¬ attributableToJudgment excited ∧ attributableToJudgment reasoned) :
    (intense excited ∧ ¬ attributableToJudgment excited) ∧ (intense reasoned ∧ attributableToJudgment reasoned) ∧ excited ≠ reasoned := ⟨⟨motions.1,origins.1⟩,⟨motions.2,origins.2⟩,fun e => origins.1 (e ▸ origins.2)⟩

/-- I-II.77.6, s. c.. The premise concerns cases compared according to the strength of antecedent temptation. It does not cover an emotion produced by will after consent. -/
theorem the_counterauthority_compares_people_overcome_under_more_and_less_severe_temptation
    {A : Type}
    (greater lesser : A)
    (temptation blame : A → Nat)
    (comparison : temptation lesser < temptation greater)
    (rule : ∀ x y, temptation x < temptation y → blame y < blame x) :
    blame greater < blame lesser ∧ greater ≠ lesser := ⟨rule _ _ comparison,fun e => Nat.lt_irrefl _ (e ▸ comparison)⟩

/-- I-II.77.6, co.. Aquinas places one passion before rational choice and another after it. In the first case it diminishes the deed’s voluntary origin. In the second it can indicate the strength of that origin. -/
theorem the_same_name_passion_can_refer_to_an_impulse_reducing_voluntary_control_or_to_the_overflow_of_an_already_intense_choice
    {A : Type}
    (prior subsequent : A)
    (diminishes manifests mitigates signifies : A → Prop)
    (impulse : diminishes prior)
    (overflow : manifests subsequent)
    (reduction : ∀ a, diminishes a → mitigates a)
    (sign : ∀ a, manifests a → signifies a)
    (unchanged : ¬ mitigates subsequent) :
    (mitigates prior ∧ signifies subsequent) ∧ ¬ (∀ a, signifies a → mitigates a) := by
  have r := Aquinas.MoralWeakness.the_order_of_passion_to_choice_changes_its_significance diminishes manifests mitigates signifies prior subsequent impulse overflow reduction sign
  exact ⟨r,fun all => unchanged (all _ r.2)⟩

end Aquinas.TheJohannineDivisionAndTheOrderOfPassionToChoice
