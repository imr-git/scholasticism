import Scholasticism.Aquinas.TwoOrdersOfEndsAndTheNeedForCharity
import Scholasticism.Lombard.WisdomAndConnectedVirtuesArguments

namespace Aquinas.TheGiftOfCharityAndTheDifficultyOfVirtuousAction

/-- I-II.65.3 co. The comparison with organs does work only through a
premise on the completeness of divine provision in grace. The same state
indexes the gift of charity and the principles for distinct kinds of work. -/
theorem divine_provision_equips_the_recipient_in_each_kind_at_the_time_of_the_gift
    {S W H : Type} (charity : S → Prop) (ordered : S → W → Prop)
    (needs : W → H → Prop) (infused : S → H → Prop)
    (atGift : S) (gift : charity atGift)
    (ends : ∀ s, charity s → ∀ w, ordered s w)
    (specification : ∀ w, ∃ h, needs w h)
    (provision : ∀ s w h, ordered s w → needs w h → infused s h) :
    ∀ w, ∃ h, needs w h ∧ infused atGift h := by
  apply MoralVirtueConnection.charity_is_accompanied_by_operative_habits charity
    ordered (fun s w h => needs w h ∧ infused s h) atGift gift ends
  intro s w direction
  obtain ⟨h, required⟩ := specification w
  exact ⟨h,required,provision s w h direction required⟩

/-- I-II.65.3 co. The preceding article supplies the necessary condition;
the present article supplies the other direction. Together they also give
Lombard's connection through charity, and the consequence at a later loss. -/
theorem the_two_directions_through_charity_connect_infused_virtues_and_explain_their_loss
    {S V : Type} (virtue : S → V → Prop) (prudent rightEnd charity : S → Prop)
    (before after : S) (held : V) (initial : virtue before held)
    (choice : ∀ s v, virtue s v → prudent s)
    (principle : ∀ s, prudent s → rightEnd s) (rectitude : ∀ s, rightEnd s → charity s)
    (accompaniment : ∀ s, charity s → ∀ v, virtue s v)
    (mortal : S → Prop) (sin : mortal after) (deprivation : ∀ s, mortal s → ¬ charity s) :
    (∀ v, virtue before v) ∧ (∀ v, ¬ virtue after v) := by
  have required : ∀ s v, virtue s v → charity s := fun s v =>
    (TwoOrdersOfEndsAndTheNeedForCharity.the_dependence_of_infused_prudence_on_charity_reaches_every_virtue_requiring_it
      virtue prudent rightEnd charity s v choice principle rectitude).1
  have connection := Lombard.charity_as_a_necessary_and_fruitful_root_connects_the_virtues
    virtue charity required accompaniment
  exact ⟨fun v => connection before held v initial,fun v h => deprivation after sin (required after v h)⟩

/-- I-II.65.3, arg. 1 and ad 1. A well-directed principal agent can have an
unfit instrument. A sound aim is not sufficient for a perfect execution. -/
theorem a_good_principal_agent_with_an_unfit_instrument_defeats_sufficiency_for_execution
    {A : Type} (rightAim fitInstrument perfectExecution : A → Prop) (task : A)
    (aim : rightAim task) (impediment : ¬ fitInstrument task)
    (means : ∀ a, perfectExecution a → fitInstrument a) :
    rightAim task ∧ ¬ perfectExecution task ∧ ¬ (∀ a, rightAim a → perfectExecution a) := by
  have failure := fun h => impediment (means task h)
  exact ⟨aim,failure,fun universal => failure (universal task aim)⟩

/-- I-II.65.3 s.c. Paul's text about fulfillment and the philosophical
premise about what the law commands have distinct logical offices. The
inference to habit also presupposes sustained aptitude in each kind. -/
theorem the_argument_from_fulfilment_reaches_each_habit_through_the_kind_of_act_commanded
    {V A : Type} (charity fulfilled : Prop) (belongs : A → V → Prop)
    (commanded able : A → Prop) (habit : V → Prop)
    (love : charity) (paul : charity → fulfilled)
    (represented : ∀ v, ∃ a, belongs a v) (range : ∀ a v, belongs a v → commanded a)
    (aptitude : fulfilled → ∀ a, commanded a → able a)
    (formation : ∀ v, (∃ a, belongs a v) → (∀ a, belongs a v → able a) → habit v) :
    ∀ v, habit v := by
  intro v
  exact formation v (represented v) (fun a kind => aptitude (paul love) a (range a v kind))

/-- I-II.65.3, arg. 2, ad 2. An existing habit may encounter an impediment in
execution, as when sleepiness hinders a person's exercise of knowledge. -/
theorem an_impediment_to_exercise_defeats_the_inference_from_difficulty_to_absence_of_habit
    {S : Type} (habit impeded facility : S → Prop) (s : S)
    (present : habit s) (hindrance : impeded s)
    (difficulty : ∀ t, impeded t → ¬ facility t) :
    habit s ∧ ¬ facility s ∧ ¬ (∀ t, ¬ facility t → ¬ habit t) := by
  have trouble := difficulty s hindrance
  exact ⟨present,trouble,fun all => all s trouble present⟩

/-- I-II.65.3 ad 2-3. A recalcitrant disposition can persist at infusion.
Aquinas contrasts the practice that produces an acquired virtue and also
removes the opposing disposition in that same matter. -/
theorem the_difficulty_left_by_past_acts_is_compatible_with_infusion_and_excludes_completed_contrary_training
    {S : Type} (infused residual trained : S → Prop) (now : S)
    (gift : infused now) (traceOfPractice : residual now)
    (removal : ∀ s, trained s → ¬ residual s) :
    infused now ∧ residual now ∧ ¬ trained now :=
  ⟨gift,traceOfPractice,fun h => removal now h traceOfPractice⟩

/-- I-II.65.3 arg. 2 and ad 2. A pleasing end and an impediment in the
proximate exercise allow different affective assessments of the same act. -/
theorem a_difficult_act_can_please_for_the_sake_of_charity_without_being_pleasant_in_itself
    {A : Type} (fromCharity impeded forTheEnd inItself : A → Prop) (act : A)
    (endOfAction : fromCharity act) (difficulty : impeded act)
    (loveOfEnd : ∀ a, fromCharity a → forTheEnd a)
    (resistance : ∀ a, impeded a → ¬ inItself a) :
    (forTheEnd act ∧ ¬ inItself act) ∧ ¬ (∀ a, forTheEnd a → inItself a) := by
  have pleasant := loveOfEnd act endOfAction
  have reluctant := resistance act difficulty
  exact ⟨⟨pleasant,reluctant⟩,fun h => reluctant (h act pleasant)⟩

end Aquinas.TheGiftOfCharityAndTheDifficultyOfVirtuousAction
