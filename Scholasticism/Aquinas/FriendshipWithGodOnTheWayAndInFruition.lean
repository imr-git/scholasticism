import Scholasticism.Aquinas.VoluntaryAssentAndHopeOfFutureMerits
import Scholasticism.Lombard.FaithInTheMediatorAndHopeArguments

namespace Aquinas.FriendshipWithGodOnTheWayAndInFruition

/-- I-II.65.5, arg. 1 and ad 1. Loving God under the aspect of natural
goodness need not amount to loving God as one's shared beatitude. -/
theorem natural_love_alone_does_not_warrant_the_ascription_of_charity
    {P : Type} (natural directedToBeatitude charity : P → Prop) (p : P)
    (love : natural p) (limit : ¬ directedToBeatitude p)
    (endOfCharity : ∀ x, charity x → directedToBeatitude x) :
    natural p ∧ ¬ charity p ∧ ¬ (∀ x, natural x → charity x) := by
  have absent := fun h => limit (endOfCharity p h)
  exact ⟨love,absent,fun all => absent (all p love)⟩

/-- I-II.65.5 co. The attitude to the possibility of fellowship and one's
own expectation of sharing in it are distinct. Both enter Aquinas's account
of friendship with God in the wayfarer, before the good is possessed in full. -/
theorem reciprocal_love_and_shared_life_explain_the_two_attitudes_of_the_wayfarer
    {P : Type} (onWay charity reciprocal begun expectsOwn believesPossible hopes : P → Prop)
    (traveller : P) (journey : onWay traveller) (love : charity traveller)
    (friendship : ∀ x, charity x → reciprocal x ∧ begun x)
    (recognition : ∀ x, onWay x → reciprocal x ∧ begun x → believesPossible x)
    (reliance : ∀ x, onWay x → reciprocal x ∧ begun x → expectsOwn x)
    (future : ∀ x, expectsOwn x → hopes x) :
    reciprocal traveller ∧ begun traveller ∧ believesPossible traveller ∧ hopes traveller := by
  have attitudes := MoralVirtueConnection.friendship_with_god_presupposes_faith_and_hope_in_this_life
    (fun p => onWay p ∧ charity p) (fun p => onWay p ∧ reciprocal p ∧ begun p)
    believesPossible hopes traveller ⟨journey,love⟩
    (fun x h => ⟨h.1,friendship x h.2⟩) (fun x h => recognition x h.1 h.2)
    (fun x h => future x (reliance x h.1 h.2))
  exact ⟨(friendship traveller love).1,(friendship traveller love).2,attitudes⟩

/-- I-II.65.5 s.c. Hebrews rules out pleasing God without faith. The
argument needs an application to charity. Hope enters by its separate
place in the generation of charity, not by the text of Hebrews alone. -/
theorem faith_and_hope_follow_from_two_distinct_premises_in_the_counterauthority
    (charity pleases faith hope : Prop) (love : charity)
    (wisdom : charity → pleases) (hebrews : pleases → faith)
    (introduction : charity → hope) : faith ∧ hope :=
  ⟨hebrews (wisdom love),introduction love⟩

/-- I-II.65.5, arg. 2 and ad 2. The person can possess faith and hope
before they are perfected. The perfected gifts presuppose their root, and
a wayfarer's charity in turn presupposes faith and hope in their proper acts. -/
theorem being_the_root_of_perfection_is_compatible_with_requiring_the_gifts_it_perfects
    {S : Type} (faith hope charity formedFaith formedHope : S → Prop)
    (before after : S) (first : faith before ∧ hope before ∧ ¬ charity before)
    (love : charity after) (presupposition : ∀ s, charity s → faith s ∧ hope s)
    (forms : ∀ s, charity s → faith s ∧ hope s → formedFaith s ∧ formedHope s)
    (rootFaith : ∀ s, formedFaith s → charity s) (rootHope : ∀ s, formedHope s → charity s) :
    (faith before ∧ hope before ∧ ¬ formedFaith before ∧ ¬ formedHope before) ∧
    (faith after ∧ hope after ∧ formedFaith after ∧ formedHope after) := by
  have later := presupposition after love
  exact ⟨⟨first.1,first.2.1,fun h => first.2.2 (rootFaith before h),
    fun h => first.2.2 (rootHope before h)⟩,⟨later.1,later.2,forms after love later⟩⟩

/-- I-II.65.5, arg. 3 and ad 3. In Christ vision and full fruition supply
what the wayfarer believes and hopes for. The future resurrection of his
body illustrates the distinction between expectation and theological hope. -/
theorem christs_charity_is_consistent_with_vision_and_possession_in_place_of_faith_and_hope
    {P G : Type} (christ : P) (beatitude resurrection : G)
    (possesses expects : P → G → Prop) (clear faith hope charity : P → Prop)
    (sight : clear christ) (awaits : expects christ resurrection)
    (enjoys : possesses christ beatitude) (future : ¬ possesses christ resurrection)
    (unseen : ∀ x, faith x → ¬ clear x) (unpossessed : ∀ x, hope x → ¬ possesses x beatitude)
    (love : charity christ) :
    (charity christ ∧ clear christ ∧ possesses christ beatitude) ∧
    (¬ faith christ ∧ ¬ hope christ) ∧ ¬ (∀ x, charity x → faith x ∧ hope x) := by
  have exclusion := Lombard.present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds
    christ beatitude resurrection possesses expects clear faith hope sight awaits enjoys future unseen unpossessed
  exact ⟨⟨love,sight,enjoys⟩,exclusion.1,fun all => exclusion.1.1 (all christ love).1⟩

end Aquinas.FriendshipWithGodOnTheWayAndInFruition
