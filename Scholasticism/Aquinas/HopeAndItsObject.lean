import Scholasticism.Aquinas.FaithPrecepts

namespace Aquinas.HopeAndItsObject


/-- The features under which a good is hoped for by an agent. Possibility
includes what is possible through help. -/
structure Prospect (Good : Type) where
  good : Good → Prop
  future : Good → Prop
  arduous : Good → Prop
  possible : Good → Prop

def HopeObject {Good : Type} (p : Prospect Good) (g : Good) : Prop :=
  p.good g ∧ p.future g ∧ p.arduous g ∧ p.possible g

/-- II-II.17.1, co. A good beyond the agent’s own unaided capacity can still meet all the conditions of hope when divine assistance makes it attainable. -/
theorem divine_help_makes_an_arduous_future_good_eligible_for_hope
    {G : Type} (p : Prospect G) (g : G) (byDivineAid : G → Prop)
    (worth : p.good g) (toCome : p.future g) (difficult : p.arduous g)
    (assistance : byDivineAid g) (possibleByHelp : ∀ x, byDivineAid x → p.possible x) :
    HopeObject p g :=
  ⟨worth, toCome, difficult, possibleByHelp g assistance⟩

/-- II-II.17.2, co.. If the principal good hoped from infinite liberality is proportionate to that source, and only eternal happiness meets that description, the principal object is eternal happiness. -/
theorem infinite_goodness_selects_the_principal_end_of_hope
    {G : Type}
    (proportionate : G → Prop)
    (principal beatitude : G)
    (liberality : proportionate principal)
    (sufficiency : ∀ g, proportionate g → g = beatitude) :
    principal = beatitude := sufficiency principal liberality

/-- II-II.17.3, co.. A friend’s good can count as one’s own through union in love, giving a mediated sense in which one hopes for another. -/
theorem union_in_love_extends_hope_to_anothers_beatitude
    {A G : Type}
    (united : A → A → Prop)
    (ownGood : A → G → Prop)
    (hopesFor : A → G → Prop)
    (person friend : A)
    (beatitudeOfFriend : G)
    (love : united person friend)
    (goodOfFriend : ownGood friend beatitudeOfFriend)
    (communion : ∀ a b g, united a b → ownGood b g → ownGood a g)
    (eligible : ∀ g, ownGood person g → hopesFor person g) :
    hopesFor person beatitudeOfFriend := eligible beatitudeOfFriend (communion person friend beatitudeOfFriend love goodOfFriend)

/-- II-II.17.4, co.. A petitioner may seek a subordinate helper for a means ordered to the end for which the petitioner relies principally on God. -/
theorem a_secondary_helper_can_serve_the_same_ultimate_good
    {G H : Type}
    (assistsIn : H → G → Prop)
    (orderedTo : G → G → Prop)
    (helper : H)
    (means endGood : G)
    (help : assistsIn helper means)
    (subordination : orderedTo means endGood) :
    ∃ g, assistsIn helper g ∧ orderedTo g endGood := ⟨means, help, subordination⟩

/-- II-II.17.5, co.. The rule reached through reliance on God supplies hope’s formal object and places it among the theological virtues. -/
theorem the_object_in_virtue_of_which_hope_is_good_is_divine
    {V G : Type}
    (formalObject : V → G)
    (reachesGod theological : V → Prop)
    (hope : V)
    (god : G)
    (reliance : reachesGod hope)
    (rule : ∀ v, reachesGod v → formalObject v = god)
    (classification : ∀ v, formalObject v = god → theological v) :
    theological hope := classification hope (rule hope reliance)

/-- II-II.17.6, co.. Adherence to God as speaker of truth and adherence to God as helper toward beatitude distinguish faith and hope even with a common object. -/
theorem a_common_divine_object_allows_distinct_modes_of_adherence
    {V O M : Type}
    (objectOf : V → O)
    (mode : V → M)
    (faith hope : V)
    (oneGod : objectOf faith = objectOf hope)
    (truthAndAid : mode faith ≠ mode hope) :
    objectOf faith = objectOf hope ∧ faith ≠ hope := ⟨oneGod, fun h => truthAndAid (congrArg mode h)⟩

/-- II-II.17.7, co.. One who hopes for eternal beatitude must apprehend it as possible, and Aquinas derives this prior apprehension from faith in God’s promised assistance. -/
theorem hope_for_an_unseen_end_presupposes_belief_in_its_possibility
    {A : Type}
    (hopes apprehendsPromisedPossibility believesPromise : A → Prop)
    (pilgrim : A)
    (hope : hopes pilgrim)
    (appetite : ∀ x, hopes x → apprehendsPromisedPossibility x)
    (unseen : ∀ x, apprehendsPromisedPossibility x → believesPromise x) :
    believesPromise pilgrim := unseen pilgrim (appetite pilgrim hope)

/-- II-II.17.8, co.. Hope can be prior as disposing another to love while charity is prior as perfecting the hope of a friend. -/
theorem order_of_origin_and_order_of_perfection_can_run_in_reverse
    {V : Type}
    (disposesTo perfects : V → V → Prop)
    (hope charity : V)
    (generation : disposesTo hope charity)
    (perfection : perfects charity hope)
    (noSelfDisposition : ∀ v, ¬ disposesTo v v) :
    hope ≠ charity ∧ perfects charity hope := ⟨fun h => noSelfDisposition charity (h ▸ generation), perfection⟩

end Aquinas.HopeAndItsObject
