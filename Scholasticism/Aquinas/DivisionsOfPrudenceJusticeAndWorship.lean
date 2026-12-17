import Scholasticism.Aquinas.TheObjectsOfOppositionAndTheWorksOfCharity

namespace Aquinas.DivisionsOfPrudenceJusticeAndWorship

/-- II-II.53, prologue. Citing Augustine against Julian, Aquinas distinguishes rashness as a manifest opposite of prudence from craftiness as a deceptive likeness. A genuine instance, a mimicking instance, and an open contrary show both why appearance is insufficient and why two failures need not look alike. -/
theorem an_apparent_resemblance_to_a_virtue_and_an_open_contrary_can_be_distinct_ways_of_falling_short
    {A : Type}
    (seems genuine : A → Prop)
    (sound crafty rash : A)
    (virtue : seems sound ∧ genuine sound)
    (falseLikeness : seems crafty ∧ ¬ genuine crafty)
    (openContrary : ¬ seems rash ∧ ¬ genuine rash) :
    ((∃ a, seems a ∧ genuine a) ∧ ¬ (∀ a, seems a → genuine a)) ∧ (∃ a, ¬ seems a ∧ ¬ genuine a) := ⟨⟨⟨_,virtue⟩,fun all => falseLikeness.2 (all _ falseLikeness.1)⟩,⟨_,openContrary⟩⟩

/-- II-II.61, prologue. Aquinas calls distributive and commutative justice species. He treats associated virtues separately as potential parts. A subject belonging to a species falls under the whole, whereas an associated virtue can stand in the relation of assistance without being a species. The countercase makes the limited force of the word part explicit. -/
theorem the_word_part_can_name_a_species_of_justice_or_a_distinct_relation_to_the_whole
    {D : Type}
    (species associated genuinePart : D → Prop)
    (distribution annexed : D)
    (first : species distribution)
    (second : associated annexed ∧ ¬ species annexed)
    (subjectivePart : ∀ d, species d → genuinePart d)
    (potentialPart : ∀ d, associated d → genuinePart d) :
    genuinePart distribution ∧ genuinePart annexed ∧ ¬ (∀ d, genuinePart d → species d) := ⟨subjectivePart _ first,potentialPart _ second.1,fun all => second.2 (all _ (potentialPart _ second.1))⟩

/-- II-II.63, prologue. Aquinas places favoritism opposite distributive justice before the offenses against commutative justice. If the relation compromised by an instance concerns the distribution of a common good, the two distinct descriptions cannot be interchanged merely under the common genus of justice. -/
theorem acceptance_of_persons_is_classified_by_the_distribution_which_it_distorts
    {A R : Type}
    (relation : A → R)
    (distribution exchange : R)
    (favoritism : A)
    (opposed : relation favoritism = distribution)
    (distinction : distribution ≠ exchange) :
    relation favoritism = distribution ∧ relation favoritism ≠ exchange := ⟨opposed,fun eq => distinction (opposed.symm.trans eq)⟩

/-- II-II.64, prologue. The prologue distinguishes injury to the neighbor personally, to a related person, or to the neighbor’s property. It further distinguishes acts and words and whether harm is inflicted against the will. The proof exhibits the property branch of this classification and why classification as a wrong against a neighbor need not require direct personal injury. -/
theorem harm_to_possessions_can_be_an_involuntary_injury_to_the_neighbor_who_holds_them
    {A : Type}
    (harmsGoods harmsPerson againstWill harmsNeighbor involuntary : A → Prop)
    (deed : A)
    (propertyCase : harmsGoods deed ∧ ¬ harmsPerson deed)
    (refusal : againstWill deed)
    (goods : ∀ a, harmsGoods a → harmsNeighbor a)
    (division : ∀ a, harmsNeighbor a → againstWill a → involuntary a) :
    (harmsNeighbor deed ∧ involuntary deed) ∧ ¬ (∀ a, harmsNeighbor a → harmsPerson a) := by
  have injury := goods _ propertyCase.1
  exact ⟨⟨injury,division _ injury refusal⟩,fun all => propertyCase.2 (all _ injury)⟩

/-- II-II.67, prologue. After the earlier division of injuries by deed and word, Aquinas now divides the latter by setting. A stipulated instance of injurious speech in each setting shows that knowing the medium alone cannot settle which body of questions governs the case. -/
theorem verbal_injury_can_occur_inside_and_outside_a_judicial_proceeding
    {A : Type}
    (harmsBySpeech inCourt : A → Prop)
    (testimony insult : A)
    (judicial : harmsBySpeech testimony ∧ inCourt testimony)
    (outside : harmsBySpeech insult ∧ ¬ inCourt insult) :
    (∃ a, harmsBySpeech a ∧ inCourt a) ∧ ¬ (∀ a, harmsBySpeech a → inCourt a) := ⟨⟨_,judicial⟩,fun all => outside.2 (all _ outside.1)⟩

/-- II-II.79, prologue. The prologue joins doing good and avoiding evil. A person can refrain from taking another’s goods but still leave an obligation of repayment unfulfilled. The countercase separates omission from a positive transgression and shows why a standard including both parts cannot be reduced to abstention alone. -/
theorem abstention_from_an_injury_leaves_open_whether_a_person_has_rendered_a_good_that_is_due
    {P : Type}
    (refrains renders fulfills : P → Prop)
    (debtor : P)
    (abstention : refrains debtor)
    (withholding : ¬ renders debtor)
    (whole : ∀ p, fulfills p ↔ refrains p ∧ renders p) :
    ¬ fulfills debtor ∧ ¬ (∀ p, refrains p → fulfills p) := by
  have lacks : ¬ fulfills debtor := fun h => withholding ((whole _).1 h).2
  exact ⟨lacks,fun all => lacks (all _ abstention)⟩

/-- II-II.85, prologue. In dividing exterior offerings, Aquinas distinguishes things given to God from works or things promised to God. The same object can be promised for a future time and delivered later. That case defeats an identification of the time of promising with the time of delivery. -/
theorem a_promise_can_refer_to_a_future_offering_while_delivery_at_the_time_of_the_promise_is_absent
    {T G : Type}
    (promises delivers : T → G → Prop)
    (now later : T)
    (gift : G)
    (undertaking : promises now gift)
    (present : ¬ delivers now gift)
    (performance : delivers later gift) :
    (∃ t, delivers t gift) ∧ now ≠ later ∧ ¬ (∀ t g, promises t g → delivers t g) := ⟨⟨_,performance⟩,fun eq => present (eq ▸ performance),fun all => present (all _ _ undertaking)⟩

/-- II-II.89, prologue. Aquinas assigns an oath to confirmation of one’s assertion, adjuration to moving another, and invocation to prayer or praise. The common use of the divine name therefore does not distinguish the three speech acts without the end to which the use is ordered. -/
theorem speech_using_the_divine_name_has_distinct_purposes_in_oath_adjuration_and_invocation
    {A E : Type}
    (usesName : A → Prop)
    (purpose : A → E)
    (oath appeal : A)
    (confirms induces : E)
    (sworn : usesName oath ∧ purpose oath = confirms)
    (request : usesName appeal ∧ purpose appeal = induces)
    (difference : confirms ≠ induces) :
    usesName oath ∧ usesName appeal ∧ purpose oath ≠ purpose appeal := ⟨sworn.1,request.1,fun h => difference (sworn.2.symm.trans (h.trans request.2))⟩

/-- II-II.92, prologue. The prologue grants that superstition presents worship and puts contempt of worship under irreligion. Applied to a genuine act, a superstitious act and an instance of open contempt, the earlier distinction between likeness and manifest opposition shows why the presence of a religious exterior is insufficient for right worship. -/
theorem a_superstitious_act_can_have_the_appearance_of_worship_while_contempt_can_oppose_worship_openly
    {A : Type}
    (presentsWorship rightlyWorships : A → Prop)
    (genuine superstitious contemptuous : A)
    (properAct : presentsWorship genuine ∧ rightlyWorships genuine)
    (excess : presentsWorship superstitious ∧ ¬ rightlyWorships superstitious)
    (contempt : ¬ presentsWorship contemptuous ∧ ¬ rightlyWorships contemptuous) :
    ((∃ a, presentsWorship a ∧ rightlyWorships a) ∧ ¬ (∀ a, presentsWorship a → rightlyWorships a)) ∧ (∃ a, ¬ presentsWorship a ∧ ¬ rightlyWorships a) := an_apparent_resemblance_to_a_virtue_and_an_open_contrary_can_be_distinct_ways_of_falling_short presentsWorship rightlyWorships genuine superstitious contemptuous properAct excess contempt

end Aquinas.DivisionsOfPrudenceJusticeAndWorship
