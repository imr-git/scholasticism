import Scholasticism.Lombard.PredicationAndTwoNativitiesArguments
namespace Lombard

/-- III.9.1. An argument against latria to a creature alone requires that creature alone to be the ultimate recipient. SCTA pl-l3d9c1-d1e117, pl-l3d9c1-d1e123, pl-l3d9c1-d1e127, pl-l3d9c1-d1e133, pl-l3d9c1-d1e136, pl-l3d9c1-d1e151, pl-l3d9c1-d1e163. -/
theorem the_creature_only_objection_depends_on_the_recipient_being_the_created_nature_alone {Person Act : Type}
    (word : Person)
    (adoration : Act)
    (target : Act → Person)
    (creator merelyCreated : Person → Prop)
    (idolatrousOnTheseGrounds : Act → Prop)
    (directed : target adoration = word)
    (deity : creator word)
    (division : ∀ p, creator p → ¬ merelyCreated p)
    (objection : ∀ x, idolatrousOnTheseGrounds x → merelyCreated (target x)) :
    creator (target adoration) ∧ ¬ idolatrousOnTheseGrounds adoration := by
  have recipient := worship_of_the_incarnate_word_has_a_divine_recipient word adoration target creator merelyCreated directed deity division
  exact ⟨recipient.1, fun charge => recipient.2 (objection adoration charge)⟩

/-- III.9.1. The royal garment analogy distinguishes presence in an act from being its ultimate target. SCTA pl-l3d9c1-d1e151, pl-l3d9c1-d1e157. -/
theorem the_royal_garment_can_accompany_honor_without_being_its_recipient {Object Act : Type}
    (king robe : Object)
    (homage : Act)
    (present : Act → Object → Prop)
    (recipient : Act → Object)
    (wearing : present homage robe)
    (royal : recipient homage = king)
    (distinction : king ≠ robe) :
    present homage robe ∧ ¬ (∀ a x, present a x → recipient a = x) := by
  exact ⟨wearing, fun all => distinction (royal.symm.trans (all homage robe wearing))⟩

/-- III.10.1. The soul of Christ refutes the unqualified inference from rational substance to person. SCTA pl-l3d10c1-d1e120, pl-l3d10c1-d1e139. -/
theorem a_rational_constituent_in_union_is_a_counterexample_to_the_unqualified_person_rule {Being : Type}
    (soul : Being)
    (rational independent person : Being → Prop)
    (reason : rational soul)
    (united : ¬ independent soul)
    (requirement : ∀ b, person b → independent b) :
    ¬ person soul ∧ ¬ (∀ b, rational b → person b) := by
  have constituent : ¬ person soul := fun h => united (requirement soul h)
  exact ⟨constituent, fun all => constituent (all soul reason)⟩

/-- III.10.2–3. The temporal test of adoption combined with grace of personal union. SCTA pl-l3d10c2-d1e117, pl-l3d10c2-d1e123, pl-l3d10c2-d1e133, pl-l3d10c2-d1e136, pl-l3d10c2-d1e139, pl-l3d10c2-d1e163, pl-l3d10c2-d1e166, pl-l3d10c2-d1e221, pl-l3d10c3-d1e117. -/
theorem perpetual_sonship_excludes_adoption_without_excluding_the_grace_of_union {Time : Type}
    (son : Time → Prop)
    (adopted graced : Prop)
    (always : ∀ t, son t)
    (adoption : adopted → ∃ t, ¬ son t)
    (gift : graced) :
    graced ∧ ¬ adopted ∧ ¬ (graced → adopted) := by
  have natural : ¬ adopted := by
    intro h
    obtain ⟨t, missing⟩ := adoption h
    exact missing (always t)
  exact ⟨gift, natural, fun implication => natural (implication gift)⟩

/-- III.9. Augustine’s reply distinguishes worship of the divine Son from the separate question about worship of his assumed flesh. SCTA pl-l3d9c1-d1e136, pl-l3d9c1-d1e151. -/
theorem the_received_divine_worship_excludes_classing_the_son_as_a_mere_creature {Being : Type}
    (son : Being)
    (merelyCreated isOwedDivineWorship : Being → Prop)
    (confession : isOwedDivineWorship son)
    (restriction : ∀ b, merelyCreated b → ¬ isOwedDivineWorship b) :
    ¬ merelyCreated son := by
  exact fun created => restriction son created confession

/-- III.10. The reply distinguishes expression of the personal subject from a causal reading of according to man. SCTA pl-l3d10c1-d1e142, pl-l3d10c1-d1e148, pl-l3d10c2-d1e120. -/
theorem predicating_sonship_of_the_man_does_not_make_humanity_its_formal_ground {Person Respect : Type}
    (incarnate : Person)
    (human eternalBirth : Respect)
    (sonOfGod isHuman : Person → Prop)
    (ground : Person → Respect → Prop)
    (humanity : isHuman incarnate)
    (sonship : sonOfGod incarnate)
    (origin : ground incarnate eternalBirth)
    (unique : ∀ r, ground incarnate r → r = eternalBirth)
    (different : human ≠ eternalBirth) :
    (∃ p, isHuman p ∧ sonOfGod p) ∧ ground incarnate eternalBirth ∧ ¬ ground incarnate human := by
  exact ⟨⟨incarnate, humanity, sonship⟩, origin, fun h => different (unique human h)⟩

/-- III.9. Damascene expressly denies adding a fourth person when adoring Christ together with his flesh. SCTA pl-l3d9c1-d1e127. -/
theorem honoring_the_humanity_in_the_hypostasis_of_the_word_introduces_no_fourth_person {Person : Type}
    (father word spirit recipient : Person)
    (amongThree : Person → Prop)
    (reference : recipient = word)
    (trinity : ∀ p, amongThree p ↔ p = father ∨ p = word ∨ p = spirit) :
    amongThree recipient ∧ ¬ (recipient ≠ father ∧ recipient ≠ word ∧ recipient ≠ spirit) := by
  exact ⟨(trinity recipient).2 (Or.inr (Or.inl reference)), fun fourth => fourth.2.1 reference⟩

/-- III.9. The first reported answer divides creaturely reverence into ordinary and exceptional modes. SCTA pl-l3d9c1-d1e117, pl-l3d9c1-d1e120. -/
theorem the_first_school_can_reserve_a_special_reverence_for_christs_humanity_without_assigning_it_the_cult_of_divinity {Recipient : Type}
    (humanity creature : Recipient)
    (ordinary special divineCult : Recipient → Prop)
    (ordinaryUse : ordinary creature)
    (privilege : special humanity)
    (exclusive : ∀ r, special r → r = humanity)
    (other : creature ≠ humanity)
    (reserved : ¬ divineCult humanity) :
    (ordinary creature ∧ ¬ special creature) ∧ (special humanity ∧ ¬ divineCult humanity) ∧ ¬ (∀ r, special r → divineCult r) := by
  exact ⟨⟨ordinaryUse, fun h => other (exclusive creature h)⟩, ⟨privilege, reserved⟩, fun same => reserved (same humanity privilege)⟩

/-- III.10. The objector first eliminates the other and irrational branches, then turns a rational substantial predication into a personal one. The latter step is precisely the disputed major. SCTA pl-l3d10c1-d1e120. -/
theorem the_first_objectors_inference_from_something_to_person_requires_its_rule_for_rational_substance
    (somethingAsMan personalAsMan substantialAsMan otherAsMan rationalAsMan irrationalAsMan : Prop)
    (division : somethingAsMan → personalAsMan ∨ substantialAsMan ∨ otherAsMan)
    (noOther : ¬ otherAsMan)
    (substances : substantialAsMan → rationalAsMan ∨ irrationalAsMan)
    (noIrrational : ¬ irrationalAsMan) :
    (somethingAsMan → personalAsMan ∨ rationalAsMan) ∧ ((rationalAsMan → personalAsMan) → somethingAsMan → personalAsMan) := by
  have reduction : somethingAsMan → personalAsMan ∨ rationalAsMan := by
    intro real
    rcases division real with personal | substantial | other
    · exact Or.inl personal
    · rcases substances substantial with rational | irrational
      · exact Or.inr rational
      · exact False.elim (noIrrational irrational)
    · exact False.elim (noOther other)
  exact ⟨reduction, fun bridge real => (reduction real).elim id bridge⟩

/-- III.10. The reverse objection takes the human predication of person into a trinitarian count and preserves its qualification when it calls the person God. The proof makes both steps explicit. SCTA pl-l3d10c1-d1e126. -/
theorem the_counting_objection_reaches_deity_only_if_personal_membership_is_taken_in_the_same_respect
    (personalAsMan amongThreeAsMan additionalPerson divineAsMan : Prop)
    (count : personalAsMan → amongThreeAsMan ∨ additionalPerson)
    (noFourth : ¬ additionalPerson)
    (triune : amongThreeAsMan → divineAsMan) :
    (personalAsMan → amongThreeAsMan ∧ divineAsMan) ∧ (¬ divineAsMan → ¬ personalAsMan) := by
  have membership : personalAsMan → amongThreeAsMan := fun humanPerson => (count humanPerson).resolve_right noFourth
  exact ⟨fun humanPerson => ⟨membership humanPerson, triune (membership humanPerson)⟩, fun notDivine humanPerson => notDivine (triune (membership humanPerson))⟩

/-- III.10. The combined objections explain why some deny that Christ is anything according to man. The conditional derivation identifies the disputed bridge and does not endorse that denial. SCTA pl-l3d10c1-d1e120, pl-l3d10c1-d1e126, pl-l3d10c1-d1e130, pl-l3d10c1-d1e139. -/
theorem using_both_objectors_bridges_would_make_deity_follow_from_being_something_according_to_humanity
    (somethingAsMan personalAsMan substantialAsMan otherAsMan rationalAsMan irrationalAsMan : Prop)
    (amongThreeAsMan additionalPerson divineAsMan : Prop)
    (division : somethingAsMan → personalAsMan ∨ substantialAsMan ∨ otherAsMan)
    (noOther : ¬ otherAsMan)
    (substances : substantialAsMan → rationalAsMan ∨ irrationalAsMan)
    (noIrrational : ¬ irrationalAsMan)
    (bridge : rationalAsMan → personalAsMan)
    (count : personalAsMan → amongThreeAsMan ∨ additionalPerson)
    (noFourth : ¬ additionalPerson)
    (triune : amongThreeAsMan → divineAsMan) :
    (somethingAsMan → personalAsMan ∧ divineAsMan) ∧ (¬ divineAsMan → ¬ somethingAsMan) := by
  have first := the_first_objectors_inference_from_something_to_person_requires_its_rule_for_rational_substance somethingAsMan personalAsMan substantialAsMan otherAsMan rationalAsMan irrationalAsMan division noOther substances noIrrational
  have second := the_counting_objection_reaches_deity_only_if_personal_membership_is_taken_in_the_same_respect personalAsMan amongThreeAsMan additionalPerson divineAsMan count noFourth triune
  have sequence : somethingAsMan → personalAsMan ∧ divineAsMan := fun real => ⟨first.2 bridge real, (second.1 (first.2 bridge real)).2⟩
  exact ⟨sequence, fun noDeity real => noDeity (sequence real).2⟩

/-- III.10. Nature, personal unity, assumption and cause give four uses of secundum. Apply the earlier reported reading of Philippians and the present reply on sonship to exhibit their different work. SCTA pl-l3d10c1-d1e130, pl-l3d10c1-d1e142, pl-l3d10c1-d1e148. -/
theorem the_four_uses_of_according_to_preserve_personal_sonship_while_distinguishing_its_ground_from_the_assumed_condition {Respect Person : Type}
    (divine human eternalBirth : Respect)
    (son father : Person)
    (equalAs lessAs : Person → Person → Respect → Prop)
    (assumed : Person → Respect → Prop)
    (sonOfGod isHuman : Person → Prop)
    (ground : Person → Respect → Prop)
    (equality : equalAs son father divine)
    (servant : assumed son human)
    (lowRule : ∀ p, assumed p human → lessAs p father human)
    (strict : ∀ n, lessAs son father n → ¬ equalAs son father n)
    (humanity : isHuman son)
    (sonship : sonOfGod son)
    (origin : ground son eternalBirth)
    (unique : ∀ r, ground son r → r = eternalBirth)
    (different : human ≠ eternalBirth) :
    (divine ≠ human ∧ (∃ p, equalAs p father divine ∧ lessAs p father human)) ∧ (∃ p, isHuman p ∧ sonOfGod p) ∧ ground son eternalBirth ∧ ¬ ground son human := by
  have natural := inequality_through_the_assumed_condition_and_equality_by_nature_do_not_divide_the_person divine human son father equalAs lessAs assumed equality servant lowRule strict
  have personal := predicating_sonship_of_the_man_does_not_make_humanity_its_formal_ground son human eternalBirth sonOfGod isHuman ground humanity sonship origin unique different
  exact ⟨⟨natural.1, natural.2.1⟩, personal⟩

/-- III.10. Distinguish the historical reception of the denied aliquid. Alexander III argues from real humanity constituted by rational soul and human flesh. The Master supplies his own reason the rational constituent is not independently a person. SCTA pl-l3d10c1-d1e130, pl-l3d10c1-d1e139. -/
theorem the_rational_soul_and_human_flesh_ground_a_true_human_confession_without_making_the_soul_a_second_person {Being : Type}
    (christ soul flesh : Being)
    (constitutedFrom : Being → Being → Being → Prop)
    (humanFlesh rational independent person trulyHuman : Being → Prop)
    (constitution : constitutedFrom christ soul flesh)
    (reason : rational soul)
    (body : humanFlesh flesh)
    (realHumanity : ∀ p s f, constitutedFrom p s f → rational s → humanFlesh f → trulyHuman p)
    (union : ¬ independent soul)
    (subsistence : ∀ b, person b → independent b) :
    (trulyHuman christ ∧ (∃ s f, constitutedFrom christ s f ∧ rational s ∧ humanFlesh f)) ∧ ¬ person soul ∧ ¬ (∀ b, rational b → person b) := by
  have limit := a_rational_constituent_in_union_is_a_counterexample_to_the_unqualified_person_rule soul rational independent person reason union subsistence
  exact ⟨⟨realHumanity christ soul flesh constitution reason body, ⟨soul, flesh, constitution, reason, body⟩⟩, limit⟩

/-- III.10. Fulgentius assigns both births to the same subject while distinguishing their parent, their respect, and the temporal character of the human birth. SCTA pl-l3d10c2-d1e151. -/
theorem the_two_natural_births_of_one_son_distinguish_his_parents_and_the_respects_of_his_birth {Person Birth : Type}
    (son father mary : Person)
    (eternal temporal : Birth)
    (subject parent : Birth → Person)
    (inTime : Birth → Prop)
    (first : subject eternal = son ∧ parent eternal = father)
    (second : subject temporal = son ∧ parent temporal = mary)
    (parents : father ≠ mary)
    (chronology : ¬ inTime eternal ∧ inTime temporal) :
    (subject eternal = subject temporal ∧ parent eternal ≠ parent temporal) ∧ (eternal ≠ temporal ∧ ¬ (∀ x y, subject x = subject y → inTime x = inTime y)) := by
  have same := first.1.trans second.1.symm
  have differing : parent eternal ≠ parent temporal := fun h => parents (first.2.symm.trans (h.trans second.2))
  constructor
  · exact ⟨same,differing⟩
  · exact ⟨fun eq => chronology.1 (eq ▸ chronology.2),fun universal => chronology.1 ((universal eternal temporal same) ▸ chronology.2)⟩

/-- III.10. Hilary’s interpretation of the possessive in John 17:1 distinguishes the proper Son named by origin from the many also called children. In the full passage the centurion’s confession concurs with the prayer. SCTA pl-l3d10c2-d1e182. -/
theorem hilarys_contrast_between_your_son_and_the_many_called_children_requires_a_proper_ground_beyond_the_shared_title {Person Origin : Type}
    (christ believer : Person)
    (naturalBirth adoption : Origin)
    (calledSon : Person → Prop)
    (basis : Person → Origin)
    (prayer : calledSon christ)
    (others : calledSon believer)
    (proper : basis christ = naturalBirth)
    (received : basis believer = adoption)
    (distinct : naturalBirth ≠ adoption) :
    (calledSon christ ∧ calledSon believer ∧ basis christ ≠ basis believer) ∧ ¬ (∀ p q, calledSon p → calledSon q → basis p = basis q) := by
  have grounds : basis christ ≠ basis believer := fun eq => distinct (proper.symm.trans (eq.trans received))
  exact ⟨⟨prayer,others,grounds⟩,fun universal => grounds (universal christ believer prayer others)⟩

/-- III.10. The antecedent of Augustine’s question is grace in the Father’s love for his Son as mediator. The natural sonship and the grace of the personal union can therefore be affirmed together. SCTA pl-l3d10c2-d1e197, pl-l3d10c2-d1e221. -/
theorem augustines_question_on_the_fathers_love_refers_to_grace_in_the_mediator_without_making_the_son_adopted {Time : Type}
    (sonAt : Time → Prop)
    (isAdopted receivedUnion mediatesAsHuman isLovedAsMediator : Prop)
    (abiding : ∀ t, sonAt t)
    (priorNonson : isAdopted → ∃ t, ¬ sonAt t)
    (assumption : receivedUnion)
    (office : receivedUnion → mediatesAsHuman)
    (love : mediatesAsHuman → isLovedAsMediator) :
    (mediatesAsHuman ∧ isLovedAsMediator) ∧ (receivedUnion ∧ ¬ isAdopted) ∧ ¬ (isLovedAsMediator → isAdopted) := by
  have earlier := perpetual_sonship_excludes_adoption_without_excluding_the_grace_of_union sonAt isAdopted receivedUnion abiding priorNonson assumption
  have mediator := office earlier.1
  have loved := love mediator
  exact ⟨⟨mediator,loved⟩,⟨earlier.1,earlier.2.1⟩,fun inference => earlier.2.1 (inference loved)⟩

/-- III.10. In the original paragraph Ambrose confronts the claim that the Son was made from nothing by the agency of the one through whom all such things were made. He places the two modes of sonship in this argument. SCTA pl-l3d10c2-d1e209. -/
theorem ambroses_argument_against_origin_from_nothing_distinguishes_the_maker_of_all_created_things_from_an_adopted_child {Person : Type}
    (son believer : Person)
    (fromNothing adopted naturalSon : Person → Prop)
    (made : Person → Person → Prop)
    (creator : ∀ p, fromNothing p → made son p)
    (noSelfMaking : ∀ p, ¬ made p p)
    (natural : naturalSon son)
    (adoptive : adopted believer)
    (different : ∀ p, naturalSon p → ¬ adopted p) :
    (naturalSon son ∧ ¬ adopted son ∧ ¬ fromNothing son) ∧ (adopted believer ∧ believer ≠ son) := by
  have uncreated : ¬ fromNothing son := fun claim => noSelfMaking son (creator son claim)
  have free := different son natural
  exact ⟨⟨natural,free,uncreated⟩,adoptive,fun same => free (same ▸ adoptive)⟩

/-- III.10. Augustine explains the singular grace of the personal assumption by the direction of dependence between that assumption and Christ’s human merits. SCTA pl-l3d10c2-d1e197. -/
theorem the_predestined_grace_of_the_union_precedes_the_mediators_merits_in_augustines_exposition_of_john {Moment : Type}
    (union : Moment)
    (humanMerit : Moment → Prop)
    (prior : Moment → Moment → Prop)
    (beginning : ∀ m, humanMerit m → (m = union ∨ prior union m))
    (irreflexive : ∀ t, ¬ prior t t)
    (asymmetric : ∀ t u, prior t u → ¬ prior u t) :
    ¬ (∃ m, humanMerit m ∧ prior m union) := by
  rintro ⟨m,merit,before⟩
  rcases beginning m merit with same | later
  · exact irreflexive union (same ▸ before)
  · exact asymmetric union m later before

end Lombard
