import Scholasticism.Aquinas.WorshipAndMediation
import Scholasticism.Aquinas.TertiaRedemption

namespace Aquinas.ImagesContactAndPersonalVeneration

/-- III.25.3 arg. 2, s.c., co. and ad 2. Reapply the account of relative honor to Christ. Treating the image itself as divine and giving divine honor to a creature depicted in it are separate defects in the argument from outward resemblance. -/
theorem the_reference_of_an_image_distinguishes_christian_honor_from_the_two_idolatrous_uses {Image Person : Type}
    (icon idol : Image)
    (christ creature : Person)
    (prototype : Image → Person)
    (latria : Person → Prop)
    (relative intrinsic : Image → Prop)
    (word : prototype icon = christ)
    (other : prototype idol = creature)
    (worship : latria christ)
    (notGod : ¬ latria creature)
    (refers : ∀ i, relative i ↔ latria (prototype i))
    (wood : ¬ intrinsic icon) :
    (relative icon ∧ ¬ intrinsic icon) ∧ ¬ relative idol ∧ ¬ (∀ i, relative i → intrinsic i) := by
  have holy := Aquinas.WorshipAndMediation.relative_honour_of_an_image_follows_its_prototype icon christ prototype latria relative intrinsic word worship refers wood
  refine ⟨holy, ?_, fun all => holy.2 (all _ holy.1)⟩
  intro h
  have reached := (refers idol).1 h
  rw [other] at reached
  exact notGod reached

/-- III.25.3 arg. 1 and ad 1. Read the command with its clauses on strange gods and serving the image. An image can represent the Incarnate according to what is visible without representing the divine nature as bodily. -/
theorem a_visible_human_likeness_of_the_word_does_not_require_a_bodily_likeness_of_divinity {Image Nature Person : Type}
    (likeness : Image)
    (humanity divinity : Nature)
    (christ : Person)
    (visible : Nature → Prop)
    (portrays : Image → Nature → Prop)
    (assumedBy : Nature → Person → Prop)
    (imageOf : Image → Person → Prop)
    (seen : portrays likeness humanity)
    (incarnate : assumedBy humanity christ)
    (incorporeal : ¬ visible divinity)
    (limit : ∀ i n, portrays i n → visible n)
    (personal : ∀ i n a, portrays i n → assumedBy n a → imageOf i a) :
    imageOf likeness christ ∧ ¬ portrays likeness divinity ∧ humanity ≠ divinity := by
  exact ⟨personal _ _ _ seen incarnate, fun h => incorporeal (limit _ _ h), fun eq => incorporeal (eq ▸ limit _ _ seen)⟩

/-- III.25.3 arg. 3 and ad 3. On the legitimate grounds of honor, a rational image can command esteem in its own right. A panel lacks that ground. Hence a comparison on degrees of likeness alone cannot settle which uses risk confusion with personal veneration. -/
theorem a_rational_likeness_has_a_possible_personal_reference_absent_from_a_painted_surface {Bearer : Type}
    (person panel : Bearer)
    (likeness ownGround rational : Bearer → Prop)
    (rImage : likeness person)
    (pImage : likeness panel)
    (personal : ownGround person)
    (inert : ¬ rational panel)
    (eligibility : ∀ b, ownGround b → rational b) :
    (∃ b, likeness b ∧ ownGround b) ∧ (∃ b, likeness b ∧ ¬ ownGround b) ∧ person ≠ panel := by
  have no : ¬ ownGround panel := fun h => inert (eligibility _ h)
  exact ⟨⟨person,rImage,personal⟩,⟨panel,pImage,no⟩,fun eq => no (eq ▸ personal)⟩

/-- III.25.3 arg. 4 and ad 4. Paul’s two modes of transmission refute the inference from absence of a written prescription once oral apostolic transmission of the particular practice is granted. The rule alone does not identify it. -/
theorem the_apostolic_rule_on_oral_teaching_requires_a_further_premise_identifying_the_practice {Practice : Type}
    (images other : Practice)
    (written oral received binding : Practice → Prop)
    (handedOn : oral images)
    (unwritten : ¬ written images)
    (paul : ∀ x, written x ∨ oral x → received x)
    (hold : ∀ x, received x → binding x)
    (comparison : ¬ written other ∧ ¬ binding other) :
    binding images ∧ ¬ (∀ x, binding x → written x) ∧ ¬ (∀ x, ¬ written x → binding x) := by
  have yes := hold _ (paul _ (Or.inr handedOn))
  exact ⟨yes,fun onlyWritten => unwritten (onlyWritten _ yes),fun automatic => comparison.2 (automatic _ comparison.1)⟩

/-- III.25.4 arg. 2, arg. 3, co., ad 2 and ad 3. The cross and the original nail share contact. A cross-shaped replica represents Christ crucified, while the likeness of a nail need have neither relation. The original cross has both grounds. -/
theorem the_cross_and_the_nails_separate_representation_from_historical_contact {Object : Type}
    (cross sign nail copyOfNail : Object)
    (depicts touched revered : Object → Prop)
    (shape : depicts cross)
    (passion : touched cross)
    (effigy : depicts sign)
    (later : ¬ touched sign)
    (originalNail : touched nail)
    (noShape : ¬ depicts nail)
    (copy : ¬ depicts copyOfNail ∧ ¬ touched copyOfNail)
    (grounds : ∀ x, revered x ↔ depicts x ∨ touched x) :
    (revered cross ∧ revered sign ∧ cross ≠ sign) ∧ revered nail ∧ ¬ revered copyOfNail ∧ ¬ (∀ x, revered x → depicts x) := by
  have rel := Aquinas.WorshipAndMediation.a_replica_can_share_representation_without_sharing_contact cross sign depicts touched revered shape passion effigy later (fun x h => (grounds x).2 h)
  have original := (grounds nail).2 (Or.inr originalNail)
  refine ⟨rel.2,original,?_,fun all => noShape (all _ original)⟩
  intro h
  exact ((grounds _).1 h).elim copy.1 copy.2

/-- III.25.4 arg. 1 and ad 1. Wisdom 2 frames the intention of humiliation. Colossians 2 and 1 Corinthians 1 supply the saving effect. An instrument of intended dishonor can thus be the sign of a triumph without turning the intended insult into a ground of praise. -/
theorem intending_the_shame_of_the_cross_and_honoring_its_saving_effect_concern_different_respects {Instrument Respect : Type}
    (cross : Instrument)
    (disgrace victory : Respect)
    (intended accomplished : Instrument → Respect → Prop)
    (abhorrent praised : Respect → Prop)
    (intention : intended cross disgrace)
    (effect : accomplished cross victory)
    (shame : abhorrent disgrace)
    (triumph : praised victory)
    (opposites : ∀ r, abhorrent r → ¬ praised r) :
    (intended cross disgrace ∧ ¬ praised disgrace) ∧ (accomplished cross victory ∧ praised victory) ∧ disgrace ≠ victory := by
  have no := opposites _ shame
  exact ⟨⟨intention,no⟩,⟨effect,triumph⟩,fun eq => no (eq ▸ triumph)⟩

/-- III.25.4 s.c. and co. The grammatical address is to the cross. Its reference qua sign identifies the personal object of hope and petition. Neither an independent power of wood nor a personal union of the cross is required. -/
theorem addressing_the_cross_in_the_hymn_can_direct_the_prayer_to_the_crucified {Person Prayer Sign : Type}
    (petition : Prayer)
    (cross : Sign)
    (christ : Person)
    (address : Prayer → Sign)
    (signifies : Sign → Person)
    (recipient : Prayer → Person)
    (trusted : Person → Prop)
    (hypostaticallyUnited : Sign → Prop)
    (hymn : address petition = cross)
    (figure : signifies cross = christ)
    (personal : ∀ p, recipient p = signifies (address p))
    (hope : trusted christ)
    (noUnion : ¬ hypostaticallyUnited cross) :
    recipient petition = christ ∧ trusted (recipient petition) ∧ ¬ hypostaticallyUnited (address petition) := by
  have same : recipient petition = christ := (personal _).trans ((congrArg signifies hymn).trans figure)
  exact ⟨same,same ▸ hope,hymn ▸ noUnion⟩

/-- III.25.5 arg. 1 and ad 1. Bathsheba sits on a throne beside Solomon. The outward use of a royal seat attests a shared form of distinction. A model with ranked offices makes the missing equality premise explicit. -/
theorem similar_royal_honors_need_not_be_equal_in_degree_or_in_kind {Person : Type}
    (king mother : Person)
    (rank : Person → Nat)
    (enthroned : Person → Prop)
    (seats : enthroned king ∧ enthroned mother)
    (degrees : rank mother < rank king) :
    (∃ x y, enthroned x ∧ enthroned y ∧ rank x ≠ rank y) ∧ ¬ (∀ x y, enthroned x → enthroned y → rank x = rank y) := by
  have distinct := Nat.ne_of_lt degrees
  exact ⟨⟨mother,king,seats.2,seats.1,distinct⟩,fun all => distinct (all _ _ seats.2 seats.1)⟩

/-- III.25.5 arg. 2–3, s.c., co. and replies. Give the mother honor because of her son, while she herself is its created rational recipient. The Son receives latria and Mary hyperdulia. The inference from relation, even intimate relation, to equality of worship therefore fails. -/
theorem filial_reference_need_not_transfer_the_kind_of_worship_due_to_the_son {Person : Type}
    (mary son : Person)
    (divine latria mother hyperdulia : Person → Prop)
    (becauseOf : Person → Person → Prop)
    (created : ¬ divine mary)
    (reserved : ∀ a, latria a → divine a)
    (maternity : mother mary)
    (preeminence : ∀ a, mother a → hyperdulia a)
    (filial : becauseOf mary son)
    (word : latria son) :
    hyperdulia mary ∧ ¬ latria mary ∧ ¬ (∀ a b, becauseOf a b → latria b → latria a) := by
  obtain ⟨higher,no⟩ := Aquinas.WorshipAndMediation.preeminent_honour_for_mary_preserves_the_limit_of_latria mary divine latria mother hyperdulia created reserved maternity preeminence
  exact ⟨higher,no,fun transfer => no (transfer _ _ filial word)⟩

/-- III.25.6 arg. 2, s.c., co. and ad 2. Relative to the saint remembered, the body merits fitting honor while sensation is absent. The premise of future resurrection can attach to this body. It remains a counterinstance to requiring present sensation of every honored object. -/
theorem memorial_honor_of_a_saints_body_has_no_need_of_sensation_in_the_remains {Object Person : Type}
    (saint : Person)
    (body : Object)
    (esteemed : Person → Prop)
    (relic remembers : Object → Person → Prop)
    (honored raised feels : Object → Prop)
    (affection : esteemed saint)
    (remains : relic body saint)
    (memorial : ∀ i a, relic i a → remembers i a)
    (extension : ∀ i a, esteemed a → remembers i a → honored i)
    (promise : raised body)
    (dead : ¬ feels body) :
    (remembers body saint ∧ honored body ∧ raised body) ∧ ¬ (∀ i, honored i → feels i) := by
  obtain ⟨⟨rem,hon⟩,future⟩ := Aquinas.WorshipAndMediation.honour_in_memory_of_a_saint_can_extend_to_the_body saint body esteemed relic remembers honored raised affection remains memorial extension promise
  exact ⟨⟨rem,hon,future⟩,fun all => dead (all _ hon)⟩

/-- III.25.6 arg. 1 and ad 1. Vigilantius’s comparison considers like external gestures. Jerome’s distinction turns on whether the dead servant or God receives divine worship. An identical outward gesture does not determine that recipient. -/
theorem outwardly_similar_acts_at_a_tomb_can_differ_in_the_recipient_of_divine_worship {Act Gesture Person : Type}
    (christian pagan : Act)
    (martyr god : Person)
    (gesture : Act → Gesture)
    (ultimate : Act → Person)
    (honors : Act → Person → Prop)
    (outward : gesture christian = gesture pagan)
    (commemorates : honors christian martyr)
    (worship : ultimate christian = god)
    (deifies : ultimate pagan = martyr)
    (creature : god ≠ martyr) :
    (honors christian martyr ∧ ultimate christian ≠ martyr) ∧ ¬ (∀ x y, gesture x = gesture y → ultimate x = ultimate y) := by
  have distinct : ultimate christian ≠ martyr := fun h => creature (worship.symm.trans h)
  exact ⟨⟨commemorates,distinct⟩,fun all => distinct ((all _ _ outward).trans deifies)⟩

/-- III.25.6 arg. 3 and ad 3. Track the matter of a saint and its animation by the soul before death, in the intervening state and upon reunion. The promised reunion of this matter does not require the corpse to retain the form of the living body. -/
theorem material_continuity_through_death_is_compatible_with_loss_of_the_living_form {Matter State : Type}
    (alive dead risen : State)
    (matter : State → Matter)
    (animated : State → Prop)
    (continuity : matter alive = matter dead)
    (restored : matter dead = matter risen)
    (before : animated alive)
    (loss : ¬ animated dead)
    (after : animated risen) :
    (matter alive = matter risen ∧ animated alive ∧ animated risen) ∧ dead ≠ alive ∧ dead ≠ risen ∧ ¬ (∀ x y, matter x = matter y → (animated x ↔ animated y)) := by
  refine ⟨⟨continuity.trans restored,before,after⟩,fun eq => loss (eq ▸ before),fun eq => loss (eq ▸ after),?_⟩
  intro all
  exact loss ((all _ _ continuity).1 before)

/-- III.25.6 ad 3 read with III.50.5 co. and ad 2. For a saint the consideration here is continuity of matter across loss of living form. Aquinas gives the additional premise of the abiding hypostasis of the Word in Christ. The shared change in animation does not decide that extra question. -/
theorem the_relic_comparison_with_christ_requires_a_further_premise_about_personal_subsistence {Bearer Matter State : Type}
    (christAlive christDead saintAlive saintDead : State)
    (subject : State → Bearer)
    (matter : State → Matter)
    (animated : State → Prop)
    (word : subject christAlive = subject christDead)
    (living : animated christAlive)
    (died : ¬ animated christDead)
    (sameMatter : matter saintAlive = matter saintDead)
    (humanLife : animated saintAlive)
    (humanDeath : ¬ animated saintDead) :
    (subject christAlive = subject christDead ∧ christAlive ≠ christDead) ∧ (matter saintAlive = matter saintDead ∧ saintAlive ≠ saintDead) ∧ ¬ (∀ x y, subject x = subject y → (animated x ↔ animated y)) := by
  have hyp := Aquinas.Tertia.one_hypostasis_can_persist_across_the_loss_of_living_organization _ _ christAlive christDead subject animated word living died
  exact ⟨hyp,⟨sameMatter,fun eq => humanDeath (eq ▸ humanLife)⟩,fun all => died ((all _ _ hyp.1).1 living)⟩

/-- III.25.6 co. Aquinas adds divine action in the presence of relics to the argument from memory and resurrection. Its evidential force as a divine honor needs his interpretive premise. The place where the sign occurs supplies no premise of an autonomous power in the remains. -/
theorem a_miracle_at_the_relics_and_the_agent_to_whom_the_source_ascribes_the_act {Event Person Site : Type}
    (sign : Event)
    (relic : Site)
    (god : Person)
    (place : Event → Site)
    (agent : Event → Person)
    (attests : Event → Site → Prop)
    (inItsOwnPower : Site → Prop)
    (presence : place sign = relic)
    (divineAction : agent sign = god)
    (witness : ∀ e, agent e = god → attests e (place e))
    (material : ¬ inItsOwnPower relic) :
    (∃ e, place e = relic ∧ agent e = god ∧ attests e relic) ∧ ¬ (∀ e s, attests e s → inItsOwnPower s) := by
  have here : attests sign relic := presence ▸ witness _ divineAction
  exact ⟨⟨sign,presence,divineAction,here⟩,fun all => material (all _ _ here)⟩

end Aquinas.ImagesContactAndPersonalVeneration
