import Scholasticism.Aquinas.MoralEssenceOfGrace
import Scholasticism.Aquinas.TheGoodOfExistenceAndTheFaultOfTheSinner
import Scholasticism.Aquinas.ContinuingAidAndPerseveranceToTheEnd

namespace Aquinas.DivineFavorTheGiftAndItsSubject

/-- I-II.110.1, arg. 1. Genesis 39:21 reports both God’s gift and the warden’s favor. The objector transfers the attitude of a human patron to divine favor. -/
theorem josephs_favor_with_the_warden_does_not_alone_decide_the_causal_order_of_divine_favor
    {A P : Type}
    (warden god : A)
    (joseph : P)
    (favors causesGood : A → P → Prop)
    (acceptance : favors warden joseph)
    (response : ¬ causesGood warden joseph)
    (divineFavor : favors god joseph)
    (transfer : ∀ a b p, favors a p → favors b p → ¬ causesGood a p → ¬ causesGood b p) :
    ¬ causesGood god joseph := transfer warden god joseph acceptance divineFavor response

/-- I-II.110.1, ad 1. The Prima’s causal asymmetry explains why the presence of the beloved good has opposite explanatory directions for the warden and for God. -/
theorem the_loved_good_in_joseph_can_explain_the_wardens_favor_and_itself_be_an_effect_of_divine_love
    {K : Type}
    (goodInJoseph humanFavor divineLove : K)
    (explains : K → K → Prop)
    (warden : explains goodInJoseph humanFavor)
    (gift : explains divineLove goodInJoseph)
    (asymmetric : ∀ a b, explains a b → ¬ explains b a) :
    (explains goodInJoseph humanFavor ∧ explains divineLove goodInJoseph) ∧ ¬ explains goodInJoseph divineLove := by
  have directions := Aquinas.Prima.human_affection_can_follow_an_appraisal_while_divine_love_explains_the_created_goodness_it_bestows K goodInJoseph humanFavor divineLove goodInJoseph explains warden gift asymmetric
  exact ⟨⟨directions.1,directions.2.1⟩,directions.2.2⟩

/-- I-II.110.1, arg. 2. Deuteronomy 30 calls God the hearer’s life. Inferring the absence of a created form requires transferring the immediacy of soul as form to God as giver. -/
theorem the_life_of_the_body_and_the_life_of_the_soul_count_as_immediate_in_the_same_way_only_under_an_extra_analogy
    {S : Type}
    (embodied spiritual : S)
    (immediateForm intermediateGift : S → Prop)
    (body : immediateForm embodied)
    (transfer : immediateForm embodied → immediateForm spiritual)
    (excludes : ∀ s, immediateForm s → ¬ intermediateGift s) :
    ¬ intermediateGift spiritual := excludes spiritual (transfer body)

/-- I-II.110.1, ad 2. Aquinas distinguishes the agent that produces a form from the form by which the recipient is qualified. The soul’s immediate formal causation of bodily life does not exclude such a form in spiritual life. -/
theorem an_efficient_agent_can_give_a_form_that_immediately_informs_its_subject
    {A F S : Type}
    (giver : A)
    (formOfLife : F)
    (soul : S)
    (produces : A → F → Prop)
    (informs : F → S → Prop)
    (givesLife : A → S → Prop)
    (gift : produces giver formOfLife)
    (reception : informs formOfLife soul)
    (mediation : ∀ a f s, produces a f → informs f s → givesLife a s) :
    givesLife giver soul ∧ (∃ f, produces giver f ∧ informs f soul) := ⟨mediation giver formOfLife soul gift reception,⟨formOfLife,gift,reception⟩⟩

/-- I-II.110.1, arg. 3. The argument from Romans 1:7 and Psalm 31:2 restricts the word to remission and treats remission as wholly extrinsic. The reply will qualify both restrictions. -/
theorem a_special_gloss_of_grace_as_remission_entails_only_nonimputation_if_two_further_restrictions_are_assumed
    {G : Type}
    (graceInGreeting : G)
    (remission nonimputed changeInRecipient : G → Prop)
    (gloss : remission graceInGreeting)
    (psalm : ∀ g, remission g → nonimputed g)
    (exclusivity : ∀ g, nonimputed g → ¬ changeInRecipient g) :
    nonimputed graceInGreeting ∧ ¬ changeInRecipient graceInGreeting := by
  have p := psalm graceInGreeting gloss
  exact ⟨p,exclusivity graceInGreeting p⟩

/-- I-II.110.1, ad 3. Augustine’s Retractions distinguishes a special use of the term from grace generally, which also includes peace and reconciliation. Aquinas separately holds that remission itself effects a change within the person. -/
theorem the_special_meaning_of_grace_in_pauls_greeting_can_include_remission_without_exhausting_general_grace
    {G : Type}
    (remission reconciliation : G)
    (inGreeting generalGrace isRemission inwardEffect : G → Prop)
    (special : inGreeting remission ∧ isRemission remission)
    (included : ∀ g, inGreeting g → generalGrace g)
    (peace : generalGrace reconciliation ∧ ¬ isRemission reconciliation)
    (pardon : ∀ g, isRemission g → inwardEffect g) :
    (generalGrace remission ∧ inwardEffect remission) ∧ ¬ (∀ g, generalGrace g → isRemission g) := ⟨⟨included remission special.1,pardon remission special.2⟩,fun all => peace.2 (all reconciliation peace.1)⟩

/-- I-II.110.1, s. c.. The counterauthority appeals to the change in the transgressor deserted by the light of truth. The inference to grace depends on its application to the soul. -/
theorem loss_of_lights_effect_in_the_recipient_accounts_for_blindness_in_augustines_analogy
    {P : Type}
    (transgressor : P)
    (deserted losesIllumination blind : P → Prop)
    (loss : deserted transgressor)
    (light : ∀ p, deserted p → losesIllumination p)
    (effect : ∀ p, losesIllumination p → blind p) :
    losesIllumination transgressor ∧ blind transgressor := by
  have l := light transgressor loss
  exact ⟨l,effect transgressor l⟩

/-- I-II.110.1, co.. Aquinas distinguishes favor, the freely given good and acknowledgement. The special love theorem supplies a supernatural gift; the cause’s eternity leaves open the time of the effect. -/
theorem favor_gives_rise_to_an_unmerited_good_and_the_gift_to_gratitude_without_making_the_recipient_eternal
    {P : Type}
    (disciple : P)
    (speciallyLoved willsEternal receivesGood hasReasonToThank effectCoeternal : P → Prop)
    (favor : speciallyLoved disciple)
    (will : ∀ p, speciallyLoved p → willsEternal p)
    (giving : ∀ p, willsEternal p → receivesGood p)
    (thanks : ∀ p, receivesGood p → hasReasonToThank p)
    (givenInTime : ¬ effectCoeternal disciple) :
    (receivesGood disciple ∧ hasReasonToThank disciple) ∧ ¬ (∀ p, speciallyLoved p → effectCoeternal p) := by
  have g := Aquinas.MoralEssenceOfGrace.divine_love_produces_a_good_in_the_recipient speciallyLoved willsEternal receivesGood disciple favor will giving
  exact ⟨⟨g,thanks disciple g⟩,fun all => givenInTime (all disciple favor)⟩

/-- I-II.110.2, arg. 1. The objection takes the justifying work of grace to be an efficient action rather than the role of a form. -/
theorem calling_a_quality_an_efficient_agent_on_its_own_subject_would_make_the_subject_act_upon_itself
    {F S : Type}
    (grace : F)
    (soul : S)
    (qualityIn actsUpon : F → S → Prop)
    (selfActs : S → Prop)
    (justifies : actsUpon grace soul)
    (agency : ∀ f s, qualityIn f s → actsUpon f s → selfActs s)
    (excluded : ¬ selfActs soul) :
    ¬ qualityIn grace soul := fun h => excluded (agency grace soul h justifies)

/-- I-II.110.2, ad 1. Being white by whiteness and just by justice illustrate attribution to the subject that has the form. This differs from self-directed efficient agency. -/
theorem justice_makes_its_bearer_just_by_formal_attribution_without_a_second_efficient_action_by_the_bearer
    {S F : Type}
    (soul : S)
    (justice : F)
    (has : S → F → Prop)
    (just selfEfficient : S → Prop)
    (form : has soul justice)
    (predication : ∀ s, has s justice → just s)
    (distinct : ¬ selfEfficient soul) :
    just soul ∧ ¬ (∀ s, has s justice → selfEfficient s) := ⟨predication soul form,fun all => distinct (all soul form)⟩

/-- I-II.110.2, arg. 2. The objection applies the superiority of substance as substance without distinguishing the order of the good participated in. -/
theorem the_ranking_of_grace_above_nature_excludes_a_quality_only_if_all_excellence_is_ranked_by_mode_of_being
    {F : Type}
    (grace soul : F)
    (quality : F → Prop)
    (superior : F → F → Prop)
    (excellence : superior grace soul)
    (singleOrder : ∀ f, quality f → ¬ superior f soul) :
    ¬ quality grace := fun h => singleOrder grace h excellence

/-- I-II.110.2, ad 2. An accident has dependent being in its subject. The object it expresses can exceed the natural operation of that subject. Aquinas presents knowledge as the analogy. -/
theorem a_participated_divine_good_may_exceed_the_soul_in_excellence_while_depending_on_it_as_its_subject
    {F : Type}
    (grace soul : F)
    (inheres moreExcellent lessIndependent : F → F → Prop)
    (participation : moreExcellent grace soul)
    (inherence : inheres grace soul)
    (dependency : ∀ f s, inheres f s → lessIndependent f s) :
    (moreExcellent grace soul ∧ lessIndependent grace soul) ∧ ¬ (∀ f s, moreExcellent f s → ¬ lessIndependent f s) := by
  have d := dependency grace soul inherence
  exact ⟨⟨participation,d⟩,fun all => all grace soul participation d⟩

/-- I-II.110.2, arg. 3. The objection first applies the language of new creation to grace as if to a separately made being. It infers persistence after grace ceases to qualify the person. -/
theorem a_quality_would_have_to_remain_apart_from_its_subject_only_if_its_loss_were_the_annihilation_of_an_independently_created_thing
    {F : Type}
    (grace : F)
    (survivesLoss quality : F → Prop)
    (persistence : survivesLoss grace)
    (dependence : ∀ f, quality f → ¬ survivesLoss f) :
    ¬ quality grace := fun h => dependence grace h persistence

/-- I-II.110.2, ad 3. Boethius and Aristotle supply dependent existence of an accident. Ephesians 2:10 speaks of persons created for good works. The newness is in the qualified subject and presupposes no earlier merit. -/
theorem new_creation_can_designate_a_person_newly_qualified_without_postulating_an_independent_substance_of_grace
    {P F : Type}
    (disciple : P)
    (grace : F)
    (nowHas previouslyHad : P → F → Prop)
    (madeNew priorMerit : P → Prop)
    (change : nowHas disciple grace ∧ ¬ previouslyHad disciple grace)
    (sense : ∀ p f, nowHas p f → ¬ previouslyHad p f → madeNew p)
    (gratuity : ¬ priorMerit disciple) :
    madeNew disciple ∧ ¬ (∀ p, madeNew p → priorMerit p) := by
  have n := sense disciple grace change.1 change.2
  exact ⟨n,fun all => gratuity (all disciple n)⟩

/-- I-II.110.2, s. c.. Psalm 103:15 supplies the oil; the gloss interprets the brightness as divine grace commending holy love. Classifying brightness as a quality is Aquinas’s further inference. -/
theorem the_oil_which_gladdens_the_face_supplies_an_argument_about_quality_through_its_appearance_and_attraction
    {F : Type}
    (grace : F)
    (brightness attractsHolyLove quality : F → Prop)
    (gloss : brightness grace ∧ attractsHolyLove grace)
    (category : ∀ f, brightness f → quality f) :
    quality grace ∧ attractsHolyLove grace := ⟨category grace gloss.1,gloss.2⟩

/-- I-II.110.2, co.. Wisdom 8:1 and ordinary natural inclinations ground a providential analogy. The supernatural quality disposing the subject to act promptly differs from a transient movement occurring in it. -/
theorem a_single_motion_and_an_abiding_quality_are_two_distinct_effects_of_gratuitous_divine_action
    {S E : Type}
    (disciple : S)
    (motion : E)
    (ordered stable hasQuality : S → Prop)
    (movedAt : S → E → Prop)
    (enduringEffect : E → Prop)
    (endOfLife : ordered disciple)
    (parity : ∀ s, ordered s → stable s)
    (form : ∀ s, stable s → ordered s → hasQuality s)
    (actual : movedAt disciple motion ∧ ¬ enduringEffect motion) :
    hasQuality disciple ∧ (∃ e, movedAt disciple e ∧ ¬ enduringEffect e) := by
  have q := Aquinas.MoralEssenceOfGrace.an_abiding_principle_disposes_its_subject_for_supernatural_action ordered stable hasQuality disciple endOfLife parity form
  exact ⟨q,⟨motion,actual⟩⟩

end Aquinas.DivineFavorTheGiftAndItsSubject
