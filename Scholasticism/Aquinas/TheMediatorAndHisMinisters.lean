import Scholasticism.Lombard.CaptivityAndAgentsOfRedemptionArguments
import Scholasticism.Aquinas.WorshipAndMediation
import Scholasticism.Aquinas.TertiaRedemption

namespace Aquinas.TheMediatorAndHisMinisters

/-- III.26.1 arg. 1, s.c., co., ad 1. Moses can stand between the parties and an ordained minister can dispense sacraments on another’s behalf. The two offices depend differently upon the one mediator whose self-offering effects reconciliation. -/
theorem prophetic_prefiguration_and_sacramental_ministry_can_depend_on_one_complete_reconciliation {Person : Type}
    (christ moses priest : Person)
    (perfect assists mediator prefigures dispenses : Person → Prop)
    (passion : perfect christ)
    (unique : ∀ x, perfect x → x = christ)
    (old : prefigures moses)
    (newOffice : dispenses priest)
    (preparation : ∀ x, prefigures x → assists x)
    (ministry : ∀ x, dispenses x → assists x)
    (named : ∀ x, perfect x ∨ assists x → mediator x)
    (former : moses ≠ christ)
    (latter : priest ≠ christ) :
    mediator christ ∧ (mediator moses ∧ ¬ perfect moses) ∧ (mediator priest ∧ ¬ perfect priest) ∧ ¬ (∀ x, mediator x → perfect x) := by
  obtain ⟨main,oldOffice,limited⟩ := Aquinas.WorshipAndMediation.unique_perfect_mediation_admits_ministerial_cooperation christ moses perfect assists mediator passion unique (preparation _ old) named former
  obtain ⟨_,newMediator,minister⟩ := Aquinas.WorshipAndMediation.unique_perfect_mediation_admits_ministerial_cooperation christ priest perfect assists mediator passion unique (ministry _ newOffice) named latter
  exact ⟨main,⟨oldOffice,limited⟩,⟨newMediator,minister⟩,fun all => limited (all _ oldOffice)⟩

/-- III.26.1 arg. 2 and ad 2. Dionysius and Augustine take different respects. Natural rank supplies an interval and Matthew 4 supplies ministry. On the two traits of mortality and beatitude a good angel stands with the divine endpoint. -/
theorem an_angel_can_be_intermediate_in_rank_without_sharing_the_mortality_or_misery_of_the_humans_it_serves {Profile : Type}
    (human angel divine : Profile)
    (rank : Profile → Nat)
    (mortal blessed serves : Profile → Prop)
    (below : rank human < rank angel)
    (above : rank angel < rank divine)
    (humanState : mortal human ∧ ¬ blessed human)
    (angelState : ¬ mortal angel ∧ blessed angel)
    (divineState : ¬ mortal divine ∧ blessed divine)
    (ministry : serves angel) :
    (rank human < rank angel ∧ rank angel < rank divine ∧ serves angel) ∧ ((mortal angel ↔ mortal divine) ∧ (blessed angel ↔ blessed divine)) ∧ ¬ ((mortal angel ↔ mortal human) ∨ (blessed angel ↔ blessed human)) := by
  exact ⟨⟨below,above,ministry⟩,⟨⟨fun h => False.elim (angelState.1 h),fun h => False.elim (divineState.1 h)⟩,⟨fun _ => divineState.2,fun _ => angelState.2⟩⟩,fun h => h.elim (fun same => angelState.1 (same.2 humanState.1)) (fun same => humanState.2 (same.1 angelState.2))⟩

/-- III.26.1 arg. 2 and ad 2. Both the demon and the incarnate Christ have one feature from each endpoint. Their features occur in opposite combinations. The transition in which Christ gives up mortality while retaining blessedness contrasts with abiding miserable immortality. -/
theorem the_two_mixed_profiles_can_point_toward_opposite_ends {Profile : Type}
    (fallen pilgrim passion risen god : Profile)
    (mortal blessed : Profile → Prop)
    (fromHumans : mortal pilgrim ∧ ¬ blessed pilgrim)
    (divine : ¬ mortal god ∧ blessed god)
    (demon : ¬ mortal fallen ∧ ¬ blessed fallen)
    (incarnate : mortal passion ∧ blessed passion)
    (resurrection : ¬ mortal risen ∧ blessed risen) :
    ((mortal passion ↔ mortal pilgrim) ∧ (blessed passion ↔ blessed god)) ∧ ((mortal fallen ↔ mortal god) ∧ (blessed fallen ↔ blessed pilgrim)) ∧ passion ≠ risen ∧ risen ≠ fallen ∧ (blessed risen ∧ ¬ mortal risen) := by
  have bothTrue {x y : Prop} (a : x) (b : y) : x ↔ y := ⟨fun _ => b,fun _ => a⟩
  have bothFalse {x y : Prop} (a : ¬ x) (b : ¬ y) : x ↔ y := ⟨fun h => False.elim (a h),fun h => False.elim (b h)⟩
  exact ⟨⟨bothTrue incarnate.1 fromHumans.1,bothTrue incarnate.2 divine.2⟩,⟨bothFalse demon.1 divine.1,bothFalse demon.2 fromHumans.2⟩,fun eq => resurrection.1 (eq ▸ incarnate.1),fun eq => demon.2 (eq ▸ resurrection.2),resurrection.2,resurrection.1⟩

/-- III.26.1 arg. 3 and ad 3. Read Romans 8 as attributing the believer’s prayer to the Spirit who causes it. The believer is still the petitioner. The equality of the Spirit and Father rules out the interval required in that respect for personal mediation. -/
theorem causing_the_faithful_to_intercede_does_not_make_the_spirit_a_middle_term_in_divine_rank {Act Person Rank : Type}
    (spirit father believer : Person)
    (prayer : Act)
    (speaker : Act → Person)
    (moves : Person → Act → Prop)
    (degree : Person → Rank)
    (between : Person → Person → Prop)
    (groaning : speaker prayer = believer)
    (gift : moves spirit prayer)
    (persons : believer ≠ spirit)
    (equal : degree spirit = degree father)
    (interval : ∀ a b, between a b → degree a ≠ degree b) :
    (∃ a, moves spirit a ∧ speaker a ≠ spirit) ∧ ¬ between spirit father ∧ ¬ (∀ a x, moves x a → speaker a = x) := by
  have notSpeaker : speaker prayer ≠ spirit := fun h => persons (groaning.symm.trans h)
  exact ⟨⟨prayer,gift,notSpeaker⟩,fun h => interval _ _ h equal,fun all => notSpeaker (all _ _ gift)⟩

/-- III.26.1 s.c. and co. First Timothy’s one mediator gives himself as ransom. Second Corinthians describes reconciliation in Christ. The identifying premise concerns the effective self-offering. A servant can cooperate without occupying the position of both offerer and price. -/
theorem the_self_offering_named_after_the_one_mediator_identifies_what_the_minister_does_not_supply {Person : Type}
    (christ father minister : Person)
    (offers : Person → Person → Person → Prop)
    (restores serves : Person → Prop)
    (selfGift : offers christ christ father)
    (efficacy : ∀ x, offers x x father → restores x)
    (proper : ∀ x, restores x → x = christ)
    (distinct : minister ≠ christ)
    (ministry : serves minister) :
    (∃ x y, x = y ∧ offers x y father ∧ restores x) ∧ (serves minister ∧ ¬ offers minister minister father) := by
  obtain ⟨x,y,same,offering⟩ := Aquinas.Tertia.the_one_offerer_can_also_be_the_offering _ christ father offers selfGift
  have effective := efficacy x (by simpa only [← same] using offering)
  exact ⟨⟨x,y,same,offering,effective⟩,⟨ministry,fun h => distinct (proper _ (efficacy _ h))⟩⟩

/-- III.26.2 arg. 2, s.c. and co. Use Lombard III.19 on the identity of divinity to exclude an interval between two deities. Aquinas also excludes bringing the Father’s good as something the Word himself lacks. -/
theorem one_divine_nature_and_one_domain_of_possessions_exclude_transmitting_a_good_as_foreign_to_the_word {Gift Nature Person : Type}
    (father spirit word : Person)
    (divinity : Person → Nature)
    (middle : Nature → Nature → Prop)
    (hasGift : Person → Gift → Prop)
    (one : divinity father = divinity word)
    (three : divinity spirit = divinity word)
    (distinct : ∀ a b, middle a b → a ≠ b)
    (common : ∀ a b g, divinity a = divinity b → hasGift a g → hasGift b g) :
    (¬ middle (divinity word) (divinity father) ∧ ¬ middle (divinity spirit) (divinity word)) ∧ ¬ (∃ g, (hasGift father g ∨ hasGift spirit g) ∧ ¬ hasGift word g) := by
  have f := Lombard.the_words_identity_of_divinity_with_the_father_excludes_a_mediation_between_two_distinct_deities father word divinity middle one distinct
  have s := Lombard.the_words_identity_of_divinity_with_the_father_excludes_a_mediation_between_two_distinct_deities spirit word divinity middle three distinct
  refine ⟨⟨f.1,s.2⟩,?_⟩
  rintro ⟨g,h,no⟩
  exact no (h.elim (common _ _ _ one) (common _ _ _ three))

/-- III.26.2 arg. 2, co. and ad 2. Through the humanity Christ conveys divine commands and gifts and returns satisfaction and intercession. Equality of human nature with the recipients does not imply equality of grace. This removes the supposed symmetry with equality of divinity. -/
theorem sharing_human_nature_leaves_a_distinction_in_grace_and_a_two_way_work_of_mediation {Degree Nature Subject : Type}
    (christ god people : Subject)
    (nature : Subject → Nature)
    (dignity : Subject → Degree)
    (transmits : Subject → Subject → Subject → Prop)
    (priest : Subject → Prop)
    (human : nature christ = nature people)
    (created : nature christ ≠ nature god)
    (preeminence : dignity christ ≠ dignity people)
    (gives : transmits christ god people)
    (returns : transmits christ people god)
    (office : ∀ x, transmits x god people → transmits x people god → priest x) :
    (priest christ ∧ (god,people) ≠ (people,god)) ∧ (christ ≠ god ∧ christ ≠ people) ∧ ¬ (∀ a b, nature a = nature b → dignity a = dignity b) := by
  obtain ⟨⟨shared,divine,others⟩,twoWays⟩ := Aquinas.WorshipAndMediation.human_mediation_combines_distinct_respects_and_two_directions christ god people nature dignity human created preeminence transmits priest gives returns office
  exact ⟨twoWays,⟨divine,others⟩,fun all => preeminence (all _ _ shared)⟩

/-- III.26.2 arg. 1 and ad 1. The objector appeals to the requirement of both natures for the one Christ. John 1 grounds the singular fullness in the Only-begotten. This makes union necessary for his office in the economy while leaving the acts of mediation human. -/
theorem dependence_of_the_singular_fullness_on_the_union_preserves_the_human_ground_of_the_office {Case : Type}
    (joined unjoined : Case)
    (union fullness preeminence office humanAct : Case → Prop)
    (actual : office joined)
    (apart : ¬ union unjoined)
    (service : ∀ c, office c → humanAct c ∧ preeminence c)
    (gift : ∀ c, preeminence c → fullness c)
    (sonship : ∀ c, fullness c → union c) :
    (humanAct joined ∧ union joined) ∧ (¬ fullness unjoined ∧ ¬ office unjoined) ∧ (∀ c, office c → union c) := by
  have implies : ∀ c, office c → union c := fun c h => sonship _ (gift _ (service c h).2)
  exact ⟨⟨(service _ actual).1,implies _ actual⟩,⟨fun h => apart (sonship _ h),fun h => apart (implies _ h)⟩,implies⟩

/-- III.26.2 arg. 3 and ad 3. The objection infers that every contribution to remission must itself be authoritative absolution. The act assigned to the humanity is satisfaction. III.48.6 supplies the common saving effect under its distinct causal descriptions. -/
theorem authoritative_remission_and_human_satisfaction_can_contribute_to_one_reconciliation {Term : Type}
    (divinity humanity peace : Term)
    (moves produces : Term → Term → Prop)
    (byAuthority satisfies : Term → Prop)
    (instrument : moves divinity humanity)
    (satisfaction : satisfies humanity)
    (effect : ∀ x, satisfies x → produces x peace)
    (principal : ∀ x y e, moves x y → produces y e → produces x e)
    (authority : byAuthority divinity)
    (human : ¬ byAuthority humanity) :
    (produces divinity peace ∧ produces humanity peace) ∧ (byAuthority divinity ∧ satisfies humanity) ∧ ¬ (∀ x, produces x peace → byAuthority x) := by
  have both := Aquinas.Tertia.an_instrumental_saving_effect_depends_on_the_principal_agent _ divinity humanity peace moves produces instrument (effect _ satisfaction) principal
  exact ⟨both,⟨authority,satisfaction⟩,fun all => human (all _ both.2)⟩

/-- III.26.1 ad 2. Augustine’s two opposed outcomes are both immortal. The mediator who reconciles leads to union in blessedness. The other intervenes to keep humans from such union. Holding immortality fixed shows exactly why it does not identify the good mediator. -/
theorem leading_to_immortality_does_not_by_itself_distinguish_the_reconciler_from_the_separator {Agent State : Type}
    (reconciler separator : Agent)
    (endOf : Agent → State)
    (immortal blessed : State → Prop)
    (unites : Agent → Prop)
    (resurrection : immortal (endOf reconciler) ∧ blessed (endOf reconciler))
    (misery : immortal (endOf separator) ∧ ¬ blessed (endOf separator))
    (success : unites reconciler)
    (criterion : ∀ x, unites x → blessed (endOf x)) :
    endOf reconciler ≠ endOf separator ∧ (unites reconciler ∧ ¬ unites separator) ∧ ¬ (∀ x, immortal (endOf x) → unites x) := by
  have deathlessMisery := misery.2
  have no : ¬ unites separator := fun h => deathlessMisery (criterion _ h)
  exact ⟨fun eq => deathlessMisery (eq ▸ resurrection.2),⟨success,no⟩,fun all => no (all _ misery.1)⟩

end Aquinas.TheMediatorAndHisMinisters
