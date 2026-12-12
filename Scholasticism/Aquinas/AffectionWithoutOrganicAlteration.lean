import Scholasticism.Aquinas.MoralPassivity

namespace Aquinas.AffectionWithoutOrganicAlteration

/-- I–II.22.3 arg. 1 and ad 1. Dionysius describes Hierotheus’s acquaintance with divine things. Aquinas construes this endurance as affection and union by love, which he distinguishes from an organic alteration. -/
theorem loving_union_with_the_divine_can_ground_the_extended_name_of_passion {Good Person : Type}
    (hierotheus : Person)
    (divine : Good)
    (loves united : Person → Good → Prop)
    (affection bodilyAlteration : Person → Prop)
    (love : loves hierotheus divine)
    (union : ∀ p, loves p divine → united p divine)
    (nameFromLove : ∀ p, united p divine → affection p)
    (incorporealMode : ¬ bodilyAlteration hierotheus) :
    united hierotheus divine ∧ affection hierotheus ∧ ¬ (∀ p, affection p → bodilyAlteration p) := by
  have joins := union _ love
  have aff := nameFromLove _ joins
  exact ⟨joins, aff, fun claim => incorporealMode (claim _ aff)⟩

/-- I–II.22.3 arg. 2 and ad 2. A finite threshold model refutes comparison by strength of agent alone. Its numbers are illustrative. No quantitative law of appetite is attributed to Aquinas. -/
theorem a_stronger_object_can_meet_a_less_susceptible_recipient
    (strong weak highThreshold lowThreshold : Nat)
    (firstStrength : strong = 2)
    (secondStrength : weak = 1)
    (firstThreshold : highThreshold = 3)
    (secondThreshold : lowThreshold = 1) :
    weak < strong ∧ lowThreshold ≤ weak ∧ ¬ highThreshold ≤ strong ∧ ¬ (∀ (a b i j : Nat), a < b → i ≤ a → j ≤ b) := by
  subst strong
  subst weak
  subst highThreshold
  subst lowThreshold
  exact ⟨by decide, by decide, by decide, fun rule => (by decide : ¬ 3 ≤ (2 : Nat)) (rule 1 2 1 3 (by decide) (by decide))⟩

/-- I–II.22.3 s.c., John of Damascus II.22. An impression of good or evil enters the description, so a mistaken impression can still occasion a genuine movement of the sensitive appetite. -/
theorem apprehending_an_apparent_good_can_move_sensitive_appetite_without_its_being_a_real_good {Episode Object : Type}
    (apparent : Object)
    (looksGood actuallyGood : Object → Prop)
    (desire : Episode)
    (movedBy : Episode → Object → Prop)
    (sensory : Episode → Prop)
    (sensitivePassion : Episode → Prop)
    (appearance : looksGood apparent)
    (mistake : ¬ actuallyGood apparent)
    (attraction : movedBy desire apparent)
    (appetite : sensory desire)
    (account : ∀ e g, sensory e → movedBy e g → looksGood g → sensitivePassion e) :
    sensitivePassion desire ∧ ¬ (∀ e g, sensitivePassion e → movedBy e g → actuallyGood g) := by
  have passion := account _ _ appetite attraction appearance
  exact ⟨passion, fun claim => mistake (claim _ _ passion attraction)⟩

/-- I–II.22.3 co. A bodily change may accompany a human act of will. An instance of coexistence cannot turn organic change into an intrinsic requirement of intellectual willing. -/
theorem requiring_an_organic_change_and_happening_alongside_one_have_different_extensions {Act Power : Type}
    (will sensitive : Power)
    (act : Act)
    (organRequired properPassion : Power → Prop)
    (exercise : Act → Power → Prop)
    (accompanied : Act → Prop)
    (intellectual : ¬ organRequired will)
    (organic : organRequired sensitive)
    (proper : ∀ f, properPassion f → organRequired f)
    (volition : exercise act will)
    (concurrent : accompanied act) :
    organRequired sensitive ∧ ¬ properPassion will ∧ ¬ (∀ a f, exercise a f → accompanied a → organRequired f) := by
  obtain ⟨organ, noProper⟩ := Aquinas.MoralPassivity.proper_passion_requires_an_organic_change organRequired properPassion will sensitive intellectual organic proper
  exact ⟨organ, noProper, fun claim => intellectual (claim _ _ volition concurrent)⟩

/-- I–II.22.3 arg. 3 and ad 3. Augustine compares punishment and assistance to their human counterparts. A similarity in what is done can warrant familiar language, even where the emotional infirmity is absent. -/
theorem the_angel_can_bring_about_an_effect_named_from_human_passion_without_the_corresponding_distress {Agent : Type}
    (angel : Agent)
    (punishes aids angry distressed : Agent → Prop)
    (receivesAngerName receivesMercyName : Agent → Prop)
    (sentence : punishes angel)
    (aid : aids angel)
    (withoutAnger : ¬ angry angel)
    (withoutDistress : ¬ distressed angel)
    (firstLikeness : ∀ a, punishes a → receivesAngerName a)
    (secondLikeness : ∀ a, aids a → receivesMercyName a) :
    (receivesAngerName angel ∧ receivesMercyName angel) ∧ ¬ (∀ a, receivesAngerName a → angry a) ∧ ¬ (∀ a, receivesMercyName a → distressed a) := by
  have first := firstLikeness _ sentence
  have second := secondLikeness _ aid
  exact ⟨⟨first, second⟩, fun claim => withoutAnger (claim _ first), fun claim => withoutDistress (claim _ second)⟩

/-- I–II.22.3 arg. 1 and ad 1, with Leonine VI p. 171, apparatus α. The variant faciens supplies an active description. It cannot alone yield the receptive premise supplied by the printed patiens in the objection. -/
theorem doing_an_act_and_undergoing_an_affection_require_different_warrants {Person : Type}
    (performer mystic : Person)
    (performs experiences : Person → Prop)
    (deed : performs performer)
    (countercase : ¬ experiences performer)
    (union : experiences mystic) :
    (∃ p, performs p ∧ ¬ experiences p) ∧ performer ≠ mystic ∧ ¬ (∀ p, performs p → experiences p) := by
  exact ⟨⟨_, deed, countercase⟩, fun eq => countercase (eq ▸ union), fun claim => countercase (claim _ deed)⟩

end Aquinas.AffectionWithoutOrganicAlteration
