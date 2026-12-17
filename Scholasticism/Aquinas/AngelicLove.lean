import Scholasticism.Aquinas.AngelicKnowledge

namespace Aquinas.Prima

/-- ST I.59.1. Intellectual appetite. -/
theorem intellectual_appetite_in_angels
    (E : Type)
    (angel knowsUniversal inclinedToUniversal hasWill : E → Prop)
    (intellect : ∀ x, angel x → knowsUniversal x)
    (appetite : ∀ x, knowsUniversal x → inclinedToUniversal x)
    (will : ∀ x, inclinedToUniversal x → hasWill x)
    : ∀ x, angel x → hasWill x := fun x h => will x (appetite x (intellect x h))

/-- ST I.59.2. Knowing and tending toward another. -/
theorem different_formal_directions_of_intellect_and_will
    (E F : Type)
    (intellect will : E)
    (direction : E → F)
    (receptive outward : F)
    (knowledge : direction intellect = receptive)
    (desire : direction will = outward)
    (difference : receptive ≠ outward)
    : intellect ≠ will := fun h => difference (knowledge.symm.trans ((congrArg direction h).trans desire))

/-- ST I.59.3. Choice among particular goods. -/
theorem universal_judgment_allows_choice_of_particular_goods
    (E F : Type)
    (angel : E)
    (intellectual deliberatesFreely : E → Prop)
    (openTo : E → F → Prop)
    (mind : intellectual angel)
    (universality : ∀ x, intellectual x → ∃ a b, a ≠ b ∧ openTo x a ∧ openTo x b)
    (choice : ∀ x a b, a ≠ b → openTo x a → openTo x b → deliberatesFreely x)
    : deliberatesFreely angel := by
  obtain ⟨a, b, distinct, first, second⟩ := universality angel mind
  exact choice angel a b distinct first second

/-- ST I.59.4. The division proper to sensitive appetite. -/
theorem sensitive_divisions_do_not_divide_intellectual_appetite
    (E F : Type)
    (angel : E)
    (sensitive : F → Prop)
    (belongsTo : F → E → Prop)
    (irascibleOrConcupiscible : F → Prop)
    (particular : ∀ a, irascibleOrConcupiscible a → sensitive a)
    (spiritual : ∀ a, sensitive a → ¬ belongsTo a angel)
    : ∀ a, irascibleOrConcupiscible a → ¬ belongsTo a angel := fun a h => spiritual a (particular a h)

/-- ST I.60.1. Natural love in the will. -/
theorem natural_love_in_an_intellectual_nature
    (E : Type)
    (angel intellectual naturalInclination naturalLove : E → Prop)
    (nature : ∀ x, angel x → intellectual x ∧ naturalInclination x)
    (mode : ∀ x, intellectual x → naturalInclination x → naturalLove x)
    : ∀ x, angel x → naturalLove x := fun x h => mode x (nature x h).1 (nature x h).2

/-- ST I.60.2. What is natural in elective love. -/
theorem natural_love_of_the_end_grounds_elective_love
    (E F : Type)
    (angel : E)
    (chosenMeans naturalEnd : E → F → Prop)
    (toward : F → F → Prop)
    (choice : ∃ m, chosenMeans angel m)
    (direction : ∀ x m, chosenMeans x m → ∃ e, naturalEnd x e ∧ toward m e)
    : ∃ e m, naturalEnd angel e ∧ chosenMeans angel m ∧ toward m e := by
  obtain ⟨m, selected⟩ := choice
  obtain ⟨e, fixed, serves⟩ := direction angel m selected
  exact ⟨e, m, fixed, selected, serves⟩

/-- ST I.60.3. Self-love as willing a good for oneself. -/
theorem self_love_in_natural_and_chosen_goods
    (E F : Type)
    (a : E)
    (natural chosen goodFor : F → E → Prop)
    (wants : E → F → Prop)
    (inclination : ∀ g, natural g a → wants a g ∧ goodFor g a)
    (election : ∀ g, chosen g a → wants a g ∧ goodFor g a)
    : ∀ g, natural g a ∨ chosen g a → wants a g ∧ goodFor g a := fun g h => h.elim (inclination g) (election g)

/-- ST I.60.4. Love of another according to common nature. -/
theorem natural_love_by_community_of_nature
    (E F : Type)
    (a b : E)
    (commonNature : F)
    (shares : E → F → Prop)
    (lovesUnder : E → E → F → Prop)
    (first : shares a commonNature)
    (second : shares b commonNature)
    (unity : ∀ x y n, shares x n → shares y n → lovesUnder x y n)
    : lovesUnder a b commonNature := unity a b commonNature first second

/-- ST I.60.5. Priority of God in natural love. -/
theorem the_universal_good_precedes_private_good_in_natural_love
    (E F : Type)
    (a god : E)
    (commonGood : F)
    (privateGood : E → F)
    (embracedBy : E → F → Prop)
    (belongsTo : F → E → Prop)
    (prefers : E → F → F → Prop)
    (participation : embracedBy a commonGood)
    (universal : belongsTo commonGood god)
    (priority : ∀ x g, embracedBy x g → belongsTo g god → prefers x g (privateGood x))
    : prefers a commonGood (privateGood a) := priority a commonGood participation universal

/-- ST I.61.1. Angels are created. -/
theorem angelic_being_is_received_from_god
    (E : Type)
    (god : E)
    (angel subsistent participated : E → Prop)
    (receivedFrom : E → E → Prop)
    (creature : ∀ a, angel a → a ≠ god)
    (own : ∀ a, subsistent a → a = god)
    (alternatives : ∀ a, subsistent a ∨ participated a)
    (source : ∀ a, participated a → receivedFrom a god)
    : ∀ a, angel a → receivedFrom a god := fun a h => participated_existence_has_a_first_source E god subsistent participated receivedFrom own alternatives source a (creature a h)

/-- ST I.61.2. The beginning of angelic existence. -/
theorem angels_are_not_beginningless
    (E : Type)
    (god : E)
    (angel eternal : E → Prop)
    (revelation : ∀ x, eternal x → x = god)
    (created : ∀ x, angel x → x ≠ god)
    : ∀ x, angel x → ¬ eternal x := fun x h always => created x h (revelation x always)

/-- ST I.61.3. The probable simultaneity of creation. -/
theorem co_creation_on_the_hypothesis_of_an_integral_whole
    (E T : Type)
    (angelic bodily : E)
    (createdAt : E → T)
    (partOfWorld : E → Prop)
    (first : T)
    (parts : partOfWorld angelic ∧ partOfWorld bodily)
    (integral : ∀ x, partOfWorld x → createdAt x = first)
    : createdAt angelic = createdAt bodily := (integral angelic parts.1).trans (integral bodily parts.2).symm

/-- ST I.61.4. The original place of angels. -/
theorem the_highest_place_as_a_sign_of_governance
    (E F : Type)
    (angel : E)
    (highest : F)
    (presides : E → Prop)
    (appropriateAt : E → F → Prop)
    (signOfAuthority : F → Prop)
    (hierarchy : presides angel)
    (sign : signOfAuthority highest)
    (fitting : ∀ a p, presides a → signOfAuthority p → appropriateAt a p)
    : appropriateAt angel highest := fitting angel highest hierarchy sign

end Aquinas.Prima
