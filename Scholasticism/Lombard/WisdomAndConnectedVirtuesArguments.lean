import Scholasticism.Lombard.CardinalVirtuesAndFearArguments
namespace Lombard

/-- III.35.1–2. Distinct natural respects of one personal subject support different modes of cognition. SCTA pl-l3d35c1-d1e164, pl-l3d35c1-d1e176. -/
theorem two_accounts_of_one_christ_support_wisdom_and_knowledge_in_distinct_respects {Person Respect : Type}
    (christ : Person)
    (divine human : Respect)
    (eternal temporal wisdom knowledge : Person → Respect → Prop)
    (god : eternal christ divine)
    (man : temporal christ human)
    (contemplation : ∀ p r, eternal p r → wisdom p r)
    (history : ∀ p r, temporal p r → knowledge p r)
    (different : divine ≠ human) :
    (wisdom christ divine ∧ knowledge christ human) ∧ divine ≠ human := by
  exact ⟨⟨contemplation christ divine god, history christ human man⟩, different⟩

/-- III.35.3. Presence of the natural capacity prior to the healing gift distinguishes the endowments. SCTA pl-l3d35c3-d1e115. -/
theorem a_common_divine_source_does_not_identify_a_natural_capacity_with_an_infused_gift {Endowment : Type}
    (capacity gift : Endowment)
    (fromGod alreadyPresent : Endowment → Prop)
    (creation : fromGod capacity ∧ alreadyPresent capacity)
    (grace : fromGod gift ∧ ¬ alreadyPresent gift) :
    (fromGod capacity ∧ fromGod gift) ∧ capacity ≠ gift := by
  exact ⟨⟨creation.1, grace.1⟩, fun eq => grace.2 (eq ▸ creation.2)⟩

/-- III.36.1–2. The connection of the virtues follows from charity’s two roles. SCTA pl-l3d36c1-d1e115, pl-l3d36c1-d1e118, pl-l3d36c1-d1e127, pl-l3d36c1-d1e131. -/
theorem charity_as_a_necessary_and_fruitful_root_connects_the_virtues {Person Virtue : Type}
    (has : Person → Virtue → Prop)
    (charity : Person → Prop)
    (necessary : ∀ p v, has p v → charity p)
    (fruitful : ∀ p, charity p → ∀ v, has p v) :
    ∀ p v w, has p v → has p w := by
  intro p v w first
  exact fruitful p (necessary p v first) w

/-- III.36.3. Reference of prescriptions through the Decalogue to charity need not imply ongoing literal observance. SCTA pl-l3d36c3-d1e115, pl-l3d36c3-d1e121, pl-l3d36c3-d1e141. -/
theorem the_reference_of_moral_and_figural_laws_to_charity_survives_cessation_of_a_figure {Rule Command End : Type}
    (figure : Rule)
    (charity : End)
    (referred : Rule → Command → Prop)
    (ordered : Command → End → Prop)
    (observed : Rule → Prop)
    (middle : ∃ c, referred figure c)
    (synthesis : ∀ c, ordered c charity)
    (fulfilled : ¬ observed figure) :
    (∃ c, referred figure c ∧ ordered c charity) ∧ ¬ observed figure := by
  obtain ⟨c, link⟩ := middle
  exact ⟨⟨c, link, synthesis c⟩, fulfilled⟩

/-- III.35. Whose wisdom is called the wisdom of God?. SCTA pl-l3d35c3-d1e124. -/
theorem human_participation_in_divine_wisdom_is_distinct_from_gods_own_wisdom {Subject : Type}
    (mind god : Subject)
    (wiseByParticipation wise : Subject → Prop)
    (enlightened : wiseByParticipation mind)
    (divine : wise god)
    (underived : ¬ wiseByParticipation god) :
    mind ≠ god ∧ ¬ (∀ p, wise p → wiseByParticipation p) := by
  exact ⟨fun h => underived (h ▸ enlightened), fun universal => underived (universal god divine)⟩

/-- III.36. The connection of virtues and inequality of sins. SCTA pl-l3d36c2-d1e146, pl-l3d36c2-d1e161, pl-l3d36c2-d1e164. -/
theorem a_common_violation_of_charity_does_not_make_every_fault_equally_grave {Act : Type}
    (lighter graver : Act)
    (opposesCharity : Act → Prop)
    (gravity : Act → Nat)
    (common : opposesCharity lighter ∧ opposesCharity graver)
    (unequal : gravity lighter < gravity graver) :
    ¬ (∀ x y, opposesCharity x → opposesCharity y → gravity x = gravity y) := by
  intro equalAll
  have same := equalAll lighter graver common.1 common.2
  omega

/-- III.36. A reported opinion draws on the biblical exemplars Job, David and Moses. SCTA pl-l3d36c2-d1e118. -/
theorem unequal_measures_of_other_virtues_are_compatible_with_charitys_exceeding_them_all {Virtue : Type}
    (charity patience humility : Virtue)
    (measure : Virtue → Nat)
    (unequal : measure humility < measure patience)
    (priority : ∀ v, measure v ≤ measure charity) :
    measure humility < measure charity ∧ measure patience ≤ measure charity ∧ ¬ (∀ x y, measure x = measure y) := by
  have upper := priority patience
  exact ⟨Nat.lt_of_lt_of_le unequal upper, upper, fun same => Nat.ne_of_lt unequal (same humility patience)⟩

/-- III.35. Augustine distinguishes knowing what should be believed from the further expertise by which the faith is explained to believers and defended against challengers. SCTA pl-l3d35c1-d1e118. -/
theorem a_believer_may_know_what_to_believe_without_mastering_its_explanation_and_defense {Person : Type}
    (believer : Person)
    (strongFaith discerns teachingScience canInstruct canDefend : Person → Prop)
    (faith : strongFaith believer)
    (discernment : discerns believer)
    (distribution : ¬ teachingScience believer)
    (expertise : ∀ p, teachingScience p ↔ canInstruct p ∧ canDefend p) :
    (strongFaith believer ∧ discerns believer ∧ ¬ (canInstruct believer ∧ canDefend believer)) ∧ ¬ (∀ p, strongFaith p ∧ discerns p → teachingScience p) := by
  have lacks : ¬ (canInstruct believer ∧ canDefend believer) := fun full => distribution ((expertise believer).2 full)
  exact ⟨⟨faith, discernment, lacks⟩, fun universal => distribution (universal believer ⟨faith, discernment⟩)⟩

/-- III.35. The philosophers usage of knowledge of human and divine things is wider than Augustines Pauline restriction. A human truth pursued in idle curiosity need not serve the faith. SCTA pl-l3d35c1-d1e118. -/
theorem knowledge_of_human_things_in_general_extends_beyond_the_knowledge_which_serves_faith {Subject : Type}
    (curiosity instruction : Subject)
    (human knowable nourishesFaith servesFaith specialized : Subject → Prop)
    (idle : human curiosity ∧ knowable curiosity)
    (irrelevant : ¬ servesFaith curiosity)
    (teaching : human instruction ∧ nourishesFaith instruction)
    (benefit : ∀ x, nourishesFaith x → servesFaith x)
    (restricted : ∀ x, specialized x ↔ human x ∧ servesFaith x) :
    (human curiosity ∧ knowable curiosity ∧ ¬ specialized curiosity) ∧ specialized instruction ∧ ¬ (∀ x, human x ∧ knowable x → specialized x) := by
  have omitted : ¬ specialized curiosity := fun member => irrelevant ((restricted curiosity).1 member).2
  have included := (restricted instruction).2 ⟨teaching.1, benefit instruction teaching.2⟩
  exact ⟨⟨idle.1, idle.2, omitted⟩, included, fun all => omitted (all curiosity idle)⟩

/-- III.35. Augustine reads Job 28.28 through the Psalmists sun and moon and Pauls diversity of gifts. Prudent action in the night of the present age is distinguished from contemplation of the immutable. SCTA pl-l3d35c1-d1e133, pl-l3d35c1-d1e161, pl-l3d35c2-d1e121. -/
theorem jobs_two_clauses_assign_divine_worship_and_prudent_temporal_conduct_to_distinct_gifts {Act : Type}
    (worship prudence : Act)
    (contemplatesImmutable avoidsEvil temporal affairOfWisdom affairOfKnowledge : Act → Prop)
    (adoration : contemplatesImmutable worship)
    (conduct : avoidsEvil prudence ∧ temporal prudence)
    (first : ∀ x, contemplatesImmutable x → affairOfWisdom x)
    (second : ∀ x, avoidsEvil x ∧ temporal x → affairOfKnowledge x)
    (temporalCase : ¬ contemplatesImmutable prudence) :
    (affairOfWisdom worship ∧ affairOfKnowledge prudence) ∧ worship ≠ prudence ∧ ¬ (∀ x, affairOfKnowledge x → contemplatesImmutable x) := by
  have practical := second prudence conduct
  have separate : worship ≠ prudence := fun equal => temporalCase (equal ▸ adoration)
  exact ⟨⟨first worship adoration, practical⟩, separate, fun all => temporalCase (all prudence practical)⟩

/-- III.35. Paul can describe contemplation by the common term knowledge in 1 Corinthians 13 without collapsing the separate gifts listed in 1 Corinthians 12. SCTA pl-l3d35c1-d1e149. -/
theorem pauls_partial_knowledge_of_the_eternal_can_be_knowledge_in_general_without_being_the_distinct_gift_concerning_temporal_things {Act : Type}
    (contemplation conduct : Act)
    (eternal practical broadKnowledge specialKnowledge wisdom : Act → Prop)
    (sight : eternal contemplation)
    (action : practical conduct)
    (separate : ¬ practical contemplation)
    (common : ∀ x, eternal x → broadKnowledge x)
    (contemplative : ∀ x, eternal x → wisdom x)
    (proper : ∀ x, specialKnowledge x ↔ practical x) :
    (broadKnowledge contemplation ∧ wisdom contemplation ∧ ¬ specialKnowledge contemplation) ∧ specialKnowledge conduct ∧ ¬ (∀ x, broadKnowledge x → specialKnowledge x) := by
  have broad := common contemplation sight
  have distinct : ¬ specialKnowledge contemplation := fun h => separate ((proper contemplation).1 h)
  exact ⟨⟨broad, contemplative contemplation sight, distinct⟩, (proper conduct).2 action, fun all => distinct (all contemplation broad)⟩

/-- III.35. John names grace and truth in the one incarnate Word. Augustine illustrates the movement from faith in the saving temporal works to the eternal truth of the same Christ. SCTA pl-l3d35c1-d1e176. -/
theorem the_incarnate_word_is_one_subject_of_temporal_grace_and_eternal_truth_and_so_of_knowledge_and_wisdom {Person Respect : Type}
    (christ : Person)
    (divine human : Respect)
    (eternal temporal wisdom knowledge graciousWorks eternalTruth : Person → Respect → Prop)
    (god : eternal christ divine)
    (man : temporal christ human)
    (contemplation : ∀ p r, eternal p r → wisdom p r)
    (history : ∀ p r, temporal p r → knowledge p r)
    (distinct : divine ≠ human)
    (grace : graciousWorks christ human)
    (truth : eternalTruth christ divine) :
    (knowledge christ human ∧ graciousWorks christ human) ∧ (wisdom christ divine ∧ eternalTruth christ divine) ∧ human ≠ divine := by
  have one := two_accounts_of_one_christ_support_wisdom_and_knowledge_in_distinct_respects christ divine human eternal temporal wisdom knowledge god man contemplation history distinct
  exact ⟨⟨one.1.2, grace⟩, ⟨one.1.1, truth⟩, Ne.symm one.2⟩

/-- III.35. Lombard gives two comparisons. A created invisible spirit distinguishes the scope of understanding. Wisdom towards the creator also includes delight in the truth grasped. SCTA pl-l3d35c2-d1e118, pl-l3d35c2-d1e125. -/
theorem grasping_an_invisible_creature_and_delighting_in_eternal_truth_distinguish_understanding_from_wisdom {Object : Type}
    (creator angel : Object)
    (invisible eternal understood contemplatedByWisdom delightedIn : Object → Prop)
    (spirit : invisible angel)
    (creature : ¬ eternal angel)
    (intellect : ∀ x, invisible x → understood x)
    (wisdom : ∀ x, contemplatedByWisdom x → eternal x)
    (contemplation : contemplatedByWisdom creator)
    (grasp : ∀ x, contemplatedByWisdom x → understood x)
    (delight : ∀ x, contemplatedByWisdom x → delightedIn x) :
    (understood creator ∧ delightedIn creator) ∧ (∃ x, understood x ∧ ¬ contemplatedByWisdom x) ∧ ¬ (∀ x, understood x → contemplatedByWisdom x) := by
  have wider := understanding_extends_to_a_created_spirit angel invisible eternal understood contemplatedByWisdom spirit creature intellect wisdom
  obtain ⟨spiritObject, comprehension, excluded⟩ := wider
  exact ⟨⟨grasp creator contemplation, delight creator contemplation⟩, ⟨spiritObject, comprehension, excluded⟩, fun all => excluded (all spiritObject comprehension)⟩

/-- III.35. Augustine distinguishes the minds created capacity for God from becoming wise through worship and participation in the divine light. SCTA pl-l3d35c3-d1e124. -/
theorem a_minds_power_to_participate_does_not_by_itself_make_the_mind_wise_through_participation {Mind : Type}
    (worshipper neglectful : Mind)
    (capable worships participates wiseByParticipation : Mind → Prop)
    (capacity : capable worshipper ∧ capable neglectful)
    (worship : worships worshipper)
    (communion : ∀ m, capable m → worships m → participates m)
    (illumination : ∀ m, wiseByParticipation m ↔ participates m)
    (neglect : ¬ participates neglectful) :
    (capable worshipper ∧ wiseByParticipation worshipper) ∧ (capable neglectful ∧ ¬ wiseByParticipation neglectful) ∧ ¬ (∀ m, capable m → wiseByParticipation m) := by
  have enlightened := (illumination worshipper).2 (communion worshipper capacity.1 worship)
  have unwise : ¬ wiseByParticipation neglectful := fun h => neglect ((illumination neglectful).1 h)
  exact ⟨⟨capacity.1, enlightened⟩, ⟨capacity.2, unwise⟩, fun all => unwise (all neglectful capacity.2)⟩

/-- III.36. Augustine argues that superior prudence would make courage itself more prudent and hence superior as moral fortitude. Reversing the comparison rules out either direction of inequality. SCTA pl-l3d36c2-d1e127, pl-l3d36c2-d1e131. -/
theorem equal_moral_fortitude_requires_equal_prudence_when_the_quality_of_courage_depends_on_its_prudence {Person : Type}
    (first second : Person)
    (prudence prudentCourage fortitude : Person → Nat)
    (equal : fortitude first = fortitude second)
    (informs : ∀ p q, prudence p < prudence q → prudentCourage p < prudentCourage q)
    (moral : ∀ p q, prudentCourage p < prudentCourage q → fortitude p < fortitude q) :
    prudence first = prudence second ∧ ¬ (prudence first < prudence second ∨ prudence second < prudence first) := by
  have excluded : ∀ p q, fortitude p = fortitude q → ¬ prudence p < prudence q := by
    intro p q tie less
    exact (Nat.ne_of_lt (moral p q (informs p q less))) tie
  have left := excluded first second equal
  have right := excluded second first equal.symm
  exact ⟨Nat.le_antisymm (Nat.le_of_not_gt right) (Nat.le_of_not_gt left), fun either => either.elim left right⟩

/-- III.36. Jerome gives the inference from absence of any one virtue to absence of all. His account of differing prominence distinguishes the question about degree from that about possession. SCTA pl-l3d36c1-d1e118, pl-l3d36c2-d1e115. -/
theorem the_connection_of_the_virtues_yields_copossession_without_fixing_their_relative_prominence {Virtue : Type}
    (first second : Virtue)
    (has : Virtue → Prop)
    (prominence : Virtue → Nat)
    (one : has first)
    (connection : ∀ v, ¬ has v → (∀ w, ¬ has w))
    (more : prominence second < prominence first) :
    (∀ v, has v) ∧ (has second ∧ ¬ (∀ v w, has v → has w → prominence v = prominence w)) := by
  classical
  have every : ∀ v, has v := by
    intro v
    by_contra missing
    exact connection v missing first one
  exact ⟨every, every second, fun same => (Nat.ne_of_lt more) (same second first (every second) one)⟩

/-- III.36. In Augustine Ep.167.3.10 a married believer’s fidelity supplies one genuine virtue, while present sin excludes possession of all virtues in a sense that excludes all vice. The Master’s later use of a married example concerns the disposition to continence and its exercise. SCTA pl-l3d36c2-d1e146, pl-l3d36c2-d1e158. -/
theorem augustines_faithful_spouse_can_possess_conjugal_chastity_while_still_needing_remission {Person Virtue : Type}
    (spouse : Person)
    (chastity : Virtue)
    (has : Person → Virtue → Prop)
    (faithful sins hasVice : Person → Prop)
    (vocation : faithful spouse)
    (fidelity : ∀ p, faithful p → has p chastity)
    (confession : sins spouse)
    (root : ∀ p, sins p → hasVice p)
    (total : ∀ p, (∀ v, has p v) → ¬ hasVice p) :
    (has spouse chastity ∧ hasVice spouse ∧ ¬ (∀ v, has spouse v)) ∧ ¬ (∀ p v, has p v → ∀ w, has p w) := by
  have genuine := fidelity spouse vocation
  have fault := root spouse confession
  have missing : ¬ (∀ v, has spouse v) := fun all => total spouse all fault
  exact ⟨⟨genuine,fault,missing⟩,fun connection => missing (connection spouse chastity genuine)⟩

/-- III.36. The Master reconciles the apparently unequal virtues by distinguishing their common habitual possession from their acts. A just married person exercises conjugal chastity while continence from marriage is not exercised. Augustine’s quoted distinction also speaks of unequal present affections. SCTA pl-l3d36c2-d1e146, pl-l3d36c2-d1e158. -/
theorem lombards_married_example_distinguishes_having_the_habit_of_continence_from_exercising_it {Virtue : Type}
    (chastity continence : Virtue)
    (habit : Virtue → Nat)
    (exercises : Virtue → Prop)
    (ordered : habit chastity = habit continence)
    (possesses : 0 < habit chastity)
    (marital : exercises chastity)
    (noAbstention : ¬ exercises continence) :
    (0 < habit continence ∧ exercises chastity ∧ ¬ exercises continence) ∧ chastity ≠ continence ∧ ¬ (∀ x y, habit x = habit y → exercises x = exercises y) := by
  have distinct : exercises chastity ≠ exercises continence := fun same => noAbstention (same ▸ marital)
  have test := equal_habits_can_be_distinguished_in_their_outward_exercise chastity continence habit exercises ordered distinct
  exact ⟨⟨ordered ▸ possesses,marital,noAbstention⟩,(fun same => noAbstention (same ▸ marital)),test⟩

/-- III.36. The Master reads James 2:10 by reference to the love on which all the precepts depend. Augustine explicitly distinguishes the difficult inference to every individual crime, then makes his proposal tentatively. Aquinas instead foregrounds the single speaker of James 2:11. SCTA pl-l3d36c2-d1e161, pl-l3d36c2-d1e164. -/
theorem the_distinction_between_the_root_of_all_the_commandments_and_each_separate_deed_preserves_the_scope_of_jamess_conclusion {Act Command : Type}
    (lighter graver : Act)
    (adultery murder : Command)
    (violates : Act → Command → Prop)
    (opposesCharity : Act → Prop)
    (gravity : Act → Nat)
    (one : violates lighter adultery)
    (another : ¬ violates lighter murder)
    (grave : violates graver murder)
    (root : ∀ a c, violates a c → opposesCharity a)
    (degree : gravity lighter < gravity graver) :
    (opposesCharity lighter ∧ opposesCharity graver ∧ ¬ (∀ c, violates lighter c)) ∧ ¬ (∀ x y, opposesCharity x → opposesCharity y → gravity x = gravity y) ∧ ¬ (∀ a, opposesCharity a → ∀ c, violates a c) := by
  have first := root lighter adultery one
  have second := root graver murder grave
  have unequal := a_common_violation_of_charity_does_not_make_every_fault_equally_grave lighter graver opposesCharity gravity ⟨first,second⟩ degree
  exact ⟨⟨first,second,fun all => another (all murder)⟩,unequal,fun all => another (all lighter first murder)⟩

/-- III.36. Augustine 167.3.12–13 contrasts two accounts of progress towards wisdom. Approaching the water surface still leaves one unable to breathe before emerging. Approaching the exit of a dark cave can already produce more light before full illumination. The latter explains his subsequent comparison of differently illuminated actions. SCTA pl-l3d36c2-d1e146. -/
theorem the_drowning_and_illumination_comparisons_differ_on_whether_a_real_degree_can_precede_completion {Stage : Type}
    (deep near full : Stage)
    (light : Stage → Nat)
    (emerged breathes : Stage → Prop)
    (first : light deep < light near)
    (second : light near < light full)
    (submerged : ¬ emerged near)
    (needsAir : ∀ s, breathes s → emerged s)
    (surface : emerged full ∧ breathes full) :
    (0 < light near ∧ light near < light full ∧ ¬ breathes near ∧ breathes full) ∧ ¬ (∀ s, 0 < light s → light s = light full) ∧ ¬ (∀ s, 0 < light s → breathes s) := by
  have lit : 0 < light near := Nat.lt_of_le_of_lt (Nat.zero_le _) first
  have noAir : ¬ breathes near := fun air => submerged (needsAir near air)
  exact ⟨⟨lit,second,noAir,surface.2⟩,(fun all => (Nat.ne_of_lt second) (all near lit)),fun all => noAir (all near lit)⟩

end Lombard
