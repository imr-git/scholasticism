theory CausesXXIV
  imports Main
begin

text \<open>DM XXIV.1, paragraphs 2–6, 9–12. Within one intention, what an agent seeks only for a further
    good must eventually lead to something sought for its own sake. That good can be ultimate
    within the agent’s project and still be ordered to God in the wider order. A mere succession
    of projects over time does not constitute one endless sequence within a single intention.\<close>
lemma dm_24_01_ultimate_ends:
    fixes purposeful :: "'a \<Rightarrow> bool"
      and soughtWithin finalWithinIntention orderedToHighestGood :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and soughtForFurtherGoodWithin :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and intention god :: "'a"
    assumes premise_intention_rule: "purposeful intention"
      and premise_termination: "purposeful intention \<longrightarrow> (\<exists> g. soughtWithin g intention \<and> \<not> (\<exists> h. soughtForFurtherGoodWithin g h intention))"
      and premise_relative: "\<forall> g. soughtWithin g intention \<and> \<not> (\<exists> h. soughtForFurtherGoodWithin g h intention) \<longrightarrow> finalWithinIntention g intention"
      and premise_universal: "\<forall> g. finalWithinIntention g intention \<longrightarrow> orderedToHighestGood g god"
    shows "\<exists> g. finalWithinIntention g intention \<and> orderedToHighestGood g god"
  using assms by blast

text \<open>DM XXIV.1, paragraphs 9–13. The first agent directs its works to a good it seeks for its own
    sake. On Suárez’s premise that God needs no good outside God, nothing external can supply the
    ultimate motive. Divine goodness is therefore the ultimate end of the order God creates.\<close>
lemma dm_24_01_universal_final_good:
    fixes ultimateMotiveOf needsAnOutsideGood :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and ultimateEndOfCreatedOrder :: "'a \<Rightarrow> bool"
      and god divineGood :: "'a"
    assumes premise_intention: "\<exists> e. ultimateMotiveOf e god"
      and premise_sufficiency: "\<forall> e. ultimateMotiveOf e god \<longrightarrow> e = divineGood \<or> needsAnOutsideGood god e"
      and premise_perfection: "\<forall> e. \<not> needsAnOutsideGood god e"
      and premise_order_of_creation: "\<forall> e. ultimateMotiveOf e god \<longrightarrow> ultimateEndOfCreatedOrder e"
    shows "ultimateEndOfCreatedOrder divineGood"
  using assms by metis

text \<open>DM XXIV.1, paragraphs 2–6. Each step pursues the present good
  for the sake of the next one within the same intention.\<close>
inductive end_chain :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  for for_sake_of where
  stop: "end_chain for_sake_of g g"
| step: "for_sake_of g h \<Longrightarrow> end_chain for_sake_of h final_good \<Longrightarrow> end_chain for_sake_of g final_good"

text \<open>DM XXIV.1, paragraphs 2–6. Take a step whenever a person seeks one good for the sake of
    another within a single intention. Assuming that these steps cannot continue indefinitely,
    the proof derives a finite route from each starting good to one that is last in that
    intention. The termination assumption is explicit.\<close>
lemma dm_24_01_termination_of_intention:
  assumes no_regress: "wf {(further, present). for_sake_of present further}"
  shows "\<exists>final_good. end_chain for_sake_of initial final_good \<and> \<not> (\<exists>further. for_sake_of final_good further)"
proof (induction initial rule: wf_induct[OF no_regress])
  case (1 present)
  show ?case
  proof (cases "\<exists>further_good. for_sake_of present further_good")
    case True
    then obtain further_good where step: "for_sake_of present further_good" by blast
    with 1 obtain final_good where "end_chain for_sake_of further_good final_good" and "\<not> (\<exists>g. for_sake_of final_good g)"
      by blast
    with step show ?thesis by (meson end_chain.step)
  next
    case False
    then show ?thesis by (meson end_chain.stop)
  qed
qed

text \<open>DM XXIV.2, paragraphs 8–10, 13–15. A creature can act for a particular good without having
    God in mind. As first agent, God still orders the creature’s positive activity to divine
    goodness. A wrongful choice requires a further distinction between the action that takes
    place and what makes it wrong.\<close>
lemma dm_24_02_ultimate_end_and_created_intention:
    fixes seeksForSakeOf ultimatelyOrderedTo explicitlyConceives explicitlyIntends :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a prox god :: "'a"
    assumes premise_proximate: "seeksForSakeOf a prox"
      and premise_direction: "seeksForSakeOf a prox \<longrightarrow> ultimatelyOrderedTo a god"
      and premise_unaware: "\<not> explicitlyConceives a god"
      and premise_intention: "explicitlyIntends a god \<longrightarrow> explicitlyConceives a god"
    shows "ultimatelyOrderedTo a god \<and> \<not> explicitlyIntends a god"
  using assms by blast
text \<open>DM XXIV.2, paragraphs 8, 11–15. Even a wrongful act has a positive reality. Insofar as it
    comes from God, that reality is directly ordered to divine goodness. The disorder that makes
    the act sinful has no such source or end. The agent can seek a particular apparent good
    without explicitly intending God, while whatever is good in that object gives the act an
    implicit orientation to the highest good.\<close>
lemma dm_24_02_positive_act_and_moral_defect:
    fixes actionInsofarAsReal proceedsFromGod godOrdersToOwnGoodness directlyOrderedToGodsGoodness participatesInGoodness implicitlyDirectedToGodByChoice creatureConsidersGodAsEnd creatureExplicitlyIntendsGod :: "'a \<Rightarrow> bool"
      and moralDefectOf creatureSeeksUnderAspectOfGood :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and act defect proximate :: "'a"
    assumes premise_positive: "actionInsofarAsReal act"
      and premise_first_agent: "actionInsofarAsReal act \<longrightarrow> proceedsFromGod act"
      and premise_divine_intention: "\<forall> x. proceedsFromGod x \<longrightarrow> godOrdersToOwnGoodness x"
      and premise_direct_finality: "\<forall> x. godOrdersToOwnGoodness x \<longrightarrow> directlyOrderedToGodsGoodness x"
      and premise_moral_defect: "moralDefectOf defect act"
      and premise_privative: "moralDefectOf defect act \<longrightarrow> \<not> proceedsFromGod defect"
      and premise_restriction: "directlyOrderedToGodsGoodness defect \<longrightarrow> proceedsFromGod defect"
      and premise_particular: "creatureSeeksUnderAspectOfGood act proximate \<and> participatesInGoodness proximate"
      and premise_participation: "creatureSeeksUnderAspectOfGood act proximate \<and> participatesInGoodness proximate \<longrightarrow> implicitlyDirectedToGodByChoice act"
      and premise_unconsidered: "\<not> creatureConsidersGodAsEnd act"
      and premise_explicit: "creatureExplicitlyIntendsGod act \<longrightarrow> creatureConsidersGodAsEnd act"
    shows "(proceedsFromGod act \<and> directlyOrderedToGodsGoodness act) \<and> (\<not> proceedsFromGod defect \<and> \<not> directlyOrderedToGodsGoodness defect) \<and> implicitlyDirectedToGodByChoice act \<and> \<not> creatureExplicitlyIntendsGod act"
  using assms by blast


end
