theory Aquinas_FourDirectionsOfTheTwoPersonalOrigins
  imports Lombard_Relations_And_Knowledge Aquinas_RelativeOppositionAndUndividedEssence
begin

lemma adding_an_agent_object_relation_outside_the_four_would_refute_the_claim_of_exhaustion:
  fixes knowing willing :: "'kind"
    and amongFour realRelation :: "'kind \<Rightarrow> bool"
  assumes "\<not> amongFour knowing \<and> \<not> amongFour willing"
    "realRelation knowing \<or> realRelation willing"
  shows "(\<exists> r. realRelation r \<and> \<not> amongFour r) \<and> \<not> (\<forall> r. realRelation r \<longrightarrow> amongFour r)"
  using assms by blast

lemma an_injective_assignment_of_real_relations_to_levels_of_reflection_would_give_a_new_relation_beyond_each_level:
  fixes atLevel :: "nat \<Rightarrow> 'kind"
    and realRelation :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. realRelation (atLevel n)"
    "\<forall> n m. atLevel n = atLevel m \<longrightarrow> n = m"
  shows "\<forall> n. realRelation (atLevel (n+1)) \<and> (\<forall> m. m \<le> n \<longrightarrow> atLevel (n+1) \<noteq> atLevel m)"
  proof (intro allI conjI impI notI)
  fix n show "realRelation (atLevel (n+1))" using assms(1) by blast
next
  fix n m assume m: "m \<le> n" and e: "atLevel (n+1) = atLevel m"
  have "n+1 = m" using assms(2) e by blast
  with m show False by arith
qed

lemma distinct_ideas_yield_distinct_eternal_real_relations_only_if_each_intelligible_content_is_so_instantiated:
  fixes x y :: "'person"
    and mode means :: "'person \<Rightarrow> 'kind"
    and ideaOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and realRelation :: "'kind \<Rightarrow> bool"
  assumes "mode x \<noteq> mode y"
    "\<forall> p. ideaOf (mode p) p"
    "means x = means y"
    "\<forall> f p. ideaOf f p \<longrightarrow> realRelation f"
  shows "means x = means y \<and> (\<exists> f g. f \<noteq> g \<and> realRelation f \<and> realRelation g)"
  using one_essence_can_be_considered_under_several_creaturely_modes_of_imitation[where first=x and second=y and mode=mode and ideaOf=ideaOf and means=means, OF assms(1-3)] assms(4) by blast

lemma the_eternity_of_equality_similarity_and_identity_adds_to_the_four_only_under_a_reality_criterion:
  fixes equality similarity identityTerm :: "'kind"
    and eternal occursInFour realRelation :: "'kind \<Rightarrow> bool"
  assumes "eternal equality \<and> eternal similarity \<and> eternal identityTerm"
    "\<not> occursInFour equality"
    "\<forall> r. eternal r \<longrightarrow> realRelation r"
  shows "(realRelation equality \<and> realRelation similarity \<and> realRelation identityTerm) \<and> \<not> (\<forall> r. realRelation r \<longrightarrow> occursInFour r)"
  using assms by auto

lemma one_undirected_road_would_collapse_its_directions_under_an_injective_map_from_directions_to_roads:
  fixes outwards returnwards :: "'kind"
    and road :: "'kind \<Rightarrow> 'kind"
  assumes "road outwards = road returnwards"
    "\<forall> x y. road x = road y \<longrightarrow> x = y"
  shows "outwards = returnwards \<and> \<not> (outwards \<noteq> returnwards)"
  using assms by auto

lemma removing_quantity_and_external_production_leaves_immanent_origin_as_the_ground_of_divine_real_relations:
  fixes realRelation numerical outward inward :: "'kind \<Rightarrow> bool"
  assumes "\<forall> r. realRelation r \<longrightarrow> numerical r \<or> outward r \<or> inward r"
    "\<forall> r. realRelation r \<longrightarrow> \<not> numerical r"
    "\<forall> r. outward r \<longrightarrow> \<not> realRelation r"
  shows "\<forall> r. realRelation r \<longrightarrow> inward r"
  using assms by blast

lemma a_real_relation_grounded_in_an_immanent_procession_can_have_only_the_verbal_or_volitional_origin:
  fixes word love :: "'kind"
    and grounding :: "'kind \<Rightarrow> 'kind"
    and realRelation procession knows wills senses receives :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. procession p \<longrightarrow> knows p \<or> wills p \<or> senses p"
    "\<forall> p. senses p \<longrightarrow> receives p"
    "\<forall> p. procession p \<longrightarrow> \<not> receives p"
    "\<forall> p. knows p \<longrightarrow> p = word"
    "\<forall> p. wills p \<longrightarrow> p = love"
    "word \<noteq> love"
    "procession word \<and> procession love"
    "\<forall> r. realRelation r \<longrightarrow> procession (grounding r)"
  shows "word \<noteq> love \<and> (\<forall> r. realRelation r \<longrightarrow> grounding r = word \<or> grounding r = love)"
  proof -
  have h: "(procession word \<and> procession love \<and> word \<noteq> love) \<and> (\<forall> p. procession p \<longrightarrow> p = word \<or> p = love)" by (rule sensation_requires_exterior_reception_and_therefore_cannot_add_a_third_divine_immanent_operation[where word=word and love=love and procession=procession and knows=knows and wills=wills and senses=senses and receives=receives, OF assms(1-7)])
  show ?thesis using h assms(8) by blast
qed

lemma the_four_relational_names_exhaust_the_grounded_directions_and_each_names_a_real_relation:
  fixes atSide :: "bool \<Rightarrow> bool \<Rightarrow> 'kind"
    and realRelation :: "'kind \<Rightarrow> bool"
    and fatherhood sonship spiration procession :: "'kind"
  assumes "\<forall> p s. realRelation (atSide p s)"
    "\<forall> r. realRelation r \<longrightarrow> (\<exists> p s. r = atSide p s)"
    "\<forall> p s q t. atSide p s = atSide q t \<longrightarrow> p = q \<and> s = t"
    "fatherhood = atSide False False \<and> sonship = atSide False True \<and> spiration = atSide True False \<and> procession = atSide True True"
  shows "(\<forall> r. realRelation r \<longleftrightarrow> r = fatherhood \<or> r = sonship \<or> r = spiration \<or> r = procession) \<and> fatherhood \<noteq> sonship \<and> spiration \<noteq> procession"
  proof -
  note h = four_relations_of_two_two_sided_origins[where atSide=atSide and realRelation=realRelation, OF assms(1-3)]
  have full: "\<forall> r. realRelation r \<longrightarrow> r = atSide False False \<or> r = atSide False True \<or> r = atSide True False \<or> r = atSide True True" using h by blast
  have n1: "atSide False False \<noteq> atSide False True" using assms(3)[rule_format, of False False False True] by auto
  have n2: "atSide True False \<noteq> atSide True True" using assms(3)[rule_format, of True False True True] by auto
  show ?thesis using assms(1,4) full n1 n2 by auto
qed

lemma the_stone_as_object_and_the_word_as_conception_have_different_relations_to_the_intellect:
  fixes intellect stone concept :: "'kind"
    and knows produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knows intellect stone"
    "produces intellect concept"
    "\<not> produces intellect stone"
  shows "concept \<noteq> stone \<and> \<not> (\<forall> x. knows intellect x \<longrightarrow> produces intellect x)"
  using assms by auto

lemma distinct_reflexive_contents_need_not_mark_distinct_divine_acts:
  fixes humanAct divineAct :: "nat \<Rightarrow> 'kind"
    and simpleAct :: "'kind"
  assumes "\<forall> n. humanAct n \<noteq> humanAct (n+1)"
    "\<forall> n. divineAct n = simpleAct"
  shows "(\<forall> n. humanAct n \<noteq> humanAct (n+1) \<and> divineAct n = divineAct (n+1)) \<and> \<not> (\<forall> i j. divineAct i = divineAct j \<longrightarrow> i = j)"
  proof -
  have eq: "\<forall> i j. divineAct i = divineAct j" using assms(2) by simp
  have neq: "(0::nat) \<noteq> 1" by simp
  show ?thesis using assms(1) eq neq by metis
qed

lemma knowing_several_ideal_relations_does_not_make_every_known_relation_a_personal_property:
  fixes first second :: "'kind"
    and known solelyCreature personal :: "'kind \<Rightarrow> bool"
  assumes "known first \<and> \<not> solelyCreature first \<and> \<not> personal first"
    "known second"
    "first \<noteq> second"
  shows "(\<exists> a b. a \<noteq> b \<and> known a \<and> known b) \<and> \<not> (\<forall> x. known x \<longrightarrow> solelyCreature x \<or> personal x)"
  using an_understood_relation_in_god_supplies_the_case_omitted_from_the_dilemma[where comparison=first and understoodInGod=known and solelyInCreature=solelyCreature and realPersonal=personal, OF assms(1)] assms by blast

lemma reciprocal_equality_from_the_shared_nature_gives_no_additional_asymmetric_personal_origin:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and equalInPerfection origin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "\<forall> p q. nature p = nature q \<longrightarrow> equalInPerfection p q"
    "\<forall> p q. origin p q \<longrightarrow> \<not> origin q p"
  shows "(equalInPerfection son father \<and> equalInPerfection father son) \<and> \<not> (\<forall> p q. equalInPerfection p q \<longrightarrow> origin p q)"
  using reciprocal_equality_has_one_essential_ground[where father=father and son=son and nature=nature and equalInPerfection=equalInPerfection, OF assms(1,2)] assms(3) by blast

lemma reversing_the_departure_city_changes_the_directed_route_while_preserving_the_road:
  fixes outwards returnwards athens thebes highway :: "'kind"
    and road start :: "'kind \<Rightarrow> 'kind"
  assumes "road outwards = highway \<and> road returnwards = highway"
    "start outwards = athens \<and> start returnwards = thebes"
    "athens \<noteq> thebes"
  shows "road outwards = road returnwards \<and> outwards \<noteq> returnwards \<and> \<not> (\<forall> a b. road a = road b \<longrightarrow> a = b)"
  by (rule the_one_motion_in_teaching_and_learning_can_be_considered_from_two_opposed_directions[where action=outwards and passion=returnwards and teacher=athens and learner=thebes and motion=highway and actuality=road and startsAt=start, OF assms])

end
