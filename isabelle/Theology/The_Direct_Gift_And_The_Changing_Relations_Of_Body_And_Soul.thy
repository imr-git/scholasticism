theory The_Direct_Gift_And_The_Changing_Relations_Of_Body_And_Soul
  imports Lombard_Death_And_Personal_Union_Arguments The_Last_Instant_And_The_Grammar_Of_Conversion
begin

lemma excluding_divinity_and_soul_from_direct_conversion_excludes_them_from_all_presence_only_if_direct_conversion_is_the_only_mode:
  fixes soul divinity :: "'r"
    and direct present :: "'r \<Rightarrow> bool"
  assumes "\<not> direct soul \<and> \<not> direct divinity"
    "\<forall> x. present x \<longrightarrow> direct x"
  shows "\<not> present soul \<and> \<not> present divinity"
  using assms by blast

lemma the_retention_of_both_parts_by_the_word_during_death_does_not_entail_the_souls_presence_through_its_union_with_the_body:
  fixes risen triduum :: "'t"
    and soul flesh :: "'p"
    and held :: "'t \<Rightarrow> 'p \<Rightarrow> bool"
    and informs presentWithBody :: "'t \<Rightarrow> bool"
  assumes "held risen soul \<and> held risen flesh"
    "\<forall> p. held risen p \<longrightarrow> held triduum p"
    "informs risen"
    "\<not> informs triduum"
    "\<forall> t. presentWithBody t \<longleftrightarrow> informs t"
  shows "(held triduum soul \<and> held triduum flesh) \<and> \<not> presentWithBody triduum \<and> presentWithBody risen"
proof -
  have first: "man_by_assumption held soul flesh risen" using assms(1) unfolding man_by_assumption_def by blast
  have earlier: "man_by_assumption held soul flesh triduum \<and> \<not> informs triduum \<and> risen \<noteq> triduum \<and> \<not> (\<forall>t. man_by_assumption held soul flesh t \<longrightarrow> informs t)"
    by (rule the_word_retains_both_assumed_parts_while_death_ends_their_union_with_each_other[where living=risen and triduum=triduum and soul=soul and flesh=flesh and heldByWord=held and soulInformsFlesh=informs, OF first assms(2-4)])
  from earlier assms(3,5) show ?thesis unfolding man_by_assumption_def by blast
qed

lemma naming_flesh_and_blood_as_food_would_exclude_bones_only_if_the_food_terms_exhaust_the_contents:
  fixes bone :: "'p"
    and namedAsFood present :: "'p \<Rightarrow> bool"
  assumes "\<not> namedAsFood bone"
    "\<forall> p. present p \<longrightarrow> namedAsFood p"
  shows "\<not> present bone"
  using assms by blast

lemma the_words_of_institution_can_reach_a_bodily_part_that_the_ordinary_word_for_food_does_not_name:
  fixes bone :: "'p"
    and belongsToBody namedAsFood contained :: "'p \<Rightarrow> bool"
  assumes "belongsToBody bone"
    "\<not> namedAsFood bone"
    "\<forall> p. belongsToBody p \<longrightarrow> contained p"
  shows "contained bone \<and> \<not> (\<forall> p. contained p \<longrightarrow> namedAsFood p)"
  using assms by blast

lemma a_dimensionally_smaller_sign_could_not_contain_a_larger_body_if_containment_required_its_dimensions_to_fit:
  fixes sign :: "'b"
    and dimensionsFit wholePresent :: "'b \<Rightarrow> bool"
  assumes "\<not> dimensionsFit sign"
    "\<forall> b. wholePresent b \<longrightarrow> dimensionsFit b"
  shows "\<not> wholePresent sign"
  using assms by blast

lemma a_small_and_a_large_instance_can_share_a_complete_nature_without_sharing_measure:
  fixes small large :: "'i"
    and nature :: "'i \<Rightarrow> 'n"
    and measure :: "'i \<Rightarrow> 'q"
  assumes "nature small = nature large"
    "measure small \<noteq> measure large"
  shows "\<not> (\<forall> a b. nature a = nature b \<longrightarrow> measure a = measure b)"
  using assms by blast

lemma ambroses_reason_for_naming_christ_in_the_sacrament_is_the_identity_of_the_body_given:
  fixes rite :: "'s"
    and christsBody personPresent :: "'s \<Rightarrow> bool"
  assumes "christsBody rite"
    "\<forall> s. christsBody s \<longrightarrow> personPresent s"
  shows "christsBody rite \<and> personPresent rite"
  using assms by blast

lemma the_same_salvific_reality_under_two_signs_makes_one_superfluous_only_if_every_sufficient_reason_for_the_signs_is_the_same:
  fixes bread wine :: "'s"
    and given :: "'s \<Rightarrow> 'p"
    and redundant :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "given bread = given wine"
    "\<forall> x y. given x = given y \<longrightarrow> redundant x y"
  shows "redundant bread wine"
  using assms by blast

lemma the_same_whole_gift_under_bread_and_wine_coexists_with_different_signs_for_the_good_of_body_and_soul:
  fixes bread wine :: "'k"
    and body soul :: "'p"
    and signifies protects :: "'k \<Rightarrow> 'p \<Rightarrow> bool"
    and receivesWhole :: "'k \<Rightarrow> bool"
  assumes "signifies bread body"
    "signifies wine soul"
    "receivesWhole bread"
    "receivesWhole wine"
    "\<forall> k. receivesWhole k \<longrightarrow> protects k body \<and> protects k soul"
  shows "(signifies bread body \<and> signifies wine soul) \<and> (protects bread body \<and> protects bread soul) \<and> (protects wine body \<and> protects wine soul)"
  by (rule the_assignment_of_bread_to_body_and_wine_to_soul_can_coexist_with_both_kinds_benefiting_the_whole_person[where bread=bread and wine=wine and body=body and soul=soul and signifies=signifies and protects=protects and receivesWhole=receivesWhole, OF assms(1-5)])

lemma the_objection_to_a_separate_chalice_treats_every_bodily_part_alike_regardless_of_its_role_in_the_passion:
  fixes blood bone :: "'p"
    and bodilyPart separatelySignified :: "'p \<Rightarrow> bool"
  assumes "bodilyPart blood \<and> bodilyPart bone"
    "\<not> separatelySignified bone"
    "\<forall> x y. bodilyPart x \<longrightarrow> bodilyPart y \<longrightarrow> separatelySignified x \<longrightarrow> separatelySignified y"
  shows "\<not> separatelySignified blood"
  using assms by blast

lemma the_report_of_the_shed_blood_and_the_unbroken_bones_distinguishes_members_that_are_both_parts_of_the_body:
  fixes blood bone :: "'p"
    and bodilyPart separated separateMemorial :: "'p \<Rightarrow> bool"
  assumes "bodilyPart blood \<and> bodilyPart bone"
    "separated blood \<and> \<not> separated bone"
    "\<forall> p. separateMemorial p \<longleftrightarrow> separated p"
  shows "(bodilyPart blood \<and> bodilyPart bone) \<and> separateMemorial blood \<and> \<not> separateMemorial bone"
  using assms by blast

lemma a_second_direct_making_of_the_body_would_duplicate_the_effect_if_it_were_already_directly_present_in_the_same_way:
  fixes first second :: "'e"
    and directFirst directSecond :: "'e \<Rightarrow> bool"
  assumes "directFirst first"
    "directSecond second \<longrightarrow> \<not> directFirst first"
  shows "\<not> directSecond second"
  using assms by blast

lemma the_second_act_can_terminate_directly_in_blood_while_the_body_is_present_through_actual_union:
  fixes overBread overWine :: "'a"
    and bread wine :: "'s"
    and kind :: "'a \<Rightarrow> 's"
    and presentByUnion :: "'a \<Rightarrow> bool"
  assumes "kind overBread = bread"
    "kind overWine = wine"
    "bread \<noteq> wine"
    "presentByUnion overWine"
  shows "(kind overBread \<noteq> kind overWine \<and> overBread \<noteq> overWine) \<and> presentByUnion overWine"
proof
  show "kind overBread \<noteq> kind overWine \<and> overBread \<noteq> overWine" by (rule two_different_consecrated_species_do_not_repeat_the_blessing_of_one_and_the_same_species[where overBread=overBread and overWine=overWine and bread=bread and wine=wine and kind=kind, OF assms(1-3)])
  show "presentByUnion overWine" by (rule assms(4))
qed

lemma the_gloss_on_the_chalice_can_assert_one_recipient_gift_under_marks_that_remain_distinct:
  fixes bread wine :: "'s"
    and christ :: "'p"
    and present :: "'s \<Rightarrow> 'p"
  assumes "bread \<noteq> wine"
    "present bread = christ"
    "present wine = christ"
  shows "\<not> (\<forall> x y. present x = present y \<longrightarrow> x = y)"
  by (rule two_distinct_species_do_not_double_the_person_present[where bread=bread and wine=wine and christ=christ and present=present, OF assms(1-3)])

end
