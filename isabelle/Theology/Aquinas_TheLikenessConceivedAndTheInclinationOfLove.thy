theory Aquinas_TheLikenessConceivedAndTheInclinationOfLove
  imports Aquinas_TheWordAndTheOriginOfLove
begin

lemma the_communicated_nature_of_the_spirit_would_entail_sonship_if_every_living_origin_of_that_nature_were_generation:
  fixes spirit :: "'kind"
    and proceeding outward sameNature born :: "'kind \<Rightarrow> bool"
  assumes "proceeding spirit"
    "\<not> outward spirit"
    "\<forall> x. proceeding x \<longrightarrow> sameNature x \<or> outward x"
    "\<forall> x. proceeding x \<longrightarrow> sameNature x \<longrightarrow> born x"
  shows "sameNature spirit \<and> born spirit"
  using assms by auto

lemma the_proverb_about_loving_ones_like_supports_a_conclusion_about_the_act_only_if_likeness_is_transferred_to_it:
  fixes lover beloved :: "'person"
    and affection :: "'kind"
    and similar :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and image generated :: "'kind \<Rightarrow> bool"
  assumes "similar lover beloved"
    "similar lover beloved \<longrightarrow> image affection"
    "\<forall> a. image a \<longrightarrow> generated a"
  shows "image affection \<and> generated affection"
  using assms by auto

lemma exhausting_available_names_is_enough_to_identify_a_mode_only_if_every_mode_has_a_unique_existing_name:
  fixes love generationName :: "'kind"
    and mode namedGeneration :: "'kind \<Rightarrow> bool"
    and names :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and special :: "'person \<Rightarrow> bool"
  assumes "mode love"
    "\<forall> x. mode x \<longrightarrow> (\<exists> n. special n \<and> names n x)"
    "\<forall> n x. special n \<longrightarrow> names n x \<longrightarrow> x = generationName"
    "namedGeneration generationName"
  shows "namedGeneration love"
  using assms by auto

lemma the_latin_creeds_distinction_places_the_spirit_among_those_who_proceed_and_outside_those_begotten:
  fixes son spirit :: "'kind"
    and born proceeds created :: "'kind \<Rightarrow> bool"
  assumes "born son"
    "\<forall> p. born p \<longrightarrow> proceeds p"
    "proceeds spirit"
    "\<not> born spirit"
    "\<not> created spirit"
  shows "(proceeds son \<and> proceeds spirit \<and> \<not> created spirit) \<and> \<not> (\<forall> p. proceeds p \<longrightarrow> born p) \<and> son \<noteq> spirit"
  using divine_birth_is_a_proper_subclass_of_broad_procession[where spirit=spirit and born=born and proceeds=proceeds, OF assms(2-4)] assms(1,3-5) by blast

lemma forming_a_likeness_and_being_inclined_toward_a_good_are_distinguishable_modes_of_immanent_operation:
  fixes love word :: "'kind"
    and asImage asInclination generated :: "'kind \<Rightarrow> bool"
  assumes "asInclination love"
    "\<forall> p. asInclination p \<longrightarrow> \<not> asImage p"
    "\<forall> p. generated p \<longrightarrow> asImage p"
    "asImage word"
  shows "(asInclination love \<and> \<not> generated love) \<and> love \<noteq> word"
  using procession_of_love_is_not_generation[where love=love and asLikeness=asImage and asInclination=asInclination and generated=generated, OF assms(1-3)] assms(1,2,4) by metis

lemma communicating_one_nature_leaves_the_titles_of_the_two_origins_distinct:
  fixes son spirit :: "'person"
    and nature title :: "'person \<Rightarrow> 'kind"
    and birthName spiritName :: "'kind"
  assumes "nature son = nature spirit"
    "title son = birthName \<and> title spirit = spiritName"
    "birthName \<noteq> spiritName"
  shows "title son \<noteq> title spirit \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> title p = title q)"
  using assms by metis

lemma the_likeness_which_occasions_love_need_not_be_the_inclination_which_it_occasions:
  fixes image love :: "'kind"
    and represents inclines :: "'kind \<Rightarrow> bool"
    and grounds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "represents image"
    "grounds image love"
    "inclines love \<and> \<not> represents love"
  shows "(grounds image love \<and> inclines love) \<and> image \<noteq> love \<and> \<not> (\<forall> a b. grounds a b \<longrightarrow> represents a \<longrightarrow> represents b)"
  using assms by auto

lemma a_name_drawn_from_the_proceeding_spirit_can_designate_a_mode_unrepresented_in_the_creaturely_classification:
  fixes spirit :: "'person"
    and spiration generation :: "'kind"
    and designates :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and born proceeds :: "'person \<Rightarrow> bool"
  assumes "proceeds spirit \<and> \<not> born spirit"
    "designates spiration spirit"
    "\<forall> p. designates generation p \<longrightarrow> born p"
  shows "(proceeds spirit \<and> designates spiration spirit) \<and> spiration \<noteq> generation \<and> \<not> designates generation spirit"
  using assms by auto

end
