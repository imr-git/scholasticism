theory Aquinas_TheCommonWordsAndTheProperNameHolySpirit
  imports Aquinas_PerfectLikenessAndTheDistinctModesOfProcession
begin

lemma three_different_referents_for_spirit_of_god_prevent_assigning_a_single_referent_to_every_occurrence:
  fixes anointing exorcism outpouring :: "'kind"
    and father son spirit :: "'person"
    and referent :: "'kind \<Rightarrow> 'person"
    and usesSpirit :: "'kind \<Rightarrow> bool"
  assumes "usesSpirit anointing \<and> usesSpirit exorcism \<and> usesSpirit outpouring"
    "referent anointing = father \<and> referent exorcism = son \<and> referent outpouring = spirit"
    "father \<noteq> son"
  shows "(\<exists> t. usesSpirit t \<and> referent t = spirit) \<and> \<not> (\<forall> t s. usesSpirit t \<longrightarrow> usesSpirit s \<longrightarrow> referent t = referent s)"
  using assms by metis

lemma requiring_every_personal_title_to_be_grammatically_relative_would_exclude_the_two_word_description:
  fixes title :: "'kind"
    and personal relativeGrammar :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. personal n \<longrightarrow> relativeGrammar n"
    "\<not> relativeGrammar title"
  shows "\<not> personal title"
  using assms by blast

lemma transferring_the_constraint_on_our_son_to_every_personal_title_would_disqualify_the_spirit_of_moses_or_elijah:
  fixes moses elijah :: "'kind"
    and assignedHuman :: "'kind \<Rightarrow> bool"
    and proper :: "bool"
  assumes "assignedHuman moses \<and> assignedHuman elijah"
    "proper \<longrightarrow> (\<forall> p. \<not> assignedHuman p)"
  shows "\<not> proper"
  using assms by blast

lemma the_spirit_named_in_the_longer_latin_witness_list_can_be_a_person_without_being_identical_to_the_other_witness:
  fixes father word spirit :: "'person"
    and testimony nature :: "'person \<Rightarrow> 'kind"
    and godhead :: "'kind"
    and divine person :: "'person \<Rightarrow> bool"
  assumes "father \<noteq> word"
    "testimony father = testimony word \<and> testimony word = testimony spirit"
    "divine father \<and> divine word \<and> divine spirit"
    "\<forall> p. divine p \<longrightarrow> nature p = godhead"
    "person father \<and> person word \<and> person spirit"
  shows "(person spirit \<and> nature father = nature spirit) \<and> \<not> (\<forall> x y. testimony x = testimony y \<longrightarrow> x = y)"
  using a_heavenly_witness_text_can_preserve_distinct_witnesses_while_speaking_of_one_godhead[where father=father and word=word and spirit=spirit and testifies=testimony and nature=nature and godhead=godhead and divine=divine, OF assms(1-4)] assms(5) by blast

lemma the_absence_of_an_underived_conventional_name_for_a_procession_does_not_prevent_a_scriptural_title_from_picking_out_its_person:
  fixes designation :: "'kind"
    and spirit :: "'person"
    and byUsage :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and unborrowed :: "'kind \<Rightarrow> bool"
  assumes "byUsage designation spirit"
    "\<not> unborrowed designation"
    "\<forall> p. byUsage designation p \<longrightarrow> p = spirit"
  shows "(\<exists> n. \<not> unborrowed n \<and> byUsage n spirit) \<and> (\<forall> p q. byUsage designation p \<longrightarrow> byUsage designation q \<longrightarrow> p = q)"
  using assms by metis

lemma a_name_composed_of_two_shared_terms_can_designate_what_father_and_son_have_in_common_personally:
  fixes father spirit :: "'person"
    and deity :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
    and holy spiritual :: "'kind \<Rightarrow> bool"
    and title :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. nature p = deity"
    "holy deity"
    "spiritual deity"
    "\<forall> p. title p \<longrightarrow> p = spirit"
    "father \<noteq> spirit"
    "title spirit"
  shows "(holy (nature father) \<and> spiritual (nature father)) \<and> (title spirit \<and> \<not> title father)"
  using the_shared_essential_predicates_holy_and_spirit_do_not_distribute_the_proper_personal_designation[where father=father and spirit=spirit and deity=deity and nature=nature and holy=holy and spiritual=spiritual and properTitle=title, OF assms(1-5)] assms(6) by blast

lemma the_two_parts_of_the_title_fit_the_impulse_of_love_and_its_divine_object:
  fixes spirit :: "'person"
    and loving moves towardGod holy bodily :: "'person \<Rightarrow> bool"
  assumes "loving spirit"
    "\<forall> p. loving p \<longrightarrow> moves p"
    "\<forall> p. loving p \<longrightarrow> towardGod p"
    "\<forall> p. towardGod p \<longrightarrow> holy p"
    "\<not> bodily spirit"
  shows "(moves spirit \<and> holy spirit) \<and> \<not> (\<forall> p. moves p \<longrightarrow> bodily p)"
  using spirit_and_holiness_fit_the_procession_of_love[where personOfLove=spirit and lovingOrigin=loving and impelsTowardGod=towardGod and spiritualMotion=moves and holyOrder=holy, OF assms(1-4)] assms(5) by blast

lemma the_two_predicates_taken_distributively_and_the_single_personal_title_have_different_extensions:
  fixes father son spirit :: "'person"
    and holy spiritual title :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. holy p \<and> spiritual p"
    "\<forall> p. title p \<longleftrightarrow> p = spirit"
    "father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(holy father \<and> spiritual father \<and> \<not> title father) \<and> (holy son \<and> spiritual son \<and> \<not> title son) \<and> title spirit"
  using assms by blast

lemma a_title_without_a_grammatical_correlative_can_identify_its_bearer_by_a_relation_of_origin:
  fixes fixed breathed :: "'kind"
    and spirit source :: "'person"
    and bearer :: "'kind \<Rightarrow> 'person"
    and marked :: "'kind \<Rightarrow> bool"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "bearer fixed = spirit \<and> bearer breathed = spirit"
    "\<not> marked fixed \<and> marked breathed"
    "fromSource spirit source"
  shows "(fromSource (bearer fixed) source \<and> fromSource (bearer breathed) source) \<and> \<not> (\<forall> n. fromSource (bearer n) source \<longrightarrow> marked n)"
  using assms by metis

lemma the_direction_of_origin_explains_why_our_spirit_does_not_make_the_creature_the_source_of_a_divine_person:
  fixes human father spirit :: "'person"
    and divine creature :: "'person \<Rightarrow> bool"
    and moves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "creature human \<and> divine father \<and> divine spirit"
    "moves father human \<and> moves spirit human"
    "\<forall> p q. creature p \<longrightarrow> divine q \<longrightarrow> \<not> moves p q"
  shows "(moves spirit human \<and> \<not> moves human spirit) \<and> (moves father human \<and> \<not> moves human father)"
  using assms by blast

end
