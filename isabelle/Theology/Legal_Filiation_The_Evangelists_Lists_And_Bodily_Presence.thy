theory Legal_Filiation_The_Evangelists_Lists_And_Bodily_Presence
  imports Aquinas_TertiaConception Adam_The_Davidic_Promise_And_The_Two_Kinds_Of_Descent
begin

lemma isaiahs_question_would_exclude_the_evangels_genealogies_only_if_the_ineffable_generation_were_the_one_enumerated:
  fixes narratable :: "'g \<Rightarrow> bool"
    and isaiah matthew :: "'g"
  assumes "\<not> narratable isaiah"
    "isaiah = matthew"
  shows "\<not> narratable matthew"
  using assms by auto

lemma enumerating_human_ancestors_does_not_amount_to_an_account_of_the_divine_generation_or_the_manner_of_the_union:
  fixes canList :: "'g \<Rightarrow> bool"
    and eternal ancestors mode :: "'g"
  assumes "canList ancestors"
    "\<not> canList eternal"
    "\<not> canList mode"
  shows "(ancestors \<noteq> eternal \<and> ancestors \<noteq> mode) \<and> canList ancestors"
  using assms by auto

lemma distinct_names_yield_a_contradiction_only_when_both_are_assigned_to_a_unique_relation_of_natural_fatherhood:
  fixes naturalFather :: "'p \<Rightarrow> bool"
    and jacob heli :: "'p"
  assumes "\<forall> a b. naturalFather a \<longrightarrow> naturalFather b \<longrightarrow> a = b"
    "naturalFather jacob"
    "jacob \<noteq> heli"
  shows "\<not> naturalFather heli"
  using assms by blast

lemma africanuss_distinction_of_fathers_by_nature_and_by_law_gives_a_consistent_reading_of_jacob_and_heli:
  fixes begot inheritsFor countedFather :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and jacob heli joseph :: "'p"
  assumes "begot jacob joseph"
    "inheritsFor joseph heli"
    "\<forall> c p. inheritsFor c p \<longrightarrow> countedFather p c"
    "jacob \<noteq> heli"
    "\<forall> a b c. begot a c \<longrightarrow> begot b c \<longrightarrow> a = b"
  shows "(begot jacob joseph \<and> countedFather heli joseph) \<and> \<not> begot heli joseph"
  using assms by blast

lemma different_lengths_and_directions_of_the_lists_require_an_assumption_of_identical_scope_before_they_can_count_as_conflict:
  fixes count :: "'n \<Rightarrow> nat"
    and sameConvention :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
    and matthew luke :: "'n"
  assumes "count matthew = 42 \<and> count luke = 77"
    "\<forall> a b. sameConvention a b \<longrightarrow> count a = count b"
  shows "\<not> sameConvention matthew luke"
  using assms by auto

lemma descending_from_ancestors_and_ascending_from_christ_can_express_different_theological_ends:
  fixes matthew luke :: "'e"
    and first last :: "'e \<Rightarrow> 'f"
    and christ ancestor :: "'f"
    and signifiesAssumption signifiesReconciliation :: "'e \<Rightarrow> bool"
  assumes "first matthew = ancestor \<and> last matthew = christ"
    "first luke = christ \<and> last luke = ancestor"
    "ancestor \<noteq> christ"
    "signifiesAssumption matthew \<and> signifiesReconciliation luke"
  shows "(last matthew = first luke \<and> first matthew \<noteq> first luke) \<and> signifiesAssumption matthew \<and> signifiesReconciliation luke"
proof -
  have order: "last matthew = first luke \<and> first matthew \<noteq> first luke" by (rule two_ordered_genealogies_need_not_use_the_same_direction[where matthew=matthew and luke=luke and firstEntry=first and lastEntry=last and christ=christ and ancestor=ancestor, OF assms(1-3)])
  from order assms(4) show ?thesis by blast
qed

lemma the_three_omitted_kings_block_a_reading_of_joram_and_ozias_as_immediate_father_and_son:
  fixes generation :: "'p \<Rightarrow> nat"
    and joram ochozias joas amasias ozias :: "'p"
  assumes "generation ochozias = generation joram + 1"
    "generation joas = generation ochozias + 1"
    "generation amasias = generation joas + 1"
    "generation ozias = generation amasias + 1"
  shows "generation ozias = generation joram + 4 \<and> generation ozias \<noteq> generation joram + 1"
  using assms by arith

lemma an_abridgment_of_a_genealogy_can_preserve_descent_across_three_omitted_generations:
  fixes ancestor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and joram ochozias joas amasias ozias :: "'p"
  assumes "ancestor joram ochozias"
    "ancestor ochozias joas"
    "ancestor joas amasias"
    "ancestor amasias ozias"
    "\<forall> a b c. ancestor a b \<longrightarrow> ancestor b c \<longrightarrow> ancestor a c"
  shows "ancestor joram ozias"
  using assms by blast

lemma the_three_women_listed_in_the_objection_cannot_form_an_exhaustive_list_if_rahab_is_also_named:
  fixes listed :: "'p \<Rightarrow> bool"
    and tamar ruth wifeOfUriah rahab :: "'p"
  assumes "listed rahab"
    "rahab \<noteq> tamar \<and> rahab \<noteq> ruth \<and> rahab \<noteq> wifeOfUriah"
  shows "\<not> (\<forall> p. listed p \<longrightarrow> p = tamar \<or> p = ruth \<or> p = wifeOfUriah)"
  using assms by blast

lemma ruths_status_as_a_foreigner_is_a_different_ground_of_mention_from_the_fault_ascribed_to_another_ancestor:
  fixes named foreign identifiedByHusband :: "'p \<Rightarrow> bool"
    and ruth bathsheba :: "'p"
  assumes "named ruth \<and> foreign ruth"
    "named bathsheba \<and> identifiedByHusband bathsheba"
    "\<not> identifiedByHusband ruth"
  shows "(named ruth \<and> named bathsheba) \<and> \<not> (\<forall> p. named p \<longrightarrow> identifiedByHusband p)"
  using assms by blast

lemma an_objector_who_ranks_two_sources_of_flesh_requires_that_ranking_to_govern_what_the_word_should_assume:
  fixes ranks preferred :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and male female :: "'s"
  assumes "ranks male female"
    "\<forall> a b. ranks a b \<longrightarrow> preferred a b"
  shows "preferred male female"
  using assms by blast

lemma according_to_augustines_exhortation_the_sex_assumed_and_the_sex_of_the_mother_can_each_ground_a_distinct_acknowledgment:
  fixes represented maternal acknowledged :: "'s \<Rightarrow> bool"
    and male female :: "'s"
  assumes "represented male"
    "maternal female"
    "\<forall> s. represented s \<or> maternal s \<longrightarrow> acknowledged s"
  shows "acknowledged male \<and> acknowledged female"
  using assms by blast

lemma jeremiahs_heaven_and_earth_exclude_local_embodiment_only_if_the_location_of_the_body_bounds_divine_presence:
  fixes divinePresent bodilyPresent :: "'p \<Rightarrow> bool"
    and elsewhere :: "'p"
  assumes "divinePresent elsewhere"
    "\<not> bodilyPresent elsewhere"
    "\<forall> p. divinePresent p \<longrightarrow> bodilyPresent p"
  shows "False"
  using assms by blast

lemma remaining_divinely_present_outside_the_womb_is_compatible_with_personal_embodiment_in_it:
  fixes word :: "'p"
    and womb elsewhere :: "'l"
    and body divine :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "body word womb"
    "\<not> body word elsewhere"
    "\<forall> l. divine word l"
  shows "body word womb \<and> divine word womb \<and> (\<exists> l. divine word l \<and> \<not> body word l)"
proof -
  have prior: "divine word womb \<and> (\<exists>p. divine word p \<and> \<not> body word p) \<and> womb \<noteq> elsewhere" by (rule bodily_circumscription_and_divine_presence_can_belong_to_the_same_word[where word=word and womb=womb and elsewhere=elsewhere and bodily=body and divinePresence=divine, OF assms])
  from prior assms(1) show ?thesis by blast
qed

lemma jobs_question_would_exclude_the_birth_only_if_everyone_born_of_a_woman_were_impure_in_the_same_respect:
  fixes bornFromWoman impure :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "\<not> impure christ"
    "\<forall> p. bornFromWoman p \<longrightarrow> impure p"
  shows "\<not> bornFromWoman christ"
  using assms by blast

lemma the_assumed_human_birth_does_not_make_the_immutable_divinity_a_subject_of_pollution:
  fixes actsOn mutable contractsDefect :: "'s \<Rightarrow> bool"
    and word :: "'s"
  assumes "actsOn word"
    "\<not> mutable word"
    "\<forall> s. contractsDefect s \<longrightarrow> mutable s"
  shows "(actsOn word \<and> \<not> contractsDefect word) \<and> \<not> (\<forall> s. actsOn s \<longrightarrow> contractsDefect s)"
  using assms by blast

lemma pauls_made_of_a_woman_identifies_the_female_source_of_the_human_nativity:
  fixes madeOfWoman fromWoman :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "madeOfWoman christ"
    "\<forall> p. madeOfWoman p \<longrightarrow> fromWoman p"
  shows "fromWoman christ"
  using assms by blast

end
