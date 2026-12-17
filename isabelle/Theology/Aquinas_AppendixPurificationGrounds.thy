theory Aquinas_AppendixPurificationGrounds
  imports Aquinas_SupplementAppendices
begin

lemma the_objection_exhausts_the_dead_by_their_relation_to_the_lord:
  fixes inLord suffersPurification :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. inLord x \<longrightarrow> \<not> suffersPurification x)"
      "(\<forall> x. \<not> inLord x \<longrightarrow> \<not> suffersPurification x)"
  shows "\<not> ((\<exists> x. suffersPurification x))"
  using assms by blast

lemma the_objection_transfers_immediacy_from_punishment_to_reward_by_symmetry:
  fixes deadInCharity immediateReward intermediatePurification :: "'e \<Rightarrow> bool"
    and immediatePunishment :: "bool"
  assumes "immediatePunishment"
      "immediatePunishment \<longrightarrow> (\<forall> x. deadInCharity x \<longrightarrow> immediateReward x)"
      "(\<forall> x. immediateReward x \<longrightarrow> \<not> intermediatePurification x)"
  shows "(\<forall> x. deadInCharity x \<longrightarrow> \<not> intermediatePurification x)"
  using assms by blast

lemma the_objection_pairs_unrewarded_material_goods_with_unpunished_lesser_faults:
  fixes lesserFault materialGood :: "'e"
    and hasPosthumousConsequence :: "'e \<Rightarrow> bool"
  assumes "\<not> hasPosthumousConsequence materialGood"
      "hasPosthumousConsequence lesserFault \<longrightarrow> hasPosthumousConsequence materialGood"
  shows "\<not> hasPosthumousConsequence lesserFault"
  using assms by blast

lemma the_testimony_attributed_to_gregory_applies_to_unfinished_purification:
  fixes departed :: "'e"
    and friendOfChrist unfinishedBeforeDeath purifiedAfterDeath :: "'e \<Rightarrow> bool"
  assumes "friendOfChrist departed"
      "unfinishedBeforeDeath departed"
      "(\<forall> x. friendOfChrist x \<longrightarrow> unfinishedBeforeDeath x \<longrightarrow> purifiedAfterDeath x)"
  shows "(\<exists> x. friendOfChrist x \<and> purifiedAfterDeath x)"
  using assms by blast

lemma cessation_of_meritorious_work_does_not_imply_cessation_of_every_passive_experience:
  fixes departed :: "'e"
    and meritsByWorking undergoesPurification :: "'e \<Rightarrow> bool"
  assumes "\<not> meritsByWorking departed"
      "undergoesPurification departed"
  shows "\<not> ((\<forall> x. \<not> meritsByWorking x \<longrightarrow> \<not> undergoesPurification x))"
  using assms by blast

lemma a_missing_condition_blocks_complete_good_without_its_converse_blocking_evil:
  fixes saved lost :: "'e"
    and hasDefect hasSomeGood hasPerfectGood reachesPunishment :: "'e \<Rightarrow> bool"
  assumes "hasDefect saved"
      "(\<forall> x. hasPerfectGood x \<longrightarrow> \<not> hasDefect x)"
      "hasSomeGood lost"
      "reachesPunishment lost"
  shows "\<not> hasPerfectGood saved \<and> ((\<exists> y. hasSomeGood y \<and> reachesPunishment y))"
  using assms by blast

lemma charity_excludes_what_is_contrary_to_it_but_can_coexist_with_a_remaining_temporal_debt:
  fixes saved lost :: "'e"
    and charity temporalDebt mortalFault hasMeritoriousReward :: "'e \<Rightarrow> bool"
  assumes "charity saved"
      "temporalDebt saved"
      "mortalFault lost"
      "(\<forall> x. mortalFault x \<longrightarrow> \<not> hasMeritoriousReward x)"
  shows "((\<exists> x. charity x \<and> temporalDebt x)) \<and> \<not> hasMeritoriousReward lost"
  using assms by blast

lemma different_durations_would_distinguish_two_fires_if_duration_belonged_to_each_fire_as_such:
  fixes purgatorialFire infernalFire :: "'e"
    and duration :: "'e \<Rightarrow> 'f"
    and finite everlasting :: "'f"
  assumes "duration purgatorialFire = finite"
      "duration infernalFire = everlasting"
      "finite \<noteq> everlasting"
  shows "purgatorialFire \<noteq> infernalFire"
  using assms by metis

lemma different_names_would_distinguish_their_objects_if_each_had_exactly_one_naming_profile:
  fixes purgatory hell :: "'e"
    and storm :: "'f"
    and namedBy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "namedBy hell storm"
      "\<not> namedBy purgatory storm"
  shows "purgatory \<noteq> hell"
  using assms by metis

lemma the_account_of_paschas_grounds_an_exception_to_exclusively_infernal_location:
  fixes paschasius :: "'e"
    and baths underworld :: "'f"
    and placeOfPurification :: "'e \<Rightarrow> 'f"
  assumes "placeOfPurification paschasius = baths"
      "baths \<noteq> underworld"
  shows "\<not> ((\<forall> x. placeOfPurification x = underworld))"
  using assms by metis

lemma one_fire_can_have_unlike_effects_in_different_subjects:
  fixes fire :: "'e"
    and gold straw :: "'f"
    and effect :: "'e \<Rightarrow> 'f \<Rightarrow> 'g"
    and brightness smoke :: "'g"
  assumes "effect fire gold = brightness"
      "effect fire straw = smoke"
      "brightness \<noteq> smoke"
  shows "effect fire gold \<noteq> effect fire straw"
  using assms by metis

lemma the_argument_from_limbus_uses_a_monotonic_relation_between_dignity_and_proximity:
  fixes fathers purification :: "'e"
    and noHigherThan :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and adjacentToHell :: "'e \<Rightarrow> bool"
  assumes "noHigherThan purification fathers"
      "adjacentToHell fathers"
      "(\<forall> x y. noHigherThan x y \<longrightarrow> adjacentToHell y \<longrightarrow> adjacentToHell x)"
  shows "adjacentToHell purification"
  using assms by blast

lemma an_enduring_agent_can_have_a_temporally_bounded_effect:
  fixes fire :: "'e"
    and person :: "'f"
    and existsAt :: "'e \<Rightarrow> nat \<Rightarrow> bool"
    and actsAt :: "'e \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> bool"
    and later :: "nat"
  assumes "(\<forall> t. existsAt fire t)"
      "\<not> actsAt fire person later"
  shows "(\<exists> t. existsAt fire t \<and> \<not> actsAt fire person t)"
  using assms by blast

lemma different_ends_of_punishment_allow_different_descriptions_of_a_common_fire:
  fixes fire :: "'e"
    and cleansing affliction :: "'f"
    and serves :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "serves fire cleansing"
      "serves fire affliction"
      "cleansing \<noteq> affliction"
  shows "(\<exists> x y. x \<noteq> y \<and> serves fire x \<and> serves fire y)"
  using assms by blast

lemma a_dispensed_exception_does_not_violate_a_rule_expressly_restricted_to_ordinary_cases:
  fixes exceptional :: "'e"
    and usualPlace otherPlace :: "'f"
    and placeOf :: "'e \<Rightarrow> 'f"
    and ordinary :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. ordinary x \<longrightarrow> placeOf x = usualPlace)"
      "placeOf exceptional = otherPlace"
      "otherPlace \<noteq> usualPlace"
  shows "\<not> ordinary exceptional"
  using assms by metis

end
