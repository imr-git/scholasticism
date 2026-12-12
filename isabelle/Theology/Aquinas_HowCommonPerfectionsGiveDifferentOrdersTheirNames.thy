theory Aquinas_HowCommonPerfectionsGiveDifferentOrdersTheirNames
  imports Aquinas_NaturalEndowmentAndTheCompletionOfAnOrderByGrace
begin

lemma a_common_description_only_bars_a_proper_title_if_the_description_and_the_title_have_identical_extension:
  fixes lower higher :: "'spirit"
    and messenger hasPower namedAngel :: "'spirit \<Rightarrow> bool"
  assumes "\<forall> x. messenger x \<and> hasPower x"
    "namedAngel lower \<and> \<not> namedAngel higher"
  shows "(messenger lower \<and> messenger higher) \<and> (hasPower higher \<and> \<not> namedAngel higher) \<and> \<not> (\<forall> x. messenger x \<longrightarrow> namedAngel x)"
  using assms by blast

lemma the_psalms_confession_that_the_lord_is_god_excludes_a_created_lord_only_on_an_unqualified_use_of_the_name:
  fixes god minister :: "'being"
    and supreme rulesByGift :: "'being \<Rightarrow> bool"
  assumes "supreme god"
    "\<forall> x. supreme x \<longrightarrow> x = god"
    "rulesByGift minister"
    "minister \<noteq> god"
  shows "(supreme god \<and> \<not> supreme minister) \<and> \<not> (\<forall> x. rulesByGift x \<longrightarrow> supreme x)"
  using assms by blast

lemma sharing_the_function_of_government_does_not_identify_the_command_with_arranging_or_leading_its_execution:
  fixes directive disposition leading :: "'act"
    and governing :: "'act \<Rightarrow> bool"
  assumes "governing directive \<and> governing disposition \<and> governing leading"
    "directive \<noteq> leading"
  shows "(governing disposition \<and> directive \<noteq> leading) \<and> \<not> (\<forall> a b. governing a \<longrightarrow> governing b \<longrightarrow> a = b)"
  using assms by blast

lemma ruling_some_messengers_does_not_entail_ruling_every_company_engaged_in_an_execution:
  fixes arch principality angel further :: "'order"
    and governs :: "'order \<Rightarrow> 'order \<Rightarrow> bool"
  assumes "governs arch angel \<and> governs principality angel"
    "governs principality further \<and> \<not> governs arch further"
  shows "arch \<noteq> principality \<and> \<not> (\<forall> a b c. governs a c \<longrightarrow> governs b c \<longrightarrow> a = b)"
  using assms by metis

lemma the_shared_knowledge_of_seraph_and_cherub_is_compatible_with_a_special_name_for_one_of_them:
  fixes cherub seraph :: "'order"
    and knowledge love :: "'gift"
    and has namedFor :: "'order \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes "namedFor cherub knowledge"
    "has seraph knowledge"
    "seraph \<noteq> cherub"
    "has cherub love \<and> has seraph love"
  shows "(has seraph knowledge \<and> has seraph love) \<and> namedFor cherub knowledge \<and> \<not> (\<forall> a. has a knowledge \<longrightarrow> a = cherub)"
  using a_gift_that_names_one_order_can_belong_to_another_order[where cherub=cherub and seraph=seraph and knowledge=knowledge and has=has and namedFor=namedFor, OF assms(1-3)] assms(2,4) by blast

lemma calling_every_knower_and_lover_a_seat_of_god_would_not_make_each_of_them_a_member_of_the_named_order_of_thrones:
  fixes throne cherub :: "'order"
    and knows loves seat namedThrone :: "'order \<Rightarrow> bool"
  assumes "knows throne \<and> loves throne \<and> knows cherub \<and> loves cherub"
    "\<forall> x. knows x \<longrightarrow> loves x \<longrightarrow> seat x"
    "namedThrone throne \<and> \<not> namedThrone cherub"
  shows "(seat throne \<and> seat cherub) \<and> \<not> (\<forall> x. seat x \<longrightarrow> namedThrone x)"
  using assms by blast

lemma ezekiels_identification_at_the_chebar_supplies_the_name_of_the_living_creatures_seen_in_the_first_vision:
  fixes first later :: "'vision"
    and seen :: "'vision \<Rightarrow> 'creature"
    and living recognizedCherub :: "'creature \<Rightarrow> bool"
  assumes "living (seen first)"
    "recognizedCherub (seen later)"
    "seen later = seen first"
  shows "(living (seen first) \<and> recognizedCherub (seen first)) \<and> (\<exists> x. living x \<and> recognizedCherub x)"
  using assms by metis

lemma the_scriptural_occurrence_of_an_angelic_name_does_not_itself_fix_the_position_of_the_named_order:
  fixes principality virtue :: "'order"
    and named :: "'order \<Rightarrow> bool"
    and first second :: "'order \<Rightarrow> nat"
  assumes "named principality \<and> named virtue"
    "first principality < first virtue"
    "second virtue < second principality"
  shows "(named principality \<and> named virtue) \<and> \<not> (\<forall> x y. named x \<longrightarrow> named y \<longrightarrow> first x < first y \<longrightarrow> second x < second y)"
  using assms by (meson less_asym)

lemma the_classification_of_a_human_by_rationality_can_preserve_sensation_and_a_participated_intelligence_without_using_either_as_the_proper_difference:
  fixes human :: "'kind"
    and sense reason simple :: "'perfection"
    and possesses proportionate names :: "'kind \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes "possesses human sense \<and> possesses human reason \<and> possesses human simple"
    "proportionate human reason \<and> \<not> proportionate human sense \<and> \<not> proportionate human simple"
    "\<forall> k p. names k p \<longleftrightarrow> proportionate k p"
  shows "(names human reason \<and> \<not> names human sense \<and> \<not> names human simple) \<and> \<not> (\<forall> p. possesses human p \<longrightarrow> names human p)"
  using assms by blast

lemma a_higher_orders_excess_with_respect_to_a_lower_perfection_explains_why_shared_possession_preserves_the_lower_orders_proper_title:
  fixes higher lower :: "'order"
    and light :: "'gift"
    and has names exceeds :: "'order \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes "has higher light \<and> has lower light"
    "exceeds higher light"
    "\<forall> x p. exceeds x p \<longrightarrow> \<not> names x p"
    "names lower light"
  shows "(has higher light \<and> \<not> names higher light) \<and> (has lower light \<and> names lower light) \<and> higher \<noteq> lower"
  using a_shared_perfection_need_not_supply_each_orders_proper_name[where higher=higher and lower=lower and illumination=light and possesses=has and characteristicallyNamedFor=names and possessedByExcess=exceeds, OF assms(1-3)] assms(1,4) by metis

lemma gregorys_external_assignments_distinguish_greater_announcements_miracles_and_restraining_opposition_even_when_every_order_serves_god:
  fixes virtue power :: "'order"
    and miracle restraint :: "'work"
    and service :: "'order \<Rightarrow> 'work"
    and servesGod :: "'order \<Rightarrow> bool"
  assumes "service virtue = miracle \<and> service power = restraint"
    "miracle \<noteq> restraint"
    "\<forall> ordr. servesGod ordr"
  shows "(servesGod virtue \<and> servesGod power) \<and> virtue \<noteq> power \<and> \<not> (\<forall> a b. servesGod a \<longrightarrow> servesGod b \<longrightarrow> service a = service b)"
  using assms by metis

lemma immediate_message_to_humans_and_a_simple_common_manifestation_supply_two_different_accounts_of_the_lowest_orders_name:
  fixes low high :: "'order"
    and manifests extra directlyToUs :: "'order \<Rightarrow> bool"
  assumes "manifests low \<and> manifests high"
    "\<not> extra low \<and> extra high"
    "directlyToUs low \<and> \<not> directlyToUs high"
  shows "(manifests low \<and> \<not> extra low \<and> directlyToUs low) \<and> (manifests high \<and> \<not> directlyToUs high) \<and> \<not> (\<forall> ordr. manifests ordr \<longrightarrow> directlyToUs ordr)"
  using assms by blast

lemma possessing_a_power_of_operation_is_weaker_than_the_constancy_in_receiving_and_acting_that_names_the_order_of_virtues:
  fixes virtue other :: "'order"
    and power firmToReceive firmToAct title :: "'order \<Rightarrow> bool"
  assumes "power virtue \<and> power other"
    "firmToReceive virtue \<and> firmToAct virtue"
    "\<not> firmToAct other"
    "\<forall> ordr. title ordr \<longleftrightarrow> firmToReceive ordr \<and> firmToAct ordr"
  shows "(title virtue \<and> \<not> title other) \<and> \<not> (\<forall> ordr. power ordr \<longrightarrow> title ordr)"
  using assms by blast

lemma a_dominion_can_receive_authority_from_its_source_while_retaining_the_freedom_from_servility_signified_by_its_name:
  fixes god dominion :: "'being"
    and origin free steadfast seeks rules :: "'being \<Rightarrow> bool"
    and receivesFrom :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "origin god"
    "\<forall> x. origin x \<longrightarrow> x = god"
    "receivesFrom dominion god"
    "dominion \<noteq> god"
    "free dominion \<and> steadfast dominion \<and> seeks dominion"
    "\<forall> x. receivesFrom x god \<longrightarrow> steadfast x \<longrightarrow> rules x"
  shows "(origin god \<and> rules dominion \<and> \<not> origin dominion) \<and> (free dominion \<and> seeks dominion) \<and> \<not> (\<forall> x. rules x \<longrightarrow> origin x)"
  using assms by blast

lemma issuing_a_directive_arranging_its_execution_and_leading_those_who_carry_it_out_identify_three_distinct_offices:
  fixes dominion power prince :: "'order"
    and command arrange lead :: "'work"
    and duty :: "'order \<Rightarrow> 'work"
  assumes "duty dominion = command \<and> duty power = arrange \<and> duty prince = lead"
    "command \<noteq> arrange \<and> command \<noteq> lead \<and> arrange \<noteq> lead"
  shows "dominion \<noteq> power \<and> dominion \<noteq> prince \<and> power \<noteq> prince"
  using assms by metis

lemma an_archangel_can_lead_one_order_and_receive_direction_from_another_without_being_the_highest_of_the_three:
  fixes angel arch prince :: "'order"
    and degree :: "'order \<Rightarrow> nat"
    and leads :: "'order \<Rightarrow> 'order \<Rightarrow> bool"
  assumes "degree angel < degree arch \<and> degree arch < degree prince"
    "\<forall> a b. degree b < degree a \<longrightarrow> leads a b"
  shows "(leads arch angel \<and> leads prince arch) \<and> degree angel < degree prince \<and> \<not> (\<forall> a. degree a \<le> degree arch)"
  using assms by (meson less_trans not_le)

lemma the_three_images_of_fire_distinguish_direction_effect_on_a_recipient_and_the_communication_of_light:
  fixes seraph pupil :: "'angel"
    and upward hot bright :: "'angel \<Rightarrow> bool"
    and directed lit :: "'angel \<Rightarrow> bool"
    and kindles purges illuminates :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "upward seraph \<and> hot seraph \<and> bright seraph"
    "\<forall> a. upward a \<longrightarrow> directed a"
    "\<forall> a. hot a \<longrightarrow> kindles a pupil \<and> purges a pupil"
    "\<forall> a. bright a \<longrightarrow> lit a \<and> illuminates a pupil"
  shows "(directed seraph \<and> lit seraph) \<and> (kindles seraph pupil \<and> purges seraph pupil \<and> illuminates seraph pupil)"
  using assms by blast

lemma the_fullness_expressed_by_cherubim_includes_received_illumination_contemplation_of_order_and_the_communication_of_knowledge:
  fixes cherub recipient :: "'angel"
    and sees receives contemplates full :: "'angel \<Rightarrow> bool"
    and teaches :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "sees cherub"
    "receives cherub"
    "\<forall> a. sees a \<longrightarrow> receives a \<longrightarrow> contemplates a"
    "\<forall> a. receives a \<longrightarrow> contemplates a \<longrightarrow> full a"
    "\<forall> a. full a \<longrightarrow> teaches a recipient"
  shows "(sees cherub \<and> receives cherub \<and> contemplates cherub) \<and> (full cherub \<and> teaches cherub recipient)"
  using assms by blast

lemma a_higher_excellence_that_includes_the_lower_one_need_not_be_included_in_the_lower_excellence:
  fixes throne cherub seraph :: "'order"
    and access fullness ardor :: "'order \<Rightarrow> bool"
  assumes "access throne \<and> \<not> fullness throne \<and> \<not> ardor throne"
    "fullness cherub \<and> ardor seraph"
    "\<forall> a. fullness a \<or> ardor a \<longrightarrow> access a"
  shows "(access cherub \<and> access seraph) \<and> \<not> (\<forall> a. access a \<longrightarrow> fullness a \<or> ardor a)"
  using assms by blast

lemma the_seats_analogy_reverses_the_direction_of_support_while_preserving_receptivity_height_and_readiness:
  fixes seat sitter angel god :: "'being"
    and supports receives :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and ready raised :: "'being \<Rightarrow> bool"
  assumes "supports seat sitter \<and> receives seat sitter"
    "supports god angel \<and> receives angel god"
    "raised angel \<and> ready angel"
    "\<not> supports angel god"
  shows "(supports seat sitter \<and> receives seat sitter) \<and> (raised angel \<and> ready angel \<and> receives angel god) \<and> (supports god angel \<and> \<not> supports angel god) \<and> \<not> (\<forall> a b. receives a b \<longrightarrow> supports a b)"
  using assms by blast

end
