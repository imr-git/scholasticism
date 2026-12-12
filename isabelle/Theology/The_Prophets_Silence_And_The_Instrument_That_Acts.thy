theory The_Prophets_Silence_And_The_Instrument_That_Acts
  imports The_Physicians_Apprentice_And_The_Inheritance_Of_The_Children Origins_Of_Voluntary_Motion
begin

lemma singular_continuity_in_the_mediator_leaves_room_for_permanent_saving_gifts_in_others:
  fixes needed :: "'g \<Rightarrow> bool" and inChrist inSaint :: "'g \<Rightarrow> 't \<Rightarrow> bool"
  assumes "\<And>g t. inChrist g t" "\<And>g t. needed g \<Longrightarrow> inSaint g t" "\<not> inSaint sign occasion"
  shows "(\<forall>t. inChrist sign t) \<and> \<not> needed sign \<and> ((\<forall>g. needed g \<longrightarrow> (\<forall>t. inSaint g t)) \<and> \<not> (\<forall>g t. inSaint g t))"
  using assms by blast

lemma an_instrument_with_a_known_end_is_an_agent_under_divine_motion:
  fixes a :: "'a" and giftHuman giftInternal giftMoved giftPassive :: "'a \<Rightarrow> bool" and giftAims giftKnows :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes giftPerson: "giftHuman a" and giftDep: "\<forall>x. giftHuman x \<longrightarrow> giftMoved x" and giftOrigin: "\<forall>x. giftHuman x \<longrightarrow> giftInternal x"
    and giftEndGiven: "\<forall>x. giftHuman x \<longrightarrow> (\<exists>g. giftAims x g)" and giftKnown: "\<forall>x g. giftAims x g \<longrightarrow> giftKnows x g"
    and giftInert: "\<And>x. giftPassive x \<Longrightarrow> \<not> giftInternal x"
  shows "\<exists>x. giftMoved x \<and> \<not> giftPassive x \<and> (\<exists>g. giftAims x g \<and> giftKnows x g)"
  using first_causation_and_known_internal_motion_have_a_common_instance[where a=a and human=giftHuman and movedByGod=giftMoved and internal=giftInternal and aims=giftAims and knows=giftKnows, OF giftPerson giftDep giftOrigin giftEndGiven giftKnown] giftInert by blast

lemma a_lapse_in_prophetic_manifestation_does_not_interrupt_every_disposition:
  fixes ready manifests :: "'t \<Rightarrow> bool"
  assumes "\<And>t. ready t" "manifests speak" "\<not> manifests silent"
  shows "(ready speak \<and> ready silent) \<and> (speak \<noteq> silent \<and> \<not> (\<forall>t. ready t \<longrightarrow> manifests t))"
  using assms by blast

lemma the_promise_of_abiding_requires_identification_of_the_gifts_that_abide:
  fixes dwells :: "'t \<Rightarrow> bool" and present :: "'g \<Rightarrow> 't \<Rightarrow> bool"
  assumes "\<And>t. dwells t" "\<And>t. dwells t \<Longrightarrow> present g t"
  shows "(\<forall>t. present g t) \<and> (\<exists>distribution :: bool \<Rightarrow> bool \<Rightarrow> bool.
    (\<forall>t. \<exists>x. distribution x t) \<and> \<not> (\<exists>x. \<forall>t. distribution x t))"
proof
  show "\<forall>t. present g t" using assms by blast
  show "\<exists>distribution :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>t. \<exists>x. distribution x t) \<and> \<not> (\<exists>x. \<forall>t. distribution x t)"
    by (rule exI[where x="\<lambda>x t. x = t"], auto)
qed

lemma a_stable_disposition_to_obey_can_remain_between_two_actual_promptings:
  fixes gift ready habit :: "'h \<Rightarrow> bool" and act :: "'h \<Rightarrow> 't \<Rightarrow> bool"
  assumes given: "gift g" and disp: "\<forall>h. gift h \<longrightarrow> ready h" and lasting: "\<forall>h. ready h \<longrightarrow> habit h" and quiet: "\<not> act g interval"
  shows "(habit g \<and> ready g) \<and> \<not> (\<forall>h. habit h \<longrightarrow> (\<forall>t. act h t))"
  using the_gifts_are_stable_dispositions[where gift=gift and lastingReadiness=ready and habit=habit and h=g, OF given disp lasting] assms by blast

lemma a_free_recipient_needs_an_operative_disposition_under_the_stated_rule:
  fixes moved freelyActs merelyPassive needsHabit :: "'a \<Rightarrow> bool"
  assumes "moved p" "freelyActs p" "\<And>x. merelyPassive x \<Longrightarrow> \<not> freelyActs x" "\<And>x. moved x \<Longrightarrow> freelyActs x \<Longrightarrow> needsHabit x"
  shows "(moved p \<and> \<not> merelyPassive p) \<and> needsHabit p"
  using assms by blast

lemma gregorys_restriction_applies_to_the_seven_under_their_connection:
  fixes necessary :: "nat \<Rightarrow> bool" and abides :: "nat \<Rightarrow> 't \<Rightarrow> bool"
  assumes fear: "necessary 0" and wisdom: "necessary 6"
    and connection: "\<And>i. necessary 0 \<Longrightarrow> necessary 6 \<Longrightarrow> i \<le> 6 \<Longrightarrow> necessary i"
    and gregory: "\<And>i t. necessary i \<Longrightarrow> abides i t"
  shows "\<forall>i\<le>6. \<forall>t. abides i t"
  using necessity_at_both_ends_requires_a_further_rule_to_reach_the_middle_gifts[where necessary=necessary, OF fear wisdom connection] gregory by blast

end
