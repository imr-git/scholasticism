theory AccidentsXLIII
  imports Main
begin

text \<open>DM XLIII.1, paragraphs 6–11, 14–15. A power enables its bearer to bring about or to receive
    a change. Resistance that actively counteracts something belongs on the first side. When one feature
    simply excludes another, incompatibility by itself supplies no third kind of power.\<close>
lemma dm_43_1_active_or_passive:
  fixes capacityForActivity initiates receives excludesByIncompatibility actsAsSource actsAsRecipient ::
        "'capacity \<Rightarrow> bool"
    and p :: "'capacity"
  assumes roles_of_power: "capacityForActivity p \<longrightarrow> initiates p \<or> receives p \<or> excludesByIncompatibility p"
    and incompatibility_alone: "excludesByIncompatibility p \<longrightarrow> \<not> capacityForActivity p"
    and active_role: "initiates p \<longrightarrow> actsAsSource p"
    and receptive_role: "receives p \<longrightarrow> actsAsRecipient p"
  shows "capacityForActivity p \<longrightarrow> actsAsSource p \<or> actsAsRecipient p"
  using assms by blast

text \<open>DM XLIII.2, paragraphs 1–3, 14–20. The very capacity that produces an internal act can also
    receive that act. Thinking illustrates how the active and receptive roles can have one bearer. This
    argument leaves room for distinct powers wherever one only acts and the other only receives.\<close>
lemma dm_43_2_one_faculty_two_respects:
  fixes actsAsSource actsAsRecipient purelyActive :: "'faculty \<Rightarrow> bool"
    and producesAct bearsAct :: "'faculty \<Rightarrow> 'performance \<Rightarrow> bool"
    and faculty :: "'faculty"
    and act :: "'performance"
    and other :: "'faculty"
  assumes one_capacity: "producesAct faculty act \<and> bearsAct faculty act"
    and two_roles_active: "producesAct faculty act \<longrightarrow> actsAsSource faculty"
    and two_roles_receptive: "bearsAct faculty act \<longrightarrow> actsAsRecipient faculty"
    and exclusively_active: "purelyActive other \<longrightarrow> \<not> actsAsRecipient other"
  shows "actsAsSource faculty \<and> actsAsRecipient faculty \<and> (purelyActive other \<longrightarrow> (faculty \<noteq> other))"
  using assms by blast

text \<open>DM XLIII.3, paragraphs 1–6. A power in the strict sense is a quality whose primary role is
    to enable an operation directly. A thing’s substantial constitution may enable the operation more
    remotely. A quality that contributes only incidentally to producing an effect also falls outside
    this strict sense.\<close>
lemma dm_43_3_proximate_operative_principle:
  fixes operativeCapacity quality proximate orderedPrimarilyToOperation remoteOnly onlyIncidentallyActs ::
        "'principle \<Rightarrow> bool"
    and p :: "'principle"
  assumes power_criterion: "operativeCapacity p \<longleftrightarrow> quality p \<and> proximate p \<and> orderedPrimarilyToOperation p"
    and remote_source: "remoteOnly p \<longrightarrow> \<not> proximate p"
    and incidental_contribution: "onlyIncidentallyActs p \<longrightarrow> \<not> orderedPrimarilyToOperation p"
  shows "(remoteOnly p \<or> onlyIncidentallyActs p) \<longrightarrow> \<not> operativeCapacity p"
  using assms by blast

text \<open>DM XLIII.4, paragraphs 4–7, 10–16, 22–25. What a capacity is naturally for depends on the
    act it enables. The bearer can acquire that capacity from an external source. Suárez also
    distinguishes a creature’s real capacity to receive a divinely produced effect from the bare logical
    consistency of a description.\<close>
lemma dm_43_4_natural_to_act:
  fixes categoricalPower definedByCharacteristicAct naturallyDirectedToExercise externallyConferred
        innateToSubject capacityToReceiveDivineAction positiveCapacity receptiveInNature mereConsistency ::
        "'capacity \<Rightarrow> bool"
    and p q :: "'capacity"
  assumes characteristic_role: "categoricalPower p \<longrightarrow> definedByCharacteristicAct p"
    and natural_end: "definedByCharacteristicAct p \<longrightarrow> naturallyDirectedToExercise p"
    and external_origin: "externallyConferred p \<longrightarrow> \<not> innateToSubject p"
    and capacity_to_receive: "capacityToReceiveDivineAction q \<longrightarrow> positiveCapacity q"
    and real_receptivity: "capacityToReceiveDivineAction q \<longrightarrow> receptiveInNature q"
    and stronger_than_consistency: "receptiveInNature q \<longrightarrow> \<not> mereConsistency q"
  shows "((categoricalPower p \<and> externallyConferred p \<longrightarrow> naturallyDirectedToExercise p \<and> \<not> innateToSubject p)
        \<and> (capacityToReceiveDivineAction q \<longrightarrow> positiveCapacity q)) \<and> (capacityToReceiveDivineAction q \<longrightarrow> \<not>
        mereConsistency q)"
  using assms by blast

text \<open>DM XLIII.5, paragraphs 2–7, 10–14. The characteristic act of an active power proceeds from
    it. The characteristic act of a receptive power occurs in and modifies it. For an agent, exercising
    a power is immediate even when the agent’s ultimate aim is a further effect.\<close>
lemma dm_43_5_correlative_acts:
  fixes actsAsSource actsAsRecipient operativePower receptivePower power :: "'a \<Rightarrow> bool"
    and corresponds proceedsFrom realizesCapacity characteristicExercise fitsCapacity :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and p a :: "'a"
  assumes production_by_power: "corresponds p a \<and> actsAsSource p \<longrightarrow> proceedsFrom a p"
    and reception_by_power: "corresponds p a \<and> actsAsRecipient p \<longrightarrow> realizesCapacity a p"
    and characteristic_pair: "corresponds p a \<and> (actsAsSource p \<or> actsAsRecipient p)"
    and productive_exercise: "operativePower p \<longrightarrow> (\<exists>t. proceedsFrom t p \<and> characteristicExercise t p)"
    and receptive_exercise: "receptivePower p \<longrightarrow> (\<exists>t. realizesCapacity t p \<and> characteristicExercise t p)"
    and division_of_powers: "power p \<longrightarrow> operativePower p \<or> receptivePower p"
    and distinct_and_proportionate: "characteristicExercise a p \<longrightarrow> fitsCapacity a p \<and> (a \<noteq> p)"
  shows "(proceedsFrom a p \<or> realizesCapacity a p) \<and> ((power p \<longrightarrow> (\<exists>t. characteristicExercise t p)) \<and>
        (characteristicExercise a p \<longrightarrow> fitsCapacity a p \<and> (a \<noteq> p)))"
  using assms by blast

text \<open>DM XLIII.6, paragraphs 2–9, 14–20, 25–26. An active capacity can explain its exercise even
    when both exist at the same time. A receptive capacity, by contrast, can be defined by the act that
    completes it. Causal priority, priority in definition and temporal priority are separate claims.\<close>
lemma dm_43_6_orders_of_priority:
  fixes whollyDirectedOutward :: "'a \<Rightarrow> bool"
    and activeCause efficientCause explanatorilyPrior receptiveFor definedThrough completedBy simultaneous
        earlier activeExercise addsAnIntrinsicFeature receptiveAct presupposesPower laterThan :: "'a \<Rightarrow> 'a \<Rightarrow>
        bool"
    and p a q b :: "'a"
  assumes production_order: "activeCause p a \<longrightarrow> efficientCause p a"
    and explanatory_priority: "efficientCause p a \<longrightarrow> explanatorilyPrior p a"
    and definition_by_act: "receptiveFor q b \<longrightarrow> definedThrough q b \<and> completedBy q b"
    and simultaneity: "simultaneous p a \<longrightarrow> \<not> earlier p a"
    and external_effect: "activeExercise p a \<and> whollyDirectedOutward a \<longrightarrow> \<not> addsAnIntrinsicFeature a p"
    and reception_requires_capacity: "receptiveAct q b \<longrightarrow> presupposesPower b q"
    and dependence_precludes_priority: "presupposesPower b q \<longrightarrow> \<not> laterThan q b"
  shows "((activeCause p a \<and> simultaneous p a \<longrightarrow> explanatorilyPrior p a \<and> \<not> earlier p a) \<and> (receptiveFor q b \<longrightarrow>
        definedThrough q b \<and> completedBy q b)) \<and> ((activeExercise p a \<and> whollyDirectedOutward a \<longrightarrow> \<not>
        addsAnIntrinsicFeature a p) \<and> (receptiveAct q b \<longrightarrow> \<not> laterThan q b))"
  using assms by blast

end
