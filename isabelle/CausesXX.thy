theory CausesXX
  imports Main
begin

text \<open>DM XX.1, paragraphs 8–16, 18, 22, 29. The first material subject cannot come into existence
    by a change in earlier matter. If it owes its entire existence to the first productive cause,
    its origin is a case of creation. An actual case establishes possibility. To conclude that
    all dependent beings have one creator requires an additional argument for the uniqueness of
    the first cause.\<close>
lemma dm_20_01_origin_of_participated_being:
    fixes receivesWholeBeingFrom presupposesSubject createdBy canBeCreatedBy :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and m first :: "'a"
    assumes premise_origin: "receivesWholeBeingFrom m first"
      and premise_subject: "\<not> (\<exists> s. presupposesSubject m s)"
      and premise_division: "receivesWholeBeingFrom m first \<longrightarrow> createdBy m first \<or> (\<exists> s. presupposesSubject m s)"
      and premise_actual_possible: "createdBy m first \<longrightarrow> canBeCreatedBy m first"
    shows "createdBy m first \<and> canBeCreatedBy m first"
  using assms by blast

text \<open>DM XX.1, paragraphs 8, 18, 22, 29. The example of matter alone cannot establish the origin of
    all dependent things. Supply two further premises. All things that receive their existence
    have one first productive source, and their origin from this source presupposes no
    independently existing material. Their dependence at that origin then meets the account of
    creation.\<close>
lemma dm_20_01_one_first_creator:
    fixes receivesExistenceFromAnother :: "'a \<Rightarrow> bool"
      and receivesEntireBeingFrom independentlyPresupposedAtOrigin createdAtOriginBy :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and first :: "'a"
    assumes premise_universal: "\<forall> x. receivesExistenceFromAnother x \<longrightarrow> receivesEntireBeingFrom x first"
      and premise_firstness: "\<forall> x. receivesEntireBeingFrom x first \<longrightarrow> \<not> (\<exists> m. independentlyPresupposedAtOrigin m x)"
      and premise_creation: "\<forall> x. receivesEntireBeingFrom x first \<and> \<not> (\<exists> m. independentlyPresupposedAtOrigin m x) \<longrightarrow> createdAtOriginBy x first"
    shows "\<forall> x. receivesExistenceFromAnother x \<longrightarrow> createdAtOriginBy x first"
  using assms by blast

text \<open>DM XX.2, paragraphs 20–25, 36–43. Creating means supplying the entire thing without
    presupposing material supplied by another created cause. Suárez thinks it probable that doing
    this as principal agent requires unlimited power, which excludes every finite agent. He
    distinguishes the strength of that argument about possible powers from the evidence about
    actual cases.\<close>
lemma dm_20_02_power_to_create:
    fixes principallyCreates givesEntireExistenceWithoutPriorMaterial :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and unlimitedPower createdAgent divineAgent :: "'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_entire: "principallyCreates a e \<longrightarrow> givesEntireExistenceWithoutPriorMaterial a e"
      and premise_power: "givesEntireExistenceWithoutPriorMaterial a e \<longrightarrow> unlimitedPower a"
      and premise_creature: "createdAgent a \<longrightarrow> \<not> unlimitedPower a"
      and premise_uniqueness: "unlimitedPower a \<longrightarrow> divineAgent a"
    shows "(principallyCreates a e \<longrightarrow> divineAgent a) \<and> (createdAgent a \<longrightarrow> \<not> principallyCreates a e)"
  using assms by blast

text \<open>DM XX.3, paragraphs 1–2, 7–11. No creature has the natural power to create. Suárez
    nevertheless judges it more probable that God could enable an already existing creature to
    contribute instrumentally to a creation. The instrument would have to exist in order to act.
    It therefore could not contribute to its own first creation.\<close>
lemma dm_20_03_instrument_of_creation:
    fixes naturalInstrumentOfCreation raisedBeyondNaturalPower canServeAsInstrument instrumentOfFirstCreation :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and hasNaturalPowerToCreate existsBeforeItFirstExists :: "'a \<Rightarrow> bool"
      and i e :: "'a"
    assumes premise_natural_limit: "naturalInstrumentOfCreation i e \<longrightarrow> hasNaturalPowerToCreate i"
      and premise_finite: "\<not> hasNaturalPowerToCreate i"
      and premise_elevation: "raisedBeyondNaturalPower i e \<longrightarrow> canServeAsInstrument i e"
      and premise_presupposition: "instrumentOfFirstCreation i i \<longrightarrow> existsBeforeItFirstExists i"
      and premise_priority: "\<not> existsBeforeItFirstExists i"
    shows "\<not> naturalInstrumentOfCreation i e \<and> (raisedBeyondNaturalPower i e \<longrightarrow> canServeAsInstrument i e) \<and> \<not> instrumentOfFirstCreation i i"
  using assms by blast

text \<open>DM XX.4, paragraphs 10–17. From the creature’s side, being created is a real way it depends
    on its producer. Suárez distinguishes that dependence from the thing produced, while denying
    that it could exist separately. Creation presupposes no underlying subject that changes. We
    can describe its direction toward the creator in relational terms.\<close>
lemma dm_20_04_created_dependence:
    fixes createdDependenceOf wayOfDependingOnSource modallyDistinct presupposesSubject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and canExistOnItsOwn genuineChange :: "'a \<Rightarrow> bool"
      and d e :: "'a"
    assumes premise_origin: "createdDependenceOf d e"
      and premise_mode: "createdDependenceOf d e \<longrightarrow> wayOfDependingOnSource d e"
      and premise_modal: "wayOfDependingOnSource d e \<longrightarrow> modallyDistinct d e \<and> \<not> canExistOnItsOwn d"
      and premise_subject: "createdDependenceOf d e \<longrightarrow> \<not> (\<exists> s. presupposesSubject d s)"
      and premise_change: "genuineChange d \<longrightarrow> (\<exists> s. presupposesSubject d s)"
    shows "modallyDistinct d e \<and> \<not> canExistOnItsOwn d \<and> \<not> genuineChange d"
  using assms by blast

text \<open>DM XX.5, paragraphs 6–11. Something is created if its whole existence comes from its producer
    without a prior subject. Suárez argues that God could freely give existence in this way even
    to a creature whose duration had no first instant. An eternal existence that the creature
    possessed of intrinsic necessity would conflict with this dependence.\<close>
lemma dm_20_05_novelty_of_creation:
    fixes created receivesBeingWithoutSubject freelyProducedWithoutTemporalBeginning beginsInTime eternalByItsOwnNecessity :: "'a \<Rightarrow> bool"
      and e :: "'a"
    assumes premise_dependence: "created e \<longleftrightarrow> receivesBeingWithoutSubject e"
      and premise_hypothesis: "freelyProducedWithoutTemporalBeginning e"
      and premise_eternal: "freelyProducedWithoutTemporalBeginning e \<longrightarrow> receivesBeingWithoutSubject e \<and> \<not> beginsInTime e"
      and premise_intrinsic: "eternalByItsOwnNecessity e \<longrightarrow> \<not> receivesBeingWithoutSubject e"
    shows "created e \<and> \<not> beginsInTime e \<and> \<not> eternalByItsOwnNecessity e"
  using assms by blast

end
