theory CausesXIV
  imports Main
begin

text \<open>DM XIV.1, paragraphs 1–5. A property such as warmth ordinarily needs a subject in which to
    exist. The subject is part of the whole we describe as a warm body. To analyze warmth itself,
    however, we need not treat the body as one of the constituents of warmth.\<close>
lemma dm_14_01_subject_of_an_accident:
    fixes inheres materiallySupports constituentOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and constitutedBy :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and simpleForm :: "'a \<Rightarrow> bool"
      and s f whole :: "'a"
    assumes premise_inherence: "inheres f s"
      and premise_support: "inheres f s \<longrightarrow> materiallySupports s f"
      and premise_whole_rule: "constitutedBy whole s f"
      and premise_component: "constitutedBy whole s f \<longrightarrow> constituentOf s whole"
      and premise_simple_form: "simpleForm f"
      and premise_simplicity: "simpleForm f \<longrightarrow> \<not> constituentOf s f"
    shows "materiallySupports s f \<and> constituentOf s whole \<and> \<not> constituentOf s f"
  using assms by blast

text \<open>DM XIV.2, paragraphs 4–8, 11–12. If a substance already has the capacity to bear a property,
    no extra feature is needed to give it that same capacity. The property’s actual presence in
    the substance realizes the capacity. For particular properties a further property can still
    serve as the immediate bearer.\<close>
lemma dm_14_02_immediate_reception:
    fixes canReceiveThroughItsOwnNature requiresAnAdditionalCapacity actuallyInheres directlyReceives :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and s f :: "'a"
    assumes premise_capacity: "canReceiveThroughItsOwnNature s f"
      and premise_addition: "requiresAnAdditionalCapacity s f \<longrightarrow> \<not> canReceiveThroughItsOwnNature s f"
      and premise_inherence: "actuallyInheres f s"
      and premise_immediacy: "actuallyInheres f s \<and> \<not> requiresAnAdditionalCapacity s f \<longrightarrow> directlyReceives s f"
    shows "directlyReceives s f"
  using assms by blast

text \<open>DM XIV.3, paragraphs 2, 15–16, 36–44, 60. Suárez treats bodily dimensions as something the
    human body’s matter bears. The soul is spiritual, and the whole human being can be called
    extended because its matter has dimensions. Created spirits can bear properties appropriate
    to them. Compatible bodily properties may survive a change of substantial form.\<close>
lemma dm_14_03_subject_of_quantity:
    fixes inheres inheresInPartIn givesDimensionsTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and extended :: "'a \<Rightarrow> bool"
      and compositeOf :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and q m soul body :: "'a"
    assumes premise_subjects: "inheres q m \<or> inheresInPartIn q soul"
      and premise_incorporeal: "inheresInPartIn q soul \<longrightarrow> extended soul"
      and premise_spirit: "\<not> extended soul"
      and premise_whole: "compositeOf body m soul"
      and premise_denomination: "inheres q m \<and> compositeOf body m soul \<longrightarrow> givesDimensionsTo q body"
    shows "inheres q m \<and> givesDimensionsTo q body \<and> \<not> inheresInPartIn q soul"
  using assms by blast

text \<open>DM XIV.3, paragraphs 36–41, 44, 60. Suppose the material subject persists and the new form
    introduces nothing that would displace its quantity. Suárez then sees no obstacle to the very
    same quantity persisting across the change. He presents actual persistence under those
    conditions as the more probable natural account.\<close>
lemma dm_14_03_persistence_of_quantity:
    fixes sameMaterialSubject compatibleDisposition destroyedIn otherCauseOfLoss remainsTheSameIndividualThrough :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and q m change :: "'a"
    assumes premise_identity: "sameMaterialSubject m change \<and> compatibleDisposition q change"
      and premise_loss: "destroyedIn q change \<longrightarrow> \<not> sameMaterialSubject m change \<or> \<not> compatibleDisposition q change \<or> otherCauseOfLoss q change"
      and premise_no_other: "\<not> otherCauseOfLoss q change"
      and premise_continuity: "\<not> destroyedIn q change \<longrightarrow> remainsTheSameIndividualThrough q change"
    shows "remainsTheSameIndividualThrough q change"
  using assms by blast

text \<open>DM XIV.4, paragraphs 6–12. One property may directly support another when it suffices for the
    specific difference the second makes to its subject. The substance can then support the
    second property indirectly. At least one link in the sequence must be a property borne
    directly by the substance.\<close>
lemma dm_14_04_proximate_accidental_subject:
    fixes immediatelyInheres sufficientForEffect indirectlySupportsAsSubject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and supportedThroughAnIntermediateBearer :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and color quantity body :: "'a"
    assumes premise_proximate: "immediatelyInheres color quantity"
      and premise_root: "immediatelyInheres quantity body"
      and premise_mediation: "immediatelyInheres color quantity \<and> immediatelyInheres quantity body \<longrightarrow> supportedThroughAnIntermediateBearer color quantity body"
      and premise_sufficiency: "sufficientForEffect quantity color"
      and premise_remoteness: "supportedThroughAnIntermediateBearer color quantity body \<and> sufficientForEffect quantity color \<longrightarrow> indirectlySupportsAsSubject body color"
    shows "supportedThroughAnIntermediateBearer color quantity body \<and> indirectlySupportsAsSubject body color"
  using assms by blast

end
