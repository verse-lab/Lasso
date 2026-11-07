module

/-
  Soundness and completeness of `checkFair`, under the hypotheses of `modelCheckFairRoutedOfStep_empty_unsat` and
  `modelCheckFairRoutedOfStep_nonEmpty_sat`. An `.empty` branch is the shipped branch over the final table's snapshot
  (`checkSplit_empty`), and a run of the system stays in the part the core explored, so it is a run of the snapshot. A
  reported lasso was validated on the system, so that direction needs no invariant of the table. Adapted from the
  interned experiment (`InternedFairCorrect.lean`).

  Defines:
  - `internInit`: one step of the fold in `checkFair` that interns the initial states

  Proves:
  - `snapshot_explored`, `run_transfer`: a product run of the system never leaves the explored part, and is a run of the
    snapshot reading the same letters
  - `checkSplit_empty_unsat`, `check_empty_unsat`: soundness of a branch and of the core, with no finiteness assumed
  - `check_found`, `validate_sat`: a reported lasso carries one branch's automaton and conjuncts, and is a run violating
    that branch
  - `checkFair_empty_unsat`: (Soundness) an `.empty` result means every run of `sys` satisfies `φ`
  - `checkFair_nonEmpty_sat`: (Completeness) a `.nonEmpty` result yields a run of `sys` violating `φ`, through the
    reported lasso

  Sections:
  - What a search that reports nothing has explored
  - The snapshot as a finite system
  - From the system to the snapshot
  - Emptiness
  - Counterexamples
  - The entry point
-/

public import Lasso.InternNat.Lockstep
import all Lasso.InternNat.Check
import all Lasso.InternNat.Table
import all Lasso.SCC.StreettPruneFast

public section

namespace Lasso.InternNat

open Lasso

variable {α : Type u} [BEq α] [Hashable α]

/-! ## What a search that reports nothing has explored -/

section Explore

variable {S : Type w} [BEq S] [Hashable S] [LawfulBEq S] [LawfulHashable S] [Inhabited S]

theorem streettRunP_none_dead [LawfulBEq α] [LawfulHashable α] (tgba : TGBA α) (htwf : tgba.WellFormed)
    (step : LSys.StepFn α S) (dss : List (List (NNF.FairDisjunct α))) (init : List S)
    (fr : FiniteReach init (LSys.targets fun s => (step s).1)) {aux : StreettAuxF (S × Nat)}
    (h : streettRunP (CompiledSpec.of (streettRSpecOfStep tgba step dss)) 0
      (TGBAProduct.expandWithOptsOfStep tgba step (CompiledSpec.of (streettRSpecOfStep tgba step dss)))
      (TGBAProduct.initialStates tgba init) = (none, aux)) :
    ∀ p, Reachable (TGBAProduct.initialStates tgba init) (TGBAProduct.getSuccessorsOfStep tgba step) p →
      p ∈ aux.dead := by
  have hspec : streettRSpecOfStep tgba step dss
      = streettRSpecOf tgba (fun s => (step s).1) (fun s => (step s).2) dss :=
    streettRSpecOfStep_eq tgba _ _ dss
  have hexp : TGBAProduct.expandWithOptsOfStep tgba step
      = TGBAProduct.expandWithOpts tgba (fun s => (step s).1) (fun s => (step s).2) :=
    funext fun cs => TGBAProduct.expandWithOptsOfStep_eq tgba _ _ cs
  rw [hspec, hexp, streettRunP_eq] at h
  rw [TGBAProduct.getSuccessorsOfStep_eq']
  have hlift := streettRunF_eq (CompiledSpec.of (streettRSpecOf tgba (fun s => (step s).1) (fun s => (step s).2) dss))
    (CompiledSpec.of_wf _) 0 _ _ _ _
    (TGBAProduct.expand_coherent tgba (fun s => (step s).1) (fun s => (step s).2))
    (TGBAProduct.expandWithOpts_coherent tgba (fun s => (step s).1) (fun s => (step s).2) _)
    (TGBAProduct.expandWithOpts_bits tgba _ _ _ (CompiledSpec.of_wf _) (fun _ => rfl))
    (TGBAProduct.initialStates tgba init)
  rw [h] at hlift
  intro p hp
  have hdead := streettRun_none_dead _ (CompiledSpec.of_wf _) _ _ _
    (TGBAProduct.expand_coherent tgba (fun s => (step s).1) (fun s => (step s).2)) _
    (TGBAProduct.finiteReach tgba htwf _ _ init fr) (curRegions := 0) (by rw [← hlift]; rfl) p hp
  rw [← hlift] at hdead
  exact hdead


end Explore

variable {σ : Type v} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

/-! ## The snapshot as a finite system -/

/-- The snapshot's steps lead to ids of the table or to the sentinel, the table's size. -/
theorem snap_targets_le (sysStep : LSys.StepFn α σ) {F : IdTable σ} (hF : F.Indexed) (i : Nat) :
    ∀ st ∈ (snap sysStep F i).1, st.2 ≤ F.states.size := by
  intro st hst
  simp only [snap, internSys] at hst
  split at hst
  · obtain ⟨st', -, rfl⟩ := Array.mem_map.mp hst
    simp only [Std.HashMap.getD_eq_getD_getElem?]
    cases hj : F.ids[st'.2]? with
    | none => simp
    | some j => simpa using Nat.le_of_lt (IdTable.Indexed.lt hF hj)
  · simp at hst

/-- **The snapshot is finite**: from ids of the table it reaches only ids and the sentinel. -/
theorem snap_finiteReach (sysStep : LSys.StepFn α σ) {F : IdTable σ} (hF : F.Indexed) (init : List Nat)
    (hinit : ∀ i ∈ init, i ≤ F.states.size) :
    FiniteReach init (LSys.targets fun i => (snap sysStep F i).1) := by
  refine ⟨List.range (F.states.size + 1), fun i hi => List.mem_range.mpr ?_⟩
  induction hi with
  | base h => exact Nat.lt_succ_of_le (hinit _ h)
  | step _ ht _ =>
    simp only [LSys.targets, Array.mem_map] at ht
    obtain ⟨st, hst, rfl⟩ := ht
    exact Nat.lt_succ_of_le (snap_targets_le sysStep hF _ st hst)

/-- Every product state the snapshot reaches from the initial vertices is expanded, when the shipped first search
over the snapshot reports nothing and its bookkeeping names only expanded states. -/
theorem snapshot_explored [LawfulBEq α] [LawfulHashable α] (sysStep : LSys.StepFn α σ) {F : IdTable σ}
    (hF : F.Indexed) (tgba : TGBA α) (htwf : tgba.WellFormed) (dss : List (List (NNF.FairDisjunct α)))
    (initIds : List Nat) (hinit : ∀ i ∈ initIds, i < F.states.size) {aux : StreettAuxF Vertex}
    (hrun : streettRunP (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep F) dss)) 0
      (TGBAProduct.expandWithOptsOfStep tgba (snap sysStep F)
        (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep F) dss)))
      (TGBAProduct.initialStates tgba initIds) = (none, aux))
    (haux : AuxAll (fun v => F.Expanded sysStep v.1) aux) :
    ∀ p, Reachable (TGBAProduct.initialStates tgba initIds) (TGBAProduct.getSuccessorsOfStep tgba (snap sysStep F)) p →
      F.Expanded sysStep p.1 :=
  fun p hp => haux.dead p (streettRunP_none_dead tgba htwf (snap sysStep F) dss _
    (snap_finiteReach sysStep hF _ fun i hi => Nat.le_of_lt (hinit i hi)) hrun p hp)

/-! ## From the system to the snapshot -/

/-- One step of the system out of an expanded state is one step of the snapshot: the same letter, the target read
through the table, and the source labelled alike. -/
theorem snapshot_step (sysStep : LSys.StepFn α σ) {F : IdTable σ} (hF : F.Indexed) {i : Nat}
    (hexp : F.Expanded sysStep i) {s : σ} (hs : F.states[i]? = some s) {st : LStep α σ}
    (hst : st ∈ LSys.totalize (fun s => (sysStep s).1) s) :
    ∃ j, F.ids[st.2]? = some j ∧ (st.1, j) ∈ LSys.totalize (fun i => (snap sysStep F i).1) i ∧
      (snap sysStep F i).2 = (sysStep s).2 := by
  have hi := Array.getElem?_eq_some_iff.mp hs
  obtain ⟨s₀, hs₀, hids⟩ := hexp
  have hss : s₀ = s := Option.some.inj (hs₀.symm.trans hs)
  subst hss
  have hsnap : snap sysStep F i = ((sysStep s₀).1.map fun st => (st.1, F.ids.getD st.2 F.states.size),
      (sysStep s₀).2) := by
    simp [snap, internSys, hi.1, hi.2]
  have htot : LSys.totalize (fun i => (snap sysStep F i).1) i = LSys.totalizeAt (snap sysStep F i).1 i := rfl
  rw [htot, hsnap]
  rw [LSys.mem_totalize] at hst
  split at hst
  · next he =>
    subst hst
    refine ⟨i, (hF s₀ i).mpr hs, ?_, rfl⟩
    unfold LSys.totalizeAt
    split
    · simp
    · next hc => exact absurd (by simpa using he) hc
  · next he =>
    obtain ⟨j, hj⟩ := hids st hst
    refine ⟨j, hj, ?_, rfl⟩
    unfold LSys.totalizeAt
    split
    · next hc => exact absurd (by simpa using hc) he
    · exact Array.mem_map.mpr ⟨st, hst, by simp [Std.HashMap.getD_eq_getD_getElem?, hj]⟩


/-- **A product run of the system stays inside the explored part**, and so is a run of the snapshot reading the same
letters. Each position of the run has an id whose product state is reachable on the snapshot, hence expanded, so the
run's next step is a step of the snapshot to the next state's id. -/
theorem run_transfer (sysStep : LSys.StepFn α σ) {F : IdTable σ} (hF : F.Indexed) (tgba : TGBA α)
    (initial : List σ) (initIds : List Nat)
    (hexpl : ∀ p, Reachable (TGBAProduct.initialStates tgba initIds)
      (TGBAProduct.getSuccessorsOfStep tgba (snap sysStep F)) p → F.Expanded sysStep p.1)
    (hinit : ∀ s ∈ initial, ∃ i, F.ids[s]? = some i ∧ i ∈ initIds)
    {τ : Nat → TGBAProduct.Edge σ α}
    (hτ : (TGBAProduct.toSpec tgba (fun s => (sysStep s).1) (fun s => (sysStep s).2) initial).isRun τ) :
    ∃ ρ' : Nat → LSys.Edge α Nat,
      (LSys.toSpec (fun i => (snap sysStep F i).1) initIds (fun i => (snap sysStep F i).2)).isRun ρ' ∧
      LSys.valuation (fun i => (snap sysStep F i).2) ρ'
        = LSys.valuation (fun s => (sysStep s).2) (fun n => ((τ n).1, (τ n).2.1)) := by
  obtain ⟨hinit0, hstep⟩ := hτ
  have hinit0 : ((τ 0).1, (τ 0).2.2.1) ∈ TGBAProduct.initialStates tgba initial := hinit0
  have hs0 : (τ 0).1 ∈ initial ∧ (τ 0).2.2.1 ∈ tgba.initialStates.toList := by
    simp only [TGBAProduct.initialStates, List.mem_flatMap, List.mem_map] at hinit0
    obtain ⟨s, hs, q, hq, he⟩ := hinit0
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact ⟨h1 ▸ hs, h2 ▸ hq⟩
  -- one step of the run, read on the snapshot
  have hone : ∀ n i, F.ids[(τ n).1]? = some i →
      Reachable (TGBAProduct.initialStates tgba initIds) (TGBAProduct.getSuccessorsOfStep tgba (snap sysStep F))
        (i, (τ n).2.2.1) →
      ∃ j, F.ids[(τ (n + 1)).1]? = some j ∧
        Reachable (TGBAProduct.initialStates tgba initIds) (TGBAProduct.getSuccessorsOfStep tgba (snap sysStep F))
          (j, (τ (n + 1)).2.2.1) ∧
        ((τ n).2.1.1, j) ∈ LSys.totalize (fun i => (snap sysStep F i).1) i ∧
        (snap sysStep F i).2 = (sysStep (τ n).1).2 := by
    intro n i hi hreach
    obtain ⟨⟨htr, hcompat, hst⟩, hdst⟩ := hstep n
    have hdst : ((τ n).2.1.2, (τ n).2.2.2.target) = ((τ (n + 1)).1, (τ (n + 1)).2.2.1) := hdst
    have hs : F.states[i]? = some (τ n).1 := (hF _ _).mp hi
    obtain ⟨j, hj, hmem, hlabel⟩ := snapshot_step sysStep hF (hexpl _ hreach) hs hst
    have hsucc : (j, (τ (n + 1)).2.2.1) ∈
        TGBAProduct.getSuccessorsOfStep tgba (snap sysStep F) (i, (τ n).2.2.1) := by
      rw [TGBAProduct.getSuccessorsOfStep_eq', TGBAProduct.getSuccessors_mem_iff]
      refine ⟨_, hmem, _, htr, ?_, rfl, (Prod.mk.inj hdst).2⟩
      simpa [hlabel] using hcompat
    refine ⟨j, ?_, Reachable.step hreach hsucc, hmem, hlabel⟩
    rw [← (Prod.mk.inj hdst).1]
    exact hj
  -- every position of the run has an id and an explored product state
  have hkey : ∀ n, ∃ i, F.ids[(τ n).1]? = some i ∧
      Reachable (TGBAProduct.initialStates tgba initIds) (TGBAProduct.getSuccessorsOfStep tgba (snap sysStep F))
        (i, (τ n).2.2.1) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨i, hi, hiI⟩ := hinit _ hs0.1
      refine ⟨i, hi, .base ?_⟩
      simp only [TGBAProduct.initialStates, List.mem_flatMap, List.mem_map]
      exact ⟨i, hiI, _, hs0.2, rfl⟩
    | succ n ih =>
      obtain ⟨i, hi, hreach⟩ := ih
      obtain ⟨j, hj, hreach', -⟩ := hone n i hi hreach
      exact ⟨j, hj, hreach'⟩
  let idx : Nat → Nat := fun n => (F.ids[(τ n).1]?).getD 0
  have hidx : ∀ n, F.ids[(τ n).1]? = some (idx n) := by
    intro n
    obtain ⟨i, hi, -⟩ := hkey n
    simp [idx, hi]
  have hrun : ∀ n, ((τ n).2.1.1, idx (n + 1)) ∈ LSys.totalize (fun i => (snap sysStep F i).1) (idx n) ∧
      (snap sysStep F (idx n)).2 = (sysStep (τ n).1).2 := by
    intro n
    obtain ⟨i, hi, hreach⟩ := hkey n
    obtain ⟨j, hj, -, hmem, hlabel⟩ := hone n i hi hreach
    have hi' : idx n = i := Option.some.inj ((hidx n).symm.trans hi)
    have hj' : idx (n + 1) = j := Option.some.inj ((hidx (n + 1)).symm.trans hj)
    rw [hi', hj']
    exact ⟨hmem, hlabel⟩
  refine ⟨fun n => (idx n, ((τ n).2.1.1, idx (n + 1))), ⟨?_, fun n => ⟨(hrun n).1, rfl⟩⟩, ?_⟩
  · obtain ⟨i, hi, hiI⟩ := hinit _ hs0.1
    have h0 : idx 0 = i := Option.some.inj ((hidx 0).symm.trans hi)
    show idx 0 ∈ initIds
    rw [h0]
    exact hiI
  · funext n a
    simp only [LSys.valuation, (hrun n).2]


/-! ## Emptiness -/

section Sound

variable [LawfulBEq α] [LawfulHashable α] [DecidableEq α]

/-- **Soundness of one branch**: when the core reports `.empty` on a table that indexes the initial states, every run
of the system satisfying the hoisted conjuncts satisfies the kept property. No finiteness of the system is assumed:
the search terminated, and what it explored is closed under the product's successors. -/
theorem checkSplit_empty_unsat (sysStep : LSys.StepFn α σ) (kept : Formula α)
    (dss : List (List (NNF.FairDisjunct α))) (initial : List σ) (initIds : List Nat) (st : St (IdTable σ))
    (hst : st.table.Indexed) (hinitI : ∀ i ∈ initIds, i < st.table.states.size)
    (hinit : ∀ s ∈ initial, ∃ i, st.table.ids[s]? = some i ∧ i ∈ initIds) {n : Nat} {st' : St (IdTable σ)}
    (h : checkSplit (internSys sysStep) kept dss initIds st = (.empty n, st'))
    (ρ : Nat → LSys.Edge α σ)
    (hρ : (LSys.toSpec (fun s => (sysStep s).1) initial (fun s => (sysStep s).2)).isRun ρ)
    (hdss : ∀ ds ∈ dss, ∃ d ∈ ds, NNF.FairDisjunct.holds (LSys.valuation (fun s => (sysStep s).2) ρ) d) :
    Formula.directSatisfies (LSys.valuation (fun s => (sysStep s).2) ρ) kept := by
  by_contra hviol
  obtain ⟨hF, hext, tgba, aux, htg, hrun, haux, hG⟩ := checkSplit_empty sysStep kept dss initIds st hst hinitI h
  have hinitF : ∀ i ∈ initIds, i < st'.table.states.size :=
    fun i hi => Nat.lt_of_lt_of_le (hinitI i hi) hext.size_le
  have hexpl := snapshot_explored sysStep hF tgba (ltl3ba_wellFormed _ htg) dss initIds hinitF hrun haux
  obtain ⟨τ, hproj, hτ, -⟩ := TGBAProduct.gsp_correct2 tgba _ _ initial hρ
    ((ltl3ba_accepts _ htg _).mpr ((Formula.toNNF_correct_neg _ kept).mp hviol))
  subst hproj
  obtain ⟨ρ', hρ', hval⟩ := run_transfer sysStep hF tgba initial initIds hexpl
    (fun s hs => let ⟨i, hi, hiI⟩ := hinit s hs; ⟨i, IdTable.Extends.ids hst hF hext hi, hiI⟩) hτ
  have hkept := modelCheckPruneSplit_empty_unsat kept dss initIds (fun i => (snap sysStep st'.table i).1)
    (fun i => (snap sysStep st'.table i).2) (snap_finiteReach sysStep hF _ fun i hi => Nat.le_of_lt (hinitF i hi))
    ((modelCheckPruneSplitOfStep_eq kept dss initIds _ _).symm.trans hG) ρ' hρ' (by rw [hval]; exact hdss)
  rw [hval] at hkept
  exact hviol hkept

omit [LawfulHashable α] [DecidableEq α] in
/-- An `.empty` verdict over the branches is an `.empty` verdict of every branch, each run on a table that extends
the one the branches started from. -/
theorem checkBranches_empty (sysStep : LSys.StepFn α σ) (dss : List (List (NNF.FairDisjunct α)))
    (initIds : List Nat) :
    ∀ (bs : List (List (List (NNF.FairDisjunct α)) × List (NNF α))) (explored : Nat) (st : St (IdTable σ)),
      st.table.Indexed → (∀ i ∈ initIds, i < st.table.states.size) → ∀ {n : Nat},
      (checkBranches (internSys sysStep) dss initIds bs explored st).1 = .empty n →
      ∀ b ∈ bs, ∃ st₀ : St (IdTable σ), st₀.table.Indexed ∧ st.table.Extends st₀.table ∧
        ∃ m st₁, checkSplit (internSys sysStep) (keptProperty b.2) (dss ++ b.1) initIds st₀ = (.empty m, st₁) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ b hb; simp at hb
  | cons b bs ih =>
    intro explored st hst hinit n h e he
    rw [checkBranches] at h
    cases hr : checkSplit (internSys sysStep) (keptProperty b.2) (dss ++ b.1) initIds st with
    | mk res st₁ =>
      rw [hr] at h
      cases res with
      | empty m =>
        simp only at h
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨st, hst, IdTable.Extends.refl _, m, st₁, hr⟩
        · obtain ⟨hst₁, hext₁, -⟩ := checkSplit_empty sysStep _ _ initIds st hst hinit hr
          obtain ⟨st₀, h0, hext₀, hsplit⟩ :=
            ih _ st₁ hst₁ (fun i hi => Nat.lt_of_lt_of_le (hinit i hi) hext₁.size_le) h e hm
          exact ⟨st₀, h0, hext₁.trans hext₀, hsplit⟩
      | found => simp at h
      | fallback => simp at h

/-- **Soundness of the core**: when it reports `.empty` on a table that indexes the initial states, every run of the
system satisfies `φ`. Mirrors `modelCheckUnderFairnessDisjunctiveHoist_empty_unsat`, with no finiteness assumed. -/
theorem check_empty_unsat (sysStep : LSys.StepFn α σ) (φ : Formula α) (initial : List σ) (initIds : List Nat)
    (table : IdTable σ) (ht : table.Indexed) (hinitI : ∀ i ∈ initIds, i < table.states.size)
    (hinit : ∀ s ∈ initial, ∃ i, table.ids[s]? = some i ∧ i ∈ initIds) {n : Nat} {F : IdTable σ} {calls : Nat}
    (h : check (internSys sysStep) φ initIds table = (.empty n, F, calls)) :
    ∀ ρ : Nat → LSys.Edge α σ,
      (LSys.toSpec (fun s => (sysStep s).1) initial (fun s => (sysStep s).2)).isRun ρ →
      Formula.directSatisfies (LSys.valuation (fun s => (sysStep s).2) ρ) φ := by
  intro ρ hρ
  by_contra hviol
  obtain ⟨hdss, hkept⟩ :=
    (hoistFairness_correct (LSys.valuation (fun s => (sysStep s).2) ρ) (φ.toNNF false).splitConj).mp
      ((NNF.satisfies_splitConj _ _).mp ((Formula.toNNF_correct_neg _ φ).mp hviol))
  obtain ⟨hdss', hkept'⟩ := (rehoist_correct _ _).mp hkept
  obtain ⟨b, hb, hbds, hbkept⟩ := (branches_correct _ _).mp hkept'
  unfold check at h
  dsimp only at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hcb, -, -⟩ := h
  obtain ⟨st₀, h0, hext, m, st₁, hm⟩ := checkBranches_empty sysStep _ initIds _ 0 ⟨table, 0⟩ ht hinitI hcb b hb
  exact (directSatisfies_keptProperty _ _).mp
    (checkSplit_empty_unsat sysStep _ _ initial initIds st₀ h0
      (fun i hi => Nat.lt_of_lt_of_le (hinitI i hi) hext.size_le)
      (fun s hs => let ⟨i, hi, hiI⟩ := hinit s hs; ⟨i, IdTable.Extends.ids ht h0 hext hi, hiI⟩) hm ρ hρ
      fun ds hds => by
        rcases List.mem_append.mp hds with hds | hds
        · exact (List.mem_append.mp hds).elim (hdss ds) (hdss' ds)
        · exact hbds ds hds) hbkept

end Sound


/-! ## Counterexamples

A counterexample is reported only after it validates on the system, so this direction needs no invariant of the
table: only which branch's automaton and hoisted conjuncts the reported lasso carries. -/

section Found

/-- A branch reports a lasso with the automaton of its kept property and its own hoisted conjuncts. -/
theorem checkSplit_found {τ : Type w} (sys : IdSys α τ) (kept : Formula α) (dss : List (List (NNF.FairDisjunct α)))
    (initial : List Nat) (st : St τ) {stem loop : List Vertex} {tgba : TGBA α}
    {dss' : List (List (NNF.FairDisjunct α))} {regions : Nat} {st' : St τ}
    (h : checkSplit sys kept dss initial st = (.found stem loop tgba dss' regions, st')) :
    ltl3ba (kept.toNNF false) = some tgba ∧ dss' = dss := by
  unfold checkSplit at h
  split at h
  · simp at h
  · next tgba' htg =>
    try dsimp only at h
    split at h
    · simp at h
    · try dsimp only at h
      split at h
      · simp only [Prod.mk.injEq, Outcome.found.injEq] at h
        obtain ⟨⟨-, -, rfl, rfl, -⟩, -⟩ := h
        exact ⟨htg, rfl⟩
      · simp at h
    · try dsimp only at h
      split at h
      · simp at h
      · simp at h
      · try dsimp only at h
        split at h
        · simp only [Prod.mk.injEq, Outcome.found.injEq] at h
          obtain ⟨⟨-, -, rfl, rfl, -⟩, -⟩ := h
          exact ⟨htg, rfl⟩
        · simp at h

/-- The branches report the first lasso a branch reports, with that branch's automaton and hoisted conjuncts. -/
theorem checkBranches_found {τ : Type w} (sys : IdSys α τ) (dss : List (List (NNF.FairDisjunct α)))
    (initial : List Nat) :
    ∀ (bs : List (List (List (NNF.FairDisjunct α)) × List (NNF α))) (explored : Nat) (st : St τ)
      {stem loop : List Vertex} {tgba : TGBA α} {dss' : List (List (NNF.FairDisjunct α))} {regions : Nat},
      (checkBranches sys dss initial bs explored st).1 = .found stem loop tgba dss' regions →
      ∃ b ∈ bs, ltl3ba ((keptProperty b.2).toNNF false) = some tgba ∧ dss' = dss ++ b.1 := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ h; simp [checkBranches] at h
  | cons b bs ih =>
    intro explored st stem loop tgba dss' regions h
    rw [checkBranches] at h
    cases hr : checkSplit sys (keptProperty b.2) (dss ++ b.1) initial st with
    | mk res st₁ =>
      rw [hr] at h
      cases res with
      | empty m =>
        simp only at h
        obtain ⟨e, he, hrest⟩ := ih _ st₁ h
        exact ⟨e, List.mem_cons_of_mem _ he, hrest⟩
      | found stem₁ loop₁ tgba₁ dss₁ regions₁ =>
        simp only [Outcome.found.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨b, List.mem_cons_self, checkSplit_found sys _ _ initial st hr⟩
      | fallback => simp at h

variable [DecidableEq α] in
/-- `check` reports a lasso of some branch, with that branch's automaton and hoisted conjuncts. -/
theorem check_found {τ : Type w} (sys : IdSys α τ) (φ : Formula α) (initial : List Nat) (table : τ)
    {stem loop : List Vertex} {tgba : TGBA α} {dss : List (List (NNF.FairDisjunct α))} {regions : Nat}
    {F : τ} {calls : Nat} (h : check sys φ initial table = (.found stem loop tgba dss regions, F, calls)) :
    ∃ b ∈ branches (rehoist (hoistFairness (φ.toNNF false).splitConj).2).2,
      ltl3ba ((keptProperty b.2).toNNF false) = some tgba ∧
      dss = (hoistFairness (φ.toNNF false).splitConj).1 ++ (rehoist (hoistFairness (φ.toNNF false).splitConj).2).1
        ++ b.1 := by
  unfold check at h
  dsimp only at h
  simp only [Prod.mk.injEq] at h
  exact checkBranches_found sys _ initial _ 0 ⟨table, 0⟩ h.1

end Found

/-! ## The entry point -/

section Entry

variable [Inhabited σ]

/-- One step of the fold in `checkFair` that interns the initial states. -/
def internInit (p : Array Nat × IdTable σ) (s : σ) : Array Nat × IdTable σ :=
  let (i, t) := p.2.intern s
  (p.1.push i, t)

omit [Inhabited σ] in
/-- Interning the initial states keeps the table a bijection and grows it, keeps the ids already collected, hands out
valid ids only, and gives every state an id among those collected. -/
theorem foldl_internInit (l : List σ) :
    ∀ (acc : Array Nat) (t : IdTable σ), t.Indexed → (∀ i ∈ acc, i < t.states.size) →
      (l.foldl internInit (acc, t)).2.Indexed ∧ t.Extends (l.foldl internInit (acc, t)).2 ∧
      (∀ i ∈ acc, i ∈ (l.foldl internInit (acc, t)).1) ∧
      (∀ i ∈ (l.foldl internInit (acc, t)).1, i < (l.foldl internInit (acc, t)).2.states.size) ∧
      (∀ s ∈ l, ∃ i, (l.foldl internInit (acc, t)).2.ids[s]? = some i ∧ i ∈ (l.foldl internInit (acc, t)).1) := by
  induction l with
  | nil => intro acc t ht hacc; exact ⟨ht, IdTable.Extends.refl _, fun _ hi => hi, hacc, by simp⟩
  | cons s rest ih =>
    intro acc t ht hacc
    simp only [List.foldl_cons]
    have ht₁ := IdTable.intern_indexed t ht s
    have hacc₁ : ∀ i ∈ acc.push (t.intern s).1, i < (t.intern s).2.states.size := by
      intro i hi
      rcases Array.mem_push.mp hi with hi | rfl
      · exact Nat.lt_of_lt_of_le (hacc i hi) (IdTable.intern_extends t s).size_le
      · exact IdTable.Indexed.lt ht₁ (IdTable.intern_ids t ht s)
    have hstep : internInit (acc, t) s = (acc.push (t.intern s).1, (t.intern s).2) := rfl
    rw [hstep]
    obtain ⟨hI, hE, hK, hA, hM⟩ := ih (acc.push (t.intern s).1) (t.intern s).2 ht₁ hacc₁
    refine ⟨hI, (IdTable.intern_extends t s).trans hE, fun i hi => hK i (Array.mem_push.mpr (Or.inl hi)), hA,
      fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, IdTable.Extends.ids ht₁ hI hE (IdTable.intern_ids t ht _), hK _ (Array.mem_push.mpr (Or.inr rfl))⟩
    · exact hM x hx

/-- **Soundness of the entry point**: an `.empty` result means every run of the system satisfies `φ`, as for
`modelCheckFairRoutedOfStep_empty_unsat`. `sysFR` is owed only to the shipped route the core falls back to. -/
theorem checkFair_empty_unsat (φ : Formula Nat) (initial : List σ) (sysStep : LSys.StepFn Nat σ)
    (edgeAtom : Nat → Bool) (sysFR : FiniteReach initial (LSys.targets fun s => (sysStep s).1)) {n : Nat}
    (h : checkFair φ initial sysStep edgeAtom = .empty n) :
    ∀ ρ : Nat → LSys.Edge Nat σ,
      (LSys.toSpec (fun s => (sysStep s).1) initial (fun s => (sysStep s).2)).isRun ρ →
      Formula.directSatisfies (LSys.valuation (fun s => (sysStep s).2) ρ) φ := by
  have hrouted := fun (h : shippedRouted φ initial sysStep edgeAtom = .empty n) =>
    modelCheckFairRoutedOfStep_empty_unsat (φ := φ) (sysInit := initial) (sysStep := sysStep) edgeAtom sysFR h
  unfold checkFair at h
  split at h
  · split at h
    next ids t hfold =>
    have hfold' : initial.foldl internInit (#[], IdTable.empty) = (ids, t) := hfold
    obtain ⟨hI, -, -, hA, hM⟩ := foldl_internInit initial #[] IdTable.empty IdTable.indexed_empty (by simp)
    rw [hfold'] at hI hA hM
    split at h
    · next n' t' calls hcore =>
      cases h
      exact check_empty_unsat sysStep φ initial ids.toList t hI (fun i hi => hA i (Array.mem_toList_iff.mp hi))
        (fun s hs => let ⟨i, hi, hiI⟩ := hM s hs; ⟨i, hi, Array.mem_toList_iff.mpr hiI⟩) hcore
    · split at h
      · split at h
        · simp at h
        · exact hrouted h
      · exact hrouted h
    · exact hrouted h
  · rw [shippedCross] at h
    exact modelCheckFairFNFCrossOfStep_empty_unsat φ initial sysStep sysFR (EmptinessResult.map_eq_empty h)

omit [LawfulHashable σ] in
/-- A lasso that `validate` accepts is a run of the system that satisfies every hoisted conjunct, violates the kept
property, and visits the lasso's states. -/
theorem validate_sat (kept : Formula Nat) (dss : List (List (NNF.FairDisjunct Nat))) (initial : List σ)
    (sysStep : LSys.StepFn Nat σ)
    (hstate : ∀ ds ∈ dss, ∀ d ∈ ds, LSys.StateOnly (fun s => (sysStep s).1) (fun s => (sysStep s).2) d.1.eval)
    {tgba : TGBA Nat} (htg : ltl3ba (kept.toNNF false) = some tgba) (regions : Nat) {stem loop : List (σ × Nat)}
    (hv : validate tgba dss initial sysStep regions stem loop = true) :
    ∃ ρ : Nat → LSys.Edge Nat σ,
      (LSys.toSpec (fun s => (sysStep s).1) initial (fun s => (sysStep s).2)).isRun ρ ∧
      (∀ ds ∈ dss, ∃ d ∈ ds, NNF.FairDisjunct.holds (LSys.valuation (fun s => (sysStep s).2) ρ) d) ∧
      ¬ Formula.directSatisfies (LSys.valuation (fun s => (sysStep s).2) ρ) kept ∧
      (∀ n, (lassoAt stem loop.tail n).map Prod.fst = some (ρ n).1) := by
  have hspec : streettRSpecOfStep tgba sysStep dss
      = streettRSpecOf tgba (fun s => (sysStep s).1) (fun s => (sysStep s).2) dss :=
    streettRSpecOfStep_eq tgba _ _ dss
  unfold validate at hv
  simp only [Bool.and_eq_true, hspec, TGBAProduct.getSuccessorsOfStep_eq', CompiledSpec.atBits_spec,
    CompiledSpec.atBits_restrict, CompiledSpec.atBits_numMarks] at hv
  obtain ⟨ρ, hρ, hdss, hviol, hstates⟩ := exists_run_of_validated_lasso kept dss initial _ _ hstate htg regions
    (TAcceptingCycle.ofValid hv.1) (by rw [TAcceptingCycle.ofValid_cycle]; exact hv.2)
  refine ⟨ρ, hρ, hdss, hviol, fun n => ?_⟩
  have := hstates n
  simp only [TAcceptingCycle.ofValid_stem, TAcceptingCycle.ofValid_cycle] at this
  exact this

/-- **Completeness of the entry point**: a `.nonEmpty` result is a run of the system that violates `φ` and visits the
reported lasso's states, under the hypotheses of `modelCheckFairRoutedOfStep_nonEmpty_sat`. -/
theorem checkFair_nonEmpty_sat (φ : Formula Nat) (initial : List σ) (sysStep : LSys.StepFn Nat σ)
    (edgeAtom : Nat → Bool)
    (hsteps : ∀ s, ∀ st ∈ LSys.totalize (fun s => (sysStep s).1) s, ∀ a ∈ st.1, edgeAtom a = true)
    (sysFR : pruneApplicable edgeAtom φ = false →
      FiniteReach initial (LSys.targets fun s => (sysStep s).1))
    {stem loop : List (σ × Nat)} (h : checkFair φ initial sysStep edgeAtom = .nonEmpty stem loop) :
    ∃ ρ : Nat → LSys.Edge Nat σ,
      (LSys.toSpec (fun s => (sysStep s).1) initial (fun s => (sysStep s).2)).isRun ρ ∧
      ¬ Formula.directSatisfies (LSys.valuation (fun s => (sysStep s).2) ρ) φ ∧
      (∀ n, (lassoAt stem loop.tail n).map Prod.fst = some (ρ n).1) := by
  have hrouted := fun (h : shippedRouted φ initial sysStep edgeAtom = .nonEmpty stem loop) =>
    modelCheckFairRoutedOfStep_nonEmpty_sat (φ := φ) (sysInit := initial) (sysStep := sysStep) edgeAtom hsteps
      sysFR h
  unfold checkFair at h
  split at h
  · next hprune =>
    split at h
    next ids t _ =>
    split at h
    · simp at h
    · next stem' loop' tgba dss regions t' calls hcore =>
      split at h
      · split at h
        · next hv =>
          cases h
          obtain ⟨b, hb, htg, rfl⟩ := check_found (internSys sysStep) φ ids.toList t hcore
          obtain ⟨ρ, hρ, hdss, hviol, hstates⟩ := validate_sat _ _ initial sysStep
            (stateOnly_of_pruneApplicable hsteps hprune b hb) htg regions hv
          -- the violated goal is the branch's kept conjuncts negated, so they all hold on this run
          have hkept := Classical.not_not.mp (fun hno => hviol ((directSatisfies_keptProperty _ _).mpr hno))
          have hkept' := (branches_correct _ _).mpr
            ⟨b, hb, fun ds hds => hdss ds (List.mem_append_right _ hds), hkept⟩
          refine ⟨ρ, hρ, (Formula.toNNF_correct_neg _ φ).mpr ((NNF.satisfies_splitConj _ _).mpr
            ((hoistFairness_correct _ (φ.toNNF false).splitConj).mpr
              ⟨fun ds hds => hdss ds (List.mem_append_left _ (List.mem_append_left _ hds)), (rehoist_correct _ _).mpr
                ⟨fun ds hds => hdss ds (List.mem_append_left _ (List.mem_append_right _ hds)), hkept'⟩⟩)), hstates⟩
        · exact hrouted h
      · exact hrouted h
    · exact hrouted h
  · next hcross =>
    rw [shippedCross] at h
    obtain ⟨stem', loop', hx⟩ := EmptinessResult.map_eq_nonEmpty h
    obtain ⟨ρ, hρ, hviol, hstates⟩ := modelCheckFairFNFCrossOfStep_nonEmpty_sat φ initial sysStep
      (sysFR (by simpa [pruneApplicableNat] using hcross)) hx
    -- the reported lists are the crossing's with the latch bit dropped
    rw [hx] at h
    simp only [EmptinessResult.map, EmptinessResult.nonEmpty.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨ρ, hρ, hviol, fun n => ?_⟩
    rw [← List.map_tail, lassoAt_map, Option.map_map]
    exact hstates n

end Entry

end Lasso.InternNat
