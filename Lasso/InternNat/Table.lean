module

/-
  The id table and the system over ids it induces, as the core's proofs need them.

  Defines:
  - `IdTable.Indexed`: `ids` and `states` are inverse views of the interned states
  - `IdTable.Extends`: an old id keeps its state as the table grows
  - `IdTable.Expanded`: every successor of the state with id `i` has an id

  Proves:
  - `intern_indexed`, `intern_extends`, `intern_ids`: `intern` keeps the table indexed, extends it, and gives the state
    an id
  - `step_spec`: at a valid id, `internSys`'s `step` keeps the table indexed, extends it, leaves the id expanded, and
    returns what `peek` reads there on the table it returns
  - `peek_stable`: on an expanded id, `peek` does not change as the table grows
-/

public import Lasso.InternNat.Check
import all Lasso.InternNat.Check

public section

namespace Lasso.InternNat

variable {σ : Type v} [BEq σ] [Hashable σ]

/-- The dense array and the hash table are inverse views of the interned states. -/
def IdTable.Indexed (t : IdTable σ) : Prop :=
  ∀ (s : σ) (i : Nat), t.ids[s]? = some i ↔ t.states[i]? = some s

/-- Old ids keep their states as the table grows. -/
def IdTable.Extends (t t' : IdTable σ) : Prop :=
  ∀ (i : Nat) (s : σ), t.states[i]? = some s → t'.states[i]? = some s

namespace IdTable

theorem Extends.refl (t : IdTable σ) : t.Extends t := fun _ _ h => h

theorem Extends.trans {t t' t'' : IdTable σ} (h₁ : t.Extends t') (h₂ : t'.Extends t'') : t.Extends t'' :=
  fun i s h => h₂ i s (h₁ i s h)

theorem Extends.size_le {t t' : IdTable σ} (h : t.Extends t') : t.states.size ≤ t'.states.size := by
  by_contra hn
  have hi : t'.states.size < t.states.size := by omega
  have he := h t'.states.size t.states[t'.states.size] (Array.getElem?_eq_getElem hi)
  simp at he

theorem Indexed.lt {t : IdTable σ} (ht : t.Indexed) {s : σ} {i : Nat} (h : t.ids[s]? = some i) :
    i < t.states.size :=
  (Array.getElem?_eq_some_iff.mp ((ht s i).mp h)).1

/-- In an extension, an old id is still the id of its state. -/
theorem Extends.ids {t t' : IdTable σ} (ht : t.Indexed) (ht' : t'.Indexed) (h : t.Extends t')
    {s : σ} {i : Nat} (hs : t.ids[s]? = some i) : t'.ids[s]? = some i :=
  (ht' s i).mpr (h i s ((ht s i).mp hs))

theorem intern_preserves (t : IdTable σ) (s : σ) (i : Nat) (hi : i < t.states.size) :
    (t.intern s).2.states[i]? = t.states[i]? := by
  rcases t with ⟨ids, states⟩
  simp only [intern, Std.HashMap.getThenInsertIfNew?_fst, Std.HashMap.getThenInsertIfNew?_snd]
  cases ids[s]? <;> simp [Array.getElem?_push, Nat.ne_of_lt hi]

theorem intern_extends (t : IdTable σ) (s : σ) : t.Extends (t.intern s).2 := by
  intro i u h
  have hi := (Array.getElem?_eq_some_iff.mp h).1
  rw [intern_preserves t s i hi]
  exact h

theorem intern_decode (t : IdTable σ) (ht : t.Indexed) (s : σ) :
    (t.intern s).2.states[(t.intern s).1]? = some s := by
  rcases t with ⟨ids, states⟩
  simp only [intern, Std.HashMap.getThenInsertIfNew?_fst, Std.HashMap.getThenInsertIfNew?_snd]
  cases h : ids[s]? with
  | some i => simpa [h] using (ht s i).mp h
  | none => simp

variable [LawfulBEq σ] [LawfulHashable σ]

theorem indexed_empty : (IdTable.empty : IdTable σ).Indexed := by
  intro s i
  simp [IdTable.empty]

/-- Interning keeps the table a bijection, even when every hash collides. -/
theorem intern_indexed (t : IdTable σ) (ht : t.Indexed) (s : σ) : (t.intern s).2.Indexed := by
  rcases t with ⟨ids, states⟩
  simp only [intern, Std.HashMap.getThenInsertIfNew?_fst, Std.HashMap.getThenInsertIfNew?_snd]
  cases h : ids[s]? with
  | some i =>
    have hm : s ∈ ids := by simp [Std.HashMap.mem_iff_isSome_getElem?, h]
    intro u j
    simpa [Std.HashMap.getElem?_insertIfNew, hm] using ht u j
  | none =>
    have hm : s ∉ ids := by simp [Std.HashMap.mem_iff_isSome_getElem?, h]
    intro u j
    change (ids.insertIfNew s states.size)[u]? = some j ↔ (states.push s)[j]? = some u
    rw [Std.HashMap.getElem?_insertIfNew, Array.getElem?_push]
    by_cases hu : s = u
    · subst u
      simp only [beq_self_eq_true, hm, not_false_eq_true, and_self, ite_true, Option.some.injEq]
      by_cases hj : j = states.size
      · simp [hj]
      · have hs : states[j]? ≠ some s := by
          intro hs
          have := (ht s j).mpr hs
          simp [h] at this
        simp [hj, hs, Ne.symm hj]
    · have hbeq : (s == u) = false := by simp [hu]
      simp only [hbeq, Bool.false_eq_true, false_and, ite_false]
      by_cases hj : j = states.size
      · subst j
        have hn : ids[u]? ≠ some states.size := by
          intro hn
          have := (ht u states.size).mp hn
          simp at this
        simp [hn, hu]
      · simpa [hj] using ht u j

/-- The id `intern` returns is the state's id in the table it returns. -/
theorem intern_ids (t : IdTable σ) (ht : t.Indexed) (s : σ) :
    (t.intern s).2.ids[s]? = some (t.intern s).1 :=
  ((intern_indexed t ht s) s _).mpr (intern_decode t ht s)

/-- Every successor of the state with id `i` has an id. -/
def Expanded {α : Type u} [BEq α] [Hashable α] (sysStep : LSys.StepFn α σ) (t : IdTable σ) (i : Nat) : Prop :=
  ∃ s, t.states[i]? = some s ∧ ∀ st ∈ (sysStep s).1, ∃ j, t.ids[st.2]? = some j

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem Expanded.extend {α : Type u} [BEq α] [Hashable α] {sysStep : LSys.StepFn α σ} {t t' : IdTable σ}
    (ht : t.Indexed) (ht' : t'.Indexed) (h : t.Extends t') {i : Nat} (he : t.Expanded sysStep i) :
    t'.Expanded sysStep i := by
  obtain ⟨s, hs, hst⟩ := he
  refine ⟨s, h i s hs, fun st hmem => ?_⟩
  obtain ⟨j, hj⟩ := hst st hmem
  exact ⟨j, Extends.ids ht ht' h hj⟩

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem Expanded.lt {α : Type u} [BEq α] [Hashable α] {sysStep : LSys.StepFn α σ} {t : IdTable σ} {i : Nat}
    (he : t.Expanded sysStep i) : i < t.states.size := by
  obtain ⟨s, hs, -⟩ := he
  exact (Array.getElem?_eq_some_iff.mp hs).1

end IdTable

section InternSys

variable [LawfulBEq σ] [LawfulHashable σ] {α : Type u} [BEq α] [Hashable α]

/-- One step of the fold in `internSys`: intern the target, record the step with its id. -/
def internStep (p : Array (LStep α Nat) × IdTable σ) (st : LStep α σ) : Array (LStep α Nat) × IdTable σ :=
  let (j, t) := p.2.intern st.2
  (p.1.push (st.1, j), t)

/-- The fold that interns a state's successors: the table stays a bijection and grows, every target gets an id, and
each recorded step carries its target's id in the final table. -/
theorem foldl_internStep (l : List (LStep α σ)) :
    ∀ (acc : Array (LStep α Nat)) (t : IdTable σ), t.Indexed →
      (l.foldl internStep (acc, t)).2.Indexed ∧ t.Extends (l.foldl internStep (acc, t)).2 ∧
      (∀ st ∈ l, ∃ j, (l.foldl internStep (acc, t)).2.ids[st.2]? = some j) ∧
      (l.foldl internStep (acc, t)).1 = acc ++ (l.map fun st =>
        (st.1, (l.foldl internStep (acc, t)).2.ids.getD st.2 (l.foldl internStep (acc, t)).2.states.size)).toArray := by
  induction l with
  | nil => intro acc t ht; simp [IdTable.Extends.refl, ht]
  | cons st rest ih =>
    intro acc t ht
    simp only [List.foldl_cons]
    have ht₁ := IdTable.intern_indexed t ht st.2
    obtain ⟨hI, hE, hM, hA⟩ := ih (acc.push (st.1, (t.intern st.2).1)) (t.intern st.2).2 ht₁
    simp only [internStep] at hI hE hM hA ⊢
    have hj : (rest.foldl internStep (acc.push (st.1, (t.intern st.2).1), (t.intern st.2).2)).2.ids[st.2]?
        = some (t.intern st.2).1 :=
      IdTable.Extends.ids ht₁ hI hE (IdTable.intern_ids t ht st.2)
    refine ⟨hI, (IdTable.intern_extends t st.2).trans hE, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, hj⟩
      · exact hM x hx
    · rw [hA]
      apply Array.toList_inj.mp
      simp [Std.HashMap.getD_eq_getD_getElem?, hj]

/-- What `step` returns at a valid id: the table stays a bijection and grows, the id is expanded, and the steps are
what `peek` reads at that id on the returned table. -/
theorem step_spec (sysStep : LSys.StepFn α σ) (t : IdTable σ) (ht : t.Indexed) (i : Nat)
    (hi : i < t.states.size) :
    ((internSys sysStep).step t i).2.Indexed ∧ t.Extends ((internSys sysStep).step t i).2 ∧
      ((internSys sysStep).step t i).2.Expanded sysStep i ∧
      ((internSys sysStep).step t i).1 = (internSys sysStep).peek ((internSys sysStep).step t i).2 i := by
  have hfold := foldl_internStep (sysStep t.states[i]).1.toList #[] t ht
  have heq : (internSys sysStep).step t i =
      ((((sysStep t.states[i]).1.toList.foldl internStep (#[], t)).1, (sysStep t.states[i]).2),
        ((sysStep t.states[i]).1.toList.foldl internStep (#[], t)).2) := by
    simp only [internSys, hi, dite_true, ← Array.foldl_toList]
    rfl
  rw [heq]
  generalize (sysStep t.states[i]).1.toList.foldl internStep (#[], t) = R at hfold ⊢
  obtain ⟨hI, hE, hM, hA⟩ := hfold
  have hs : R.2.states[i]? = some t.states[i] := hE i _ (Array.getElem?_eq_getElem hi)
  have hi' := (Array.getElem?_eq_some_iff.mp hs).1
  refine ⟨hI, hE, ⟨t.states[i], hs, fun st hmem => hM st (by simpa using hmem)⟩, ?_⟩
  simp only [internSys, hi', dite_true, (Array.getElem?_eq_some_iff.mp hs).2, hA, Prod.mk.injEq, and_true]
  apply Array.toList_inj.mp
  simp

/-- On an expanded id, `peek` does not change as the table grows: every successor keeps its id. -/
theorem peek_stable (sysStep : LSys.StepFn α σ) {t t' : IdTable σ} (ht : t.Indexed) (ht' : t'.Indexed)
    (h : t.Extends t') {i : Nat} (he : t.Expanded sysStep i) :
    (internSys sysStep).peek t i = (internSys sysStep).peek t' i := by
  obtain ⟨s, hs, hst⟩ := he
  have hi := (Array.getElem?_eq_some_iff.mp hs)
  have hs' := h i s hs
  have hi' := (Array.getElem?_eq_some_iff.mp hs')
  simp only [internSys, hi.1, hi'.1, dite_true, hi.2, hi'.2, Prod.mk.injEq, and_true]
  apply Array.map_congr_left
  intro st hmem
  obtain ⟨j, hj⟩ := hst st hmem
  simp [Std.HashMap.getD_eq_getD_getElem?, hj, IdTable.Extends.ids ht ht' h hj]

end InternSys

end Lasso.InternNat
