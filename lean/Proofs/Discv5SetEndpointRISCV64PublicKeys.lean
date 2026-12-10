import Proofs.Discv5SetEndpointRISCV64ChildStack

namespace Discv5.SetEndpoint.RISCV64
set_option linter.unusedSimpArgs false

theorem insertion_index_keys (key : List UInt8) (a b : List Discv5.EntrySet.Entry)
    (same : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key) :
    Discv5.EntrySet.insertionIndex a key = Discv5.EntrySet.insertionIndex b key := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [Discv5.EntrySet.insertionIndex]
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at same
      have recursive := ih ys same.2
      unfold Discv5.EntrySet.insertionIndex at recursive ⊢
      simp only [List.takeWhile_cons]
      have pred : decide (EthLib.Networking.Enr.keyLt x.enrPair.1 ⟨key.toArray⟩) =
          decide (EthLib.Networking.Enr.keyLt y.enrPair.1 ⟨key.toArray⟩) := by
        simp [Discv5.EntrySet.Entry.enrPair,same.1]
      rw [pred]
      split <;> simp_all

theorem decision_keys (a b : List Discv5.EntrySet.Entry) (key : List UInt8)
    (same : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key) :
    Discv5.EntrySet.decideUpdate a key = Discv5.EntrySet.decideUpdate b key := by
  have index := insertion_index_keys key a b same
  have lengths : a.length = b.length := by simpa using congrArg List.length same
  have nth := congrArg (fun l : List (List UInt8) => l[(Discv5.EntrySet.insertionIndex b key)]?) same
  simp only [List.getElem?_map] at nth
  unfold Discv5.EntrySet.decideUpdate
  rw [index,lengths]
  cases ha : a[Discv5.EntrySet.insertionIndex b key]? with
  | none =>
    cases hb : b[Discv5.EntrySet.insertionIndex b key]? with
    | none => simp [ha,hb]
    | some y => simp [ha,hb] at nth
  | some x =>
    cases hb : b[Discv5.EntrySet.insertionIndex b key]? with
    | none => simp [ha,hb] at nth
    | some y =>
      have keys : x.key = y.key := by simpa [ha,hb] using nth
      simp [ha,hb,keys]

theorem update_keys (a b : List Discv5.EntrySet.Entry) (x y : Discv5.EntrySet.Entry)
    (same : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key) (key : x.key = y.key) :
    (Discv5.EntrySet.update a x).1 = (Discv5.EntrySet.update b y).1 ∧
      (Discv5.EntrySet.update a x).2.map Discv5.EntrySet.Entry.key = (Discv5.EntrySet.update b y).2.map Discv5.EntrySet.Entry.key := by
  have decision : Discv5.EntrySet.decideUpdate a x.key = Discv5.EntrySet.decideUpdate b y.key := by
    rw [←key]
    exact decision_keys a b x.key same
  unfold Discv5.EntrySet.update
  rw [decision]
  cases Discv5.EntrySet.decideUpdate b y.key <;>
    simp [List.map_set,List.map_take,List.map_drop,same,key]

def abstractStep (pair : Bool × List Discv5.EntrySet.Entry) (entry : Discv5.EntrySet.Entry) :
    Bool × List Discv5.EntrySet.Entry :=
  let (outcome, next) := Discv5.EntrySet.update pair.2 entry
  (pair.1 || decide (outcome = .full), next)

theorem fold_keys (writesA writesB : List Discv5.EntrySet.Entry)
    (tableA tableB : List Discv5.EntrySet.Entry) (failed : Bool)
    (writes : writesA.map Discv5.EntrySet.Entry.key = writesB.map Discv5.EntrySet.Entry.key)
    (tables : tableA.map Discv5.EntrySet.Entry.key = tableB.map Discv5.EntrySet.Entry.key) :
    (writesA.foldl abstractStep (failed,tableA)).1 = (writesB.foldl abstractStep (failed,tableB)).1 ∧
      (writesA.foldl abstractStep (failed,tableA)).2.map Discv5.EntrySet.Entry.key =
        (writesB.foldl abstractStep (failed,tableB)).2.map Discv5.EntrySet.Entry.key := by
  induction writesA generalizing writesB tableA tableB failed with
  | nil =>
    cases writesB with
    | nil => exact ⟨rfl,tables⟩
    | cons y ys => simp at writes
  | cons x xs ih =>
    cases writesB with
    | nil => simp at writes
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at writes
      have agree := update_keys tableA tableB x y tables writes.1
      cases hx : Discv5.EntrySet.update tableA x with
      | mk outcomeA nextA =>
        cases hy : Discv5.EntrySet.update tableB y with
        | mk outcomeB nextB =>
          simp only [hx,hy] at agree
          cases agree.1
          simpa only [List.foldl_cons,abstractStep,hx,hy] using
            ih ys nextA nextB (failed || decide (outcomeA = .full)) writes.2 agree.2

theorem update_public_keys (writesA writesB : List Discv5.EntrySet.Entry)
    (tableA tableB : List Discv5.EntrySet.Entry)
    (writes : writesA.map Discv5.EntrySet.Entry.key = writesB.map Discv5.EntrySet.Entry.key)
    (tables : tableA.map Discv5.EntrySet.Entry.key = tableB.map Discv5.EntrySet.Entry.key) :
    (Discv5.SetEndpoint.update tableA writesA).1 = (Discv5.SetEndpoint.update tableB writesB).1 ∧
    (Discv5.SetEndpoint.update tableA writesA).2.map Discv5.EntrySet.Entry.key =
      (Discv5.SetEndpoint.update tableB writesB).2.map Discv5.EntrySet.Entry.key := by
  exact fold_keys writesA writesB tableA tableB false writes tables

theorem requested_public_keys {p q : Discv5.Bucket.RISCV64.Placement} {s t : Discv5.LogDistance.RISCV64.Machine}
    (familyEq : family p s = family q t) (portEq : port p s = port q t) :
    (requestedEntries p s).map Discv5.EntrySet.Entry.key =
      (requestedEntries q t).map Discv5.EntrySet.Entry.key := by
  unfold requestedEntries
  rw [familyEq,portEq]
  by_cases four : family q t = 4#64
  · simp [four,Discv5.SetEndpoint.abiIPv4Entries,Discv5.SetEndpoint.ipv4_entries]
  · by_cases six : family q t = 6#64
    · simp [four,six,Discv5.SetEndpoint.abiIPv6Entries,Discv5.SetEndpoint.ipv6_entries]
    · simp [four,six]

theorem completed_public_return {p q : Discv5.Bucket.RISCV64.Placement}
    {s t u v : Discv5.LogDistance.RISCV64.Machine} {base : Discv5.Baseline.Address} {a b : List Event}
    (left : Entry p s base) (right : Entry q t base)
    (familyEq : family p s = family q t) (portEq : port p s = port q t)
    (keys : (Discv5.EntrySet.RISCV64.oldEntries p s).map Discv5.EntrySet.Entry.key =
      (Discv5.EntrySet.RISCV64.oldEntries q t).map Discv5.EntrySet.Entry.key)
    (runA : Completed p base s u a) (runB : Completed q base t v b) :
    u.regs.get? .x10 = v.regs.get? .x10 := by
  have resultA := (completed_reference left runA).1.1
  have resultB := (completed_reference right runB).1.1
  have flags := (update_public_keys (requestedEntries p s) (requestedEntries q t)
    (Discv5.EntrySet.RISCV64.oldEntries p s) (Discv5.EntrySet.RISCV64.oldEntries q t)
    (requested_public_keys familyEq portEq) keys).1
  rw [resultA,resultB,flags]

end Discv5.SetEndpoint.RISCV64
