import Equal.Discv5ENRDecodeRISCV64

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.Reference (ByteList)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)

set_option maxRecDepth 38000
set_option maxHeartbeats 3600000

variable {s t u v : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}
  {groups : List (List Access)} {i n : Nat} {stop base : Addr} {es : List Access}
  {peers : List (Option (PeerWrite layout ram))}

/-- First return in the underlying Sail machine with no concurrent writes. -/
inductive Retired (stop : Addr) : RegisterMachine → Nat → RegisterMachine → Prop
  | nil {m} : Retired stop m 0 m
  | cons {m mid out n ast} (before : m.regs.get? .PC ≠ some stop)
      (step : stepScalar.run m = .ok (some ast) mid) (rest : Retired stop mid n out) :
      Retired stop m (n+1) out

theorem Retired.append (first : Retired stop m i mid) (last : Retired stop mid n out) :
    Retired stop m (i+n) out := by
  induction first with
  | nil => rwa [Nat.zero_add]
  | cons before step _ ih => rw [Nat.succ_add]; exact .cons before step (ih last)

theorem Retired.unique (first : Retired stop m i mid) (second : Retired stop m n out)
    (left : mid.regs.get? .PC = some stop) (right : out.regs.get? .PC = some stop) :
    i = n ∧ mid = out := by
  induction first generalizing n with
  | nil =>
    cases second with
    | nil => exact ⟨rfl,rfl⟩
    | cons before => exact (before left).elim
  | cons before step _ ih =>
    cases second with
    | nil => exact (before right).elim
    | cons _ other rest =>
      cases (EStateM.Result.ok.inj (step.symm.trans other)).2
      obtain ⟨rfl,rfl⟩ := ih rest left
      exact ⟨rfl,rfl⟩

def Quiet {α : Type} (xs : List (Option α)) := ∀ e ∈ xs, e = none

theorem Quiet.window (idle : ∀ k, env k = none) :
    Quiet (peerWindow env tick n) := by
  intro e mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  exact idle j

theorem Quiet.split {α : Type} {xs ys : List (Option α)} (h : Quiet (xs ++ ys)) :
    Quiet xs ∧ Quiet ys :=
  ⟨fun e he => h e (List.mem_append_left _ he),fun e he => h e (List.mem_append_right _ he)⟩

theorem Quiet.tail {α : Type} {e : Option α} {xs : List (Option α)} (h : Quiet (e :: xs)) :
    e = none ∧ Quiet xs :=
  ⟨h e List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem Covered.split {P : Addr → Prop} {xs ys : List Access} (h : Covered P (xs ++ ys)) :
    Covered P xs ∧ Covered P ys :=
  ⟨fun e he => h e (List.mem_append_left _ he),fun e he => h e (List.mem_append_right _ he)⟩

theorem Covered.pc {width : Nat} (h : Covered (· ≠ stop) (fetchGranules base width)) :
    base ≠ stop := by
  have first : ∃ n, 0 < n ∧ Access.fetch base n ∈ fetchGranules base width := by
    unfold fetchGranules
    split
    · exact ⟨4,by decide,List.mem_cons_self⟩
    · split <;> exact ⟨2,by decide,List.mem_cons_self⟩
  obtain ⟨w,positive,mem⟩ := first
  have avoid : base + 0#64 ≠ stop := h _ mem 0 positive
  rwa [BitVec.add_zero] at avoid

theorem Granules.pc {e : Discv5.LoadBE.RISCV64.Encoding}
    (h : Granules (· ≠ stop) (Discv5.LoadBE.RISCV64.granulesAt base e)) : base ≠ stop := by
  have first : ∃ n, 0 < n ∧ (base,n) ∈ Discv5.LoadBE.RISCV64.granulesAt base e := by
    unfold Discv5.LoadBE.RISCV64.granulesAt
    split
    · exact ⟨4,by decide,List.mem_cons_self⟩
    · cases e <;> exact ⟨2,by decide,List.mem_cons_self⟩
  obtain ⟨w,positive,mem⟩ := first
  have avoid : base + 0#64 ≠ stop := h _ mem 0 positive
  rwa [BitVec.add_zero] at avoid

theorem NativeLocal.retired (path : NativeLocal layout ram linked m peers es out)
    (idle : Quiet peers) (safe : Covered (· ≠ stop) es) : Retired stop m peers.length out := by
  obtain ⟨_,steps⟩ := path
  induction steps with
  | nil => exact .nil
  | cons view _ _ _ _ _ step _ _ _ ih =>
    obtain ⟨rfl,quiet⟩ := idle.tail
    refine .cons ?_ step (ih quiet safe.split.2)
    exact fun bad => safe.split.1.split.1.pc (Option.some.inj (view.regs.pc.symm.trans bad))

end Discv5.ENRDecode.RISCV64
