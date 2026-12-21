import ImportedProofs.Secp256k1Sign.InitTransactionRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 47000
set_option maxHeartbeats 3600000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {s t : CPU} {a : Config} {q : Address} {n : Nat}

structure OutsideOutput (p : LeafPlan f) (q : Address) (n : Nat) : Prop where
  visible : Visible p.layout q n
  front : ∀ i < n, ∀ j < 2096,
    p.copy.physical (q + BitVec.ofNat 64 i) ≠ p.copy.physical (f.output + BitVec.ofNat 64 j)
  tail : ∀ i < n, ∀ j < 243296,
    p.zero.physical (q + BitVec.ofNat 64 i) ≠ p.zero.physical (f.output + 2096 + BitVec.ofNat 64 j)

theorem Committing.outside {r : CopyLoan p .publish s} {tr}
    (h : Committing f s a) (run : CopyRun r 2096 t tr) (off : OutsideOutput p q n) :
    ∀ i < n, window (clearState t).mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨m,done,proj,rfl⟩ := run
  obtain ⟨_,pos,last⟩ := done.after h.sitePC r.view (r.entry h.sitePC)
  rw [h.dst,h.len] at last
  obtain ⟨_,mem,_⟩ := At.clear_call pos last
  rw [clearState,mem]
  have data := done.2.2
  rw [Copy.RISCV64.pointer,incoming_dst r.view,h.dst] at data
  intro i hi
  have kept := data.frame _ (off.front i hi)
  unfold Copy.RISCV64.virtualMemory at kept
  rw [p.copyMap] at kept
  exact (proj.mapped.ram _ (off.visible i hi)).symm.trans
    (kept.trans (incoming_memory r.view _ (off.visible i hi)))

theorem Clearing.outside {r : ZeroLoan p .clear s} {tr}
    (h : Clearing f s a) (run : ZeroRun r 243296 t tr) (off : OutsideOutput p q n) :
    ∀ i < n, window (ok.step t).mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨m,done,proj,rfl⟩ := run
  obtain ⟨_,pos⟩ := done.after h.sitePC r.view (r.entry h.sitePC)
  rw [(successful pos).2]
  have data := done.2.2
  rw [StoreBE.RISCV64.pointer,incoming_dst r.view,h.dst] at data
  intro i hi
  have kept := data.frame _ (off.tail i hi)
  unfold StoreBE.RISCV64.virtualMemory at kept
  rw [p.zeroMap] at kept
  exact (proj.mapped.ram _ (off.visible i hi)).symm.trans
    (kept.trans (incoming_memory r.view _ (off.visible i hi)))

theorem Tail.kept {tr} (h : Tail p s a t tr) (pos : After f .build s) (off : OutsideOutput p q n) :
    ∀ i < n, window t.mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨mem,ok,_⟩ := build_check pos
  cases h with
  | rollback bad => rw [mem]; exact fun _ _ => rfl
  | published good start copy move next zero fill =>
    obtain ⟨_,keep,_⟩ := (ok good).publish_call
    intro i hi
    rw [next.outside fill off i hi,start.outside move off i hi,publishState,keep,mem]

end Discv5.Init.RISCV64
