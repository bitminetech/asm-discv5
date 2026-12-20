import ImportedProofs.Secp256k1Sign.RecordChangeInvokeRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeResumeRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {initial : CPU} {keep : Address → Prop}

theorem Rejoined.unwind {a : NestedBuild l layout p (Change.next x req.writes)}
    {e : a.Environment} {tick v out tr}
    (reach : Reached initial s a.cpu x req a.key)
    (h : Rejoined (req := req) initial.pc s a (stateAt initial.mem (rootPtr initial))
      (window a.cpu.mem.read8 (a.cpu.reg 19)) capacity used e tick v out tr)
    (ordered : Ordered x) (valid : req.Valid) (failed : route x req a.key = .failed)
    (saved : covers keep (tmpPtr initial) 1544)
    (protectedBytes : ∀ q, keep q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q)
    (off : ∀ q, keep q → ∀ j : Fin 8, q ≠ rootPtr initial + 104 + BitVec.ofNat 64 j.val) :
    let q := RecordBuild.RISCV64.exitState v
    Recovery.Failed initial (unbuild q) x req a.key ∧
    Retained keep a.cpu.mem.read8 (unbuild q).mem.read8 := by
  let q := RecordBuild.RISCV64.exitState v
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨ok,_⟩ | ⟨_,bad⟩
  · rw [failed] at ok; contradiction
  have root : q.reg 18 = rootPtr initial := h.root.trans reach.root
  have tmp : a.cpu.reg 19 = tmpPtr initial := reach.dock.backup.trans reach.tmp
  have held := build_retains h protectedBytes
  obtain ⟨pc,sp,state,buffer,rejection⟩ := failed_build (req := req) h.pc bad h.resumed
  have retained : Retained keep a.cpu.mem.read8 (unbuild q).mem.read8 := by
    have jump : (checkStatus true).step q = {q with pc := initial.pc + 128} := by
      rw [status_effect q true initial.pc h.pc,if_neg (show q.reg 10#5 ≠ 0#64 from bad)];rfl
    rw [unbuild,jump]
    have away : ∀ a, keep a → ∀ j : Fin 8, a ≠ q.reg 18 + 104 + BitVec.ofNat 64 j.val := by
      rw [root];exact off
    exact held.trans (adjust_retains false {q with pc := initial.pc + 128} away)
  have addr := buffer.trans (h.backup.trans reach.tmp)
  refine ⟨⟨pc,sp.trans (h.stack.trans reach.stack),state.trans root,addr,
    rejection.move (fun _ _ => rfl) ?_⟩,retained⟩
  unfold Recovery.buffer
  rw [addr,tmp]
  exact fun i hi => retained _ (saved i hi)

end Discv5.RecordChange.RISCV64
