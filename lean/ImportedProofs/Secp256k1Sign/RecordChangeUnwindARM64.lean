import ImportedProofs.Secp256k1Sign.RecordChangeInvokeARM64
import ImportedProofs.Secp256k1Sign.RecordChangeResumeARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

variable {initial : State} {keep : Address → Prop}

theorem Rejoined.unwind {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (reach : Reached initial s a.cpu x req a.key)
    (h : Rejoined (req := req) initial.pc s a (stateAt initial.mem (rootPtr initial))
      (window a.cpu.mem.read8 (a.cpu.readReg64 .x21)) capacity used e tick v tr xs)
    (ordered : Ordered x) (valid : req.Valid) (failed : route x req a.key = .failed)
    (saved : covers keep (tmpPtr initial) 1544)
    (protectedBytes : ∀ q, keep q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q)
    (off : ∀ q, keep q → ∀ j : Fin 8, q ≠ rootPtr initial + 104 + BitVec.ofNat 64 j.val)
    (access : WritableSeq (runDecoded RecordBuild.ARM64.leave v).mem (rootPtr initial)) :
    let q := runDecoded RecordBuild.ARM64.leave v
    Recovery.Failed initial (unbuild q) x req a.key ∧
    Retained keep a.cpu.mem.read8 (unbuild q).mem.read8 := by
  let q := runDecoded RecordBuild.ARM64.leave v
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨ok,_⟩ | ⟨_,bad⟩
  · rw [failed] at ok; contradiction
  have root : q.readReg64 .x20 = rootPtr initial := h.root.trans reach.root
  have tmp : a.cpu.readReg64 .x21 = tmpPtr initial := reach.dock.backup.trans reach.tmp
  have held := build_retains h protectedBytes
  have read : q.mem.canRead (q.readReg64 .x20 + 104) 8 = true := by rw [root];exact access.1
  have write : q.mem.canWrite (q.readReg64 .x20 + 104) 8 = true := by rw [root];exact access.2
  obtain ⟨pc,sp,live,state,buffer,rejection⟩ :=
    failed_build (req := req) h.pc bad read write h.resumed
  have retained : Retained keep a.cpu.mem.read8 (unbuild q).mem.read8 := by
    have jump : runDecoded [checkStatus true] q = q.setPC (initial.pc + 156) := by
      rw [status_effect q true initial.pc h.pc,if_neg (show q.readReg64 .x0 ≠ 0#64 from bad)];rfl
    rw [unbuild,jump]
    exact held.trans (adjust_retains false (q.setPC (initial.pc + 156)) read write
      (fun a ha => by change ∀ j : Fin 8, a ≠ q.readReg64 .x20 + 104 + BitVec.ofNat 64 j.val
                      rw [root];exact off a ha))
  have addr := buffer.trans (h.backup.trans reach.tmp)
  refine ⟨⟨pc,sp.trans (h.stack.trans reach.stack),state.trans root,addr,
    live.trans h.platform.1,rejection.move (fun _ _ => rfl) ?_⟩,retained⟩
  unfold Recovery.buffer
  rw [addr,tmp]
  exact fun i hi => retained _ (saved i hi)

end Discv5.RecordChange.ARM64
