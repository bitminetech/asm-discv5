import ImportedProofs.Secp256k1Sign.RecordChangeInvokeX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeResumeX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

variable {initial : Cpu} {keep : Address → Prop}

theorem Rejoined.unwind {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (reach : Reached initial s a.cpu x req a.key)
    (h : Rejoined (req := req) initial.rip s a (stateAt (byteView initial.mem) (rootPtr initial))
      (window a.cpu.mem.read (a.cpu.regs.r12)) capacity used e tick v tr xs)
    (ordered : Ordered x) (valid : req.Valid) (failed : route x req a.key = .failed)
    (saved : covers keep (tmpPtr initial) 1544)
    (protectedBytes : ∀ q, keep q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q)
    (off : ∀ q, keep q → 8 ≤ (q - (rootPtr initial + 104)).toNat)
    (target : canonical (initial.rip + 128) = true) :
    let q := execute RecordBuild.X86_64.leave v
    Recovery.Failed initial (unbuild q) x req a.key ∧
    Retained keep a.cpu.mem.read (unbuild q).mem.read := by
  let q := execute RecordBuild.X86_64.leave v
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨ok,_⟩ | ⟨_,bad⟩
  · rw [failed] at ok; contradiction
  have root : q.regs.rbp = rootPtr initial := h.root.trans reach.root
  have tmp : a.cpu.regs.r12 = tmpPtr initial := reach.dock.backup.trans reach.tmp
  have held := build_retains h protectedBytes
  obtain ⟨pc,live,regs,rejection⟩ :=
    failed_build (req := req) h.pc h.platform.1 bad target h.resumed
  let post := step (jumpStatus true) (step checkStatus q)
  obtain ⟨_,ok,same,mem,df⟩ := status_effect q true initial.rip h.platform.1 h.pc target
  have retained : Retained keep a.cpu.mem.read (unbuild q).mem.read := by
    have keepPost : Retained keep a.cpu.mem.read post.mem.read := by
      rw [show post.mem = q.mem from mem]; exact held
    exact keepPost.trans (adjust_retains false post ok (by rw [same,root];exact off))
  have direction : q.flags.df = false :=
    (congrArg (fun z => z.2.2.2.2) h.platform.2).trans a.loans.resources.before.forward
  have forward : (unbuild q).flags.df = false := by
    rw [unbuild,adjust_effect false _ ok]
    exact df.trans direction
  have addr : (unbuild q).regs.r12 = tmpPtr initial := by rw [regs,h.backup,reach.tmp]
  have stack : (unbuild q).regs.rsp = initial.regs.rsp - 56 := by rw [regs,h.stack,reach.stack]
  have ptr : (unbuild q).regs.rbp = rootPtr initial := by rw [regs,root]
  refine ⟨⟨pc,stack,ptr,addr,live,forward,rejection.move (fun _ _ => rfl) ?_⟩,retained⟩
  unfold Recovery.buffer
  rw [addr,tmp]
  exact fun i hi => retained _ (saved i hi)

end Discv5.RecordChange.X86_64
