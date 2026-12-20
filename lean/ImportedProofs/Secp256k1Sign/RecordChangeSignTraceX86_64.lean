import ImportedProofs.Secp256k1Sign.RecordChangePrefixX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeUnwindX86_64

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

open Crypto.Poly1305.X86_64 (move move_effect)
def signs (s returned : Cpu) : Block → Cpu
  | .increment => s
  | .build => step (adjust true) s
  | .call .build => step (move .rdi .rbp) (step (adjust true) s)
  | .status => returned
  | _ => s

theorem Rejoined.sign_positions {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs} {ep : Bool} {journal : StateBytes} {q w : Cpu}
    (h : Rejoined (req := req) initial.rip (afterSetter ep w) a before saved capacity used e tick v tr xs)
    (start : AfterSave initial q x req a.key)
    (prog : Progress initial.rip ep q w x req a.key before journal)
    (room : full x req.writes = false)
    (b : Block) (present : b ∈ signingBlocks) :
    Positioned (addresses initial) (signs (afterSetter ep w) (execute RecordBuild.X86_64.leave v) b) b := by
  let s := afterSetter ep w
  obtain ⟨sp,_,ptr,live,branch⟩ := prog
  rcases branch with ⟨_,ip,_⟩ | ⟨bad,_⟩
  case inr => simp [room] at bad
  have top := sp.trans start.stack
  have root : s.regs.rbp = rootPtr initial := ptr.root.trans start.regs.2.2.2.2.1
  have enter : Positioned (addresses initial) s .increment :=
    ⟨ip,top,live,root⟩
  let t := step (adjust true) s
  have args : Positioned (addresses initial) t .build := by
    unfold t
    rw [adjust_effect true s live]
    refine ⟨?_,top,live,trivial⟩
    change s.rip + 4 = _
    rw [ip,BitVec.add_assoc];rfl
  have call : Positioned (addresses initial) (step (move .rdi .rbp) t) (.call .build) := by
    rw [move_effect t .rdi .rbp args.access]
    refine ⟨?_,args.stack,args.access,trivial⟩
    change t.rip + 3 = _
    rw [args.pc,BitVec.add_assoc];rfl
  have status : Positioned (addresses initial) (execute RecordBuild.X86_64.leave v) .status :=
    ⟨h.pc,h.stack.trans top,h.platform.1,trivial⟩
  simp [signingBlocks] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact enter
  · exact args
  · exact call
  · exact status

end Discv5.RecordChange.X86_64
