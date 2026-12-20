import ImportedProofs.Secp256k1Sign.RecordChangePrefixARM64
import ImportedProofs.Secp256k1Sign.RecordChangeUnwindARM64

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

open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect)
def signs (s returned : State) : Block → State
  | .increment => s
  | .build => runDecoded (adjust (op true)) s
  | .call .build => runDecoded [mov .x0 .x20] (runDecoded (adjust (op true)) s)
  | .status => returned
  | _ => s

theorem Rejoined.sign_positions {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs} {ep : Bool} {journal : StateBytes} {q w : State}
    (h : Rejoined (req := req) initial.pc (afterSetter ep w) a before saved capacity used e tick v tr xs)
    (start : AfterSave initial q x req a.key)
    (prog : Progress initial.pc ep q w x req a.key before journal)
    (room : full x req.writes = false)
    (b : Block) (present : b ∈ signingBlocks) :
    Positioned (addresses initial) x req a.key (signs (afterSetter ep w) (runDecoded RecordBuild.ARM64.leave v) b) b := by
  let s := afterSetter ep w
  obtain ⟨sp,_,ptr,live,branch⟩ := prog
  rcases branch with ⟨_,ip,read,write,_⟩ | ⟨bad,_⟩
  case inr => simp [room] at bad
  have top := sp.trans start.regs.2.1
  have root : s.readReg64 .x20 = rootPtr initial := ptr.root.trans start.regs.2.2.2.2.1
  have enter : Positioned (addresses initial) x req a.key s .increment :=
    ⟨ip,top,⟨read,write⟩,root⟩
  let t := runDecoded (adjust (op true)) s
  have args : Positioned (addresses initial) x req a.key t .build := by
    obtain ⟨pc,_,stack,_⟩ := adjust_effect true read write
    refine ⟨?_,stack.trans top,trivial,trivial⟩
    rw [pc,ip,BitVec.add_assoc];rfl
  have call : Positioned (addresses initial) x req a.key (runDecoded [mov .x0 .x20] t) (.call .build) := by
    rw [show runDecoded [mov .x0 .x20] t = (t.writeReg64 .x0 (t.readReg64 .x20)).advancePC from move_effect t 0 20]
    refine ⟨?_,args.stack,trivial,trivial⟩
    change t.pc + 4 = _
    rw [args.pc,BitVec.add_assoc];rfl
  have status : Positioned (addresses initial) x req a.key (runDecoded RecordBuild.ARM64.leave v) .status :=
    ⟨h.pc,h.stack.trans top,trivial,h.status⟩
  simp [signingBlocks] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact enter
  · exact args
  · exact call
  · exact status

end Discv5.RecordChange.ARM64
