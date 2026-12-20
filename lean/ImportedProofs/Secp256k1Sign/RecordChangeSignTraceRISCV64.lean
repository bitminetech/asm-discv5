import ImportedProofs.Secp256k1Sign.RecordChangePrefixRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeUnwindRISCV64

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


def signs (s returned : CPU) : Block → CPU
  | .increment => s
  | .build => RecordBuild.RISCV64.execute (adjust true) s
  | .call .build => (⟨.add 10 0 18,2⟩ : Instruction).step (RecordBuild.RISCV64.execute (adjust true) s)
  | .status => returned
  | _ => s

theorem Rejoined.sign_positions {a : NestedBuild l layout p (Change.next x req.writes)}
    {e : a.Environment} {tick v out tr} {ep : Bool} {journal : StateBytes} {q w : CPU}
    (h : Rejoined (req := req) initial.pc (afterSetter ep w) a before saved capacity used e tick v out tr)
    (start : AfterSave initial q x req a.key)
    (prog : Progress initial.pc ep q w x req a.key before journal)
    (room : full x req.writes = false)
    (b : Block) (present : b ∈ signingBlocks) :
    Positioned (addresses initial) (signs (afterSetter ep w) (RecordBuild.RISCV64.exitState v) b) b := by
  let s := afterSetter ep w
  obtain ⟨sp,_,ptr,branch⟩ := prog
  rcases branch with ⟨_,ip,_⟩ | ⟨bad,_⟩
  case inr => simp [room] at bad

  have root : s.reg 18 = rootPtr initial := ptr.root.trans start.regs.2.2.2.1
  have enter : Positioned (addresses initial) s .increment :=
    ⟨ip,root⟩
  let t := RecordBuild.RISCV64.execute (adjust true) s
  have args : Positioned (addresses initial) t .build := by
    refine ⟨?_,trivial⟩
    rw [(adjust_effect true s).1,ip,BitVec.add_assoc];rfl
  have call : Positioned (addresses initial) ((⟨.add 10 0 18,2⟩ : Instruction).step t) (.call .build) := by
    refine ⟨?_,trivial⟩
    change t.pc + 2 = _
    rw [args.pc,BitVec.add_assoc];rfl
  have status : Positioned (addresses initial) (RecordBuild.RISCV64.exitState v) .status :=
    ⟨h.pc,trivial⟩
  simp [signingBlocks] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact enter
  · exact args
  · exact call
  · exact status

end Discv5.RecordChange.RISCV64
