import ImportedProofs.Secp256k1Sign.RecordChangeInvokeX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeSchedule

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


open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

/-- The loader can quantify over these native registers and retained
    addresses independently of the ENR, private key or signing result. -/
structure BuildSite (s u : Cpu) (text : Address → Prop) : Prop where
  pc : u.rip = s.rip - BitVec.ofNat 64 (distance .build)
  back : returnPC u = s.rip + 113
  stack : u.regs.rsp = s.regs.rsp - 56 - 8
  state : statePtr u = rootPtr s
  running : u.ms = none
  forward : u.flags.df = false
  loaded : Retained text s.mem.read u.mem.read

variable {t w : Cpu} {sk : Vector UInt8 32} {text : Address → Prop}

theorem Progress.build_site {ep : Bool}
    (h : Progress s.rip ep t w x req sk (stateAt (byteView s.mem) (rootPtr s))
      (window t.mem.read (tmpPtr s)))
    (reach : Reached s (afterSetter ep w) (signingCall (afterSetter ep w)) x req sk)
    (forward : (afterSetter ep w).flags.df = false)
    (loaded : Retained text s.mem.read (signingCall (afterSetter ep w)).mem.read) :
    BuildSite s (signingCall (afterSetter ep w)) text := by
  have d := reach.dock
  have top := d.stack.trans (congrArg (fun p => p - 8) reach.stack)
  have ptr := d.arg.trans reach.root
  let v := afterSetter ep w
  obtain ⟨_,_,_,live,branch⟩ := h
  rcases branch with ⟨_,pc,target,_⟩ | ⟨bad,_⟩
  case inr => simp [reach.data.room] at bad
  have loc : (adjusted true v).rip = s.rip + 105 := by
    change v.rip + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have active : (adjusted true v).ms = none := live
  have ip : (step (move .rdi .rbp) (adjusted true v)).rip =
      s.rip + BitVec.ofNat 64 (site .build) := by
    rw [move_effect _ _ _ active]
    change (adjusted true v).rip + 3 = _
    rw [loc,BitVec.add_assoc];rfl
  have ok : (step (move .rdi .rbp) (adjusted true v)).ms = none := by
    rw [move_effect _ _ _ active]; exact active
  refine ⟨d.pc,d.link,top,ptr,?_,?_,loaded⟩
  all_goals rw [signingCall,adjust_effect true _ live,toBuild,call_effect .build _ _ ok ip target,move_effect _ _ _ active]
  · exact live
  · exact forward

end Discv5.RecordChange.X86_64
