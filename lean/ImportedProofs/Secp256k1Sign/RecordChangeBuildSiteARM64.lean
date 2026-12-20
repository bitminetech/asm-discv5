import ImportedProofs.Secp256k1Sign.RecordChangeInvokeARM64

import ImportedProofs.Secp256k1Sign.RecordChangeSchedule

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


open Crypto.HMACSHA256.ARM64 (writeWords_perm)

/-- The loader can quantify over these native registers and retained
    addresses independently of the ENR, private key or signing result. -/
structure BuildSite (s u : State) (text : Address → Prop) : Prop where
  pc : u.pc = s.pc - BitVec.ofNat 64 (distance .build)
  back : u.readReg64 .lr = s.pc + 140
  stack : u.sp = s.sp - 96
  state : statePtr u = rootPtr s
  running : u.status = .Running
  permission : ∀ q, u.mem.perm q = s.mem.perm q
  readable : Reads s.mem u.mem
  loaded : Retained text s.mem.read8 u.mem.read8

variable {t w : State} {sk : Vector UInt8 32} {text : Address → Prop}

theorem Progress.build_site {ep : Bool}
    (h : Progress s.pc ep t w x req sk (stateAt s.mem (rootPtr s))
      (window t.mem.read8 (tmpPtr s)))
    (reach : Reached s (afterSetter ep w) (signingCall (afterSetter ep w)) x req sk)
    (prior : Resident text s.mem w.mem)
    (loaded : Retained text s.mem.read8 (signingCall (afterSetter ep w)).mem.read8) :
    BuildSite s (signingCall (afterSetter ep w)) text := by
  have d := reach.dock
  have top := d.stack.trans reach.stack
  have ptr := d.arg.trans reach.root
  let v := afterSetter ep w
  obtain ⟨_,mem,_,live,branch⟩ := h
  rcases branch with ⟨_,pc,read,write,_⟩ | ⟨bad,_⟩
  case inr => simp [reach.data.room] at bad
  obtain ⟨ip,ok,_,stored,_⟩ := adjust_effect true read write
  have loc : (runDecoded (adjust (op true)) v).pc = s.pc + 132 := by
    rw [ip,pc,BitVec.add_assoc];rfl
  obtain ⟨_,_,_,_,status,ram⟩ := enter_build _ _ loc
  refine ⟨d.pc,d.link,top,ptr,status.trans (ok.trans live),?_,?_,loaded⟩
  · rw [signingCall,ram,stored,mem]
    intro q
    simp only [Memory.write64,perm_write8]
    exact prior.perm q
  · rw [signingCall,ram,stored,mem]
    exact fun p n old => canRead_write64 _ _ _ _ _ (prior.reads p n old)

end Discv5.RecordChange.ARM64
