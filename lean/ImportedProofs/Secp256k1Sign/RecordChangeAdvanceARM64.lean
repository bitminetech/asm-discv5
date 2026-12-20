import ImportedProofs.Secp256k1Sign.RecordChangeReturnedARM64
import ImportedProofs.Secp256k1Sign.RecordChangeDockARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {s : State} {base : Address}


attribute [local irreducible] runDecoded

open Discv5.RecordBuild.ARM64 (statePtr)
open Discv5.RecordBuild (stateAt)

def signingCall (s : State) := toBuild (runDecoded (adjust (op true)) s)

theorem SetterReturn.advance {q : State} {endpoint : Bool} (h : SetterReturn base endpoint q s)
    (read : s.mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true)
    (d : Decision x req sk before saved source current (s.readReg64 .x20) (s.readReg64 .x0))
    (frame : Same (window s.mem.read8 (s.readReg64 .x20)) (window current (s.readReg64 .x20))) :
    let t := afterSetter endpoint s
    let u := signingCall t
    t.sp = q.sp ∧ t.mem = s.mem ∧ Pointers q t ∧ t.status = .Running ∧
    ((full x req.writes = false ∧ t.pc = base + 120 ∧
        t.mem.canRead (t.readReg64 .x20 + 104) 8 = true ∧
        t.mem.canWrite (t.readReg64 .x20 + 104) 8 = true ∧
        Dock base t u ∧
        BuildStart x req sk before saved u.mem (statePtr u)) ∨
     (full x req.writes = true ∧ t.pc = base + 168 ∧
        Rejection x req sk before saved (window t.mem.read8 (t.readReg64 .x20)))) := by
  let t := afterSetter endpoint s
  obtain ⟨sp,mem,live,tmp,root,scratch,branch⟩ :=
    choose endpoint h.pc d frame
  refine ⟨sp.trans h.stack,mem,h.pointers.trans ⟨root,tmp,scratch⟩,live.trans h.live,?_⟩
  rcases branch with ⟨room,pc,accepted⟩ | rejected
  · have stable : Same (stateAt t.mem (t.readReg64 .x20)) (window current (t.readReg64 .x20)) := by
      rw [mem,root];exact frame
    exact .inl ⟨room,pc,by rw [mem,root];exact read,
      by rw [mem,root];exact write,
      dock pc (by rw [mem,root];exact read) (by rw [mem,root];exact write)
      accepted stable⟩
  · exact .inr rejected

end Discv5.RecordChange.ARM64
