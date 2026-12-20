import ImportedProofs.Secp256k1Sign.RecordChangeReturnedRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeDockRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (execute)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {s : CPU} {base : Addr}


open Discv5.RecordBuild.RISCV64 (statePtr)
open Discv5.RecordBuild (stateAt)

def signingCall (base : Addr) (s : CPU) := toBuild base (execute (adjust true) s)

theorem SetterReturn.advance {q : CPU} {endpoint : Bool} (h : SetterReturn base endpoint q s)
    (d : Decision x req sk before saved source current (s.reg 18) (s.reg 10#5))
    (frame : Same (window s.mem.read8 (s.reg 18)) (window current (s.reg 18))) :
    let t := afterSetter endpoint s
    let u := signingCall base t
    t.reg 2 = q.reg 2 ∧ t.mem = s.mem ∧ Pointers q t ∧
    ((full x req.writes = false ∧ t.pc = base + 102 ∧
        Dock base t u ∧
        BuildStart x req sk before saved u.mem (statePtr u)) ∨
     (full x req.writes = true ∧ t.pc = base + 138 ∧
        Rejection x req sk before saved (window t.mem.read8 (t.reg 18)))) := by
  let t := afterSetter endpoint s
  obtain ⟨sp,mem,tmp,root,scratch,branch⟩ :=
    choose endpoint h.pc d frame
  refine ⟨sp.trans h.stack,mem,h.pointers.trans ⟨root,tmp,scratch⟩,?_⟩
  rcases branch with ⟨room,pc,accepted⟩ | rejected
  · have stable : Same (stateAt t.mem (t.reg 18)) (window current (t.reg 18)) := by
      rw [mem,root];exact frame
    exact .inl ⟨room,pc,dock pc accepted stable⟩
  · exact .inr rejected

end Discv5.RecordChange.RISCV64
