import ImportedProofs.Secp256k1Sign.RecordChangeReturnedX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeDockX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {s : Cpu} {base : Val}


attribute [local irreducible] step

open Discv5.RecordBuild.X86_64 (statePtr)
open Discv5.RecordBuild (stateAt)
open Crypto.X86_64 (byteView)

def signingCall (s : Cpu) := toBuild (step (adjust true) s)

theorem SetterReturn.advance {q : Cpu} {endpoint : Bool} (h : SetterReturn base endpoint q s)
    (normal : canonical (base + 96) = true) (target : canonical (base + 132) = true)
    (build : canonical (base - BitVec.ofNat 64 (distance .build)) = true)
    (apart : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (d : Decision x req sk before saved source current s.regs.rbp s.regs.rax)
    (frame : Same (window s.mem.read s.regs.rbp) (window current s.regs.rbp)) :
    let t := afterSetter endpoint s
    let u := signingCall t
    t.regs.rsp = q.regs.rsp ∧ t.mem = s.mem ∧ Pointers q t ∧ t.ms = none ∧
    ((full x req.writes = false ∧ t.rip = base + 101 ∧
        canonical (base - BitVec.ofNat 64 (distance .build)) = true ∧
        Dock base t u ∧
        BuildStart x req sk before saved (byteView u.mem) (statePtr u)) ∨
     (full x req.writes = true ∧ t.rip = base + 132 ∧
        Rejection x req sk before saved (window t.mem.read t.regs.rbp))) := by
  let t := afterSetter endpoint s
  obtain ⟨active,mem,regs,_,branch⟩ :=
    choose endpoint h.pc h.live normal target d frame
  have sp : t.regs.rsp = s.regs.rsp := congrArg Regs.rsp regs
  have root : t.regs.rbp = s.regs.rbp := congrArg Regs.rbp regs
  have tmp : t.regs.r12 = s.regs.r12 := congrArg Regs.r12 regs
  have scratch : t.regs.r15 = s.regs.r15 := congrArg Regs.r15 regs
  refine ⟨sp.trans h.stack,mem,h.pointers.trans ⟨root,tmp,scratch⟩,active,?_⟩
  rcases branch with ⟨room,pc,accepted⟩ | rejected
  · have stable : Same (stateAt (byteView t.mem) t.regs.rbp) (window current t.regs.rbp) := by
      rw [mem,root];exact frame
    exact .inl ⟨room,pc,build,dock pc active build (by rw [regs];exact apart) accepted stable⟩
  · exact .inr rejected

end Discv5.RecordChange.X86_64
