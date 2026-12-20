import ImportedProofs.Secp256k1Sign.RecordChangeDecision
import ImportedProofs.Secp256k1Sign.RecordChangeBuildX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeBranchX86_64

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

def afterSetter (endpoint : Bool) (s : Cpu) :=
  step (jumpStatus false) (step checkStatus (if endpoint then step ⟨.jmp (.rel 24),2⟩ s else s))

theorem choose (endpoint : Bool) (pc : s.rip = base + if endpoint then 70 else 96)
    (live : s.ms = none) (normal : canonical (base + 96) = true)
    (target : canonical (base + 132) = true)
    (d : Decision x req sk before saved source current s.regs.rbp s.regs.rax)
    (frame : Same (window s.mem.read s.regs.rbp) (window current s.regs.rbp)) :
    let t := afterSetter endpoint s
    t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧ t.flags.df = s.flags.df ∧
    ((full x req.writes = false ∧ t.rip = base + 101 ∧ Accepted x req sk before saved source current t.regs.rbp) ∨
     (full x req.writes = true ∧ t.rip = base + 132 ∧ Rejection x req sk before saved (window t.mem.read t.regs.rbp))) := by
  let q := {s with rip := base + 96}
  have atCheck : (if endpoint then step ⟨.jmp (.rel 24),2⟩ s else s) = q := by
    cases endpoint
    · change s = {s with rip := base + 96}
      rw [show base + 96 = s.rip from pc.symm]
    · have nextIP : s.rip + 26 = base + 96 := by rw [pc,BitVec.add_assoc];rfl
      rw [if_pos rfl,skip s live (nextIP.symm ▸ normal),nextIP]
  obtain ⟨ip,active,regs,mem,df⟩ := status_effect q false base live rfl target
  rw [afterSetter,atCheck]
  refine ⟨active,mem,regs,df,?_⟩
  rw [regs,mem,ip,show q.regs = s.regs from rfl,d.status]
  cases fullTable : full x req.writes with
  | true => exact .inr ⟨rfl,rfl,(d.reject fullTable).move frame (fun _ _ => rfl)⟩
  | false => exact .inl ⟨rfl,rfl,d.ready fullTable⟩

end Discv5.RecordChange.X86_64
