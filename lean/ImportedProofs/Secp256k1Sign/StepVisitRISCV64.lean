import ImportedProofs.Secp256k1Sign.StepCheck
import ImportedProofs.Secp256k1Sign.StepBodyPathRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def visitPath (s : CPU) (b : Stream) (p n : Nat) :=
  headerPath s ++
    match head b p n with
    | .item sz tag => bodyPath (s.mem.read64) (s.reg 22) sz tag
    | _ => []

def Visited (s t : CPU) (base : Word) (b : Stream) (p n : Nat) : Head → Prop
  | .done => t.pc = base+358 ∧ n = 0 ∧ scan b p n = some []
  | .malformed => t.pc = base+530 ∧ t.reg 10 = 3 ∧ scan b p n = none
  | .item sz tag =>
    ∃ result, CheckedItem s.mem.read8 (s.reg 22) (s.reg 23) b p n sz tag result ∧
      match result with
      | .localResult valid =>
        t.pc = base+(if valid then 348 else 530) ∧ t.reg 10 = 3
      | .owned q len =>
        t.pc = base+300 ∧ t.reg 10 = q ∧
        t.reg 11 = BitVec.ofNat 64 len

theorem visit (s : CPU) (base : Word) (pc : s.pc = base+68)
    {b p n} (pending : Pending s.mem.read8 (s.reg 22) (s.reg 23) b p n) :
    let t := execute (visitPath s b p n) s
    Frame s t ∧ Visited s t base b p n (head b p n) := by
  let u := execute (headerPath s) s
  obtain ⟨k,e,h⟩ := classify s base pc pending
  have frm : Frame s u := ⟨k.memory,k.stack,k.node,fun r hi _ => k.args r hi⟩
  have pos : u.reg 22 = s.reg 22 := frm.args 22 (by decide) (by decide)
  have status : u.reg 10 = 3 := e
  have view := word_view s.mem (s.reg 22) n
  rw [visitPath,run_append]
  cases choice : head b p n with
  | done =>
    rw [choice] at h
    have endList := pending.exhausted view ((pending.inspect view).trans choice)
    exact ⟨frm,h,endList.2⟩
  | malformed =>
    rw [choice] at h
    exact ⟨frm,h,status,pending.malformed view ((pending.inspect view).trans choice)⟩
  | item len tag =>
    rw [choice] at h
    have x := pending.item view ((pending.inspect view).trans choice)
    obtain ⟨ip,sz,tg⟩ := h
    have result := body_effect u base ip
    rw [frm.memory,pos,sz,tg] at result
    have checked := x.checked view
    cases outcome : probe (s.mem.read64) (s.reg 22) len.toNat tag.toNat with
    | localResult valid =>
      rw [outcome] at checked result
      exact ⟨frm.trans result.2.toFrame,_,checked,result.1,result.2.status.trans status⟩
    | owned q len =>
      rw [outcome] at checked result
      exact ⟨frm.trans result.2.2.2,_,checked,result.1,result.2.1,result.2.2.1⟩

end Discv5.Step.RISCV64
