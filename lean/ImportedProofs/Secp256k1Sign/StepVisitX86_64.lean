import ImportedProofs.Secp256k1Sign.StepCheck
import ImportedProofs.Secp256k1Sign.StepBodyPathX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def visitPath (s : Cpu) (b : Stream) (p n : Nat) :=
  headerPath s ++
    match head b p n with
    | .item sz tag => bodyPath (s.mem.readSize .q) (position s) sz tag
    | _ => []

def Visited (s t : Cpu) (base : Word) (b : Stream) (p n : Nat) : Head → Prop
  | .done => t.rip = base+491 ∧ n = 0 ∧ scan b p n = some []
  | .malformed => t.rip = base+710 ∧ t.regs.rax = 3 ∧ scan b p n = none
  | .item sz tag =>
    ∃ result, CheckedItem s.mem.read (position s) (limit s) b p n sz tag result ∧
      match result with
      | .localResult valid =>
        t.rip = base+(if valid then 478 else 710) ∧ t.regs.rax = 3
      | .owned q len =>
        t.rip = base+406 ∧ t.regs.rdi = q ∧
        t.regs.rsi = BitVec.ofNat 64 len

theorem visit (s : Cpu) (base : Word) (pc : s.rip = base+77)
    {b p n} (pending : Pending s.mem.read (position s) (limit s) b p n)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true)
    (safe : Destinations base) (full : canonical (base+491) = true) :
    let t := execute (visitPath s b p n) s
    Frame s t ∧ Visited s t base b p n (head b p n) := by
  let u := execute (headerPath s) s
  obtain ⟨k,h⟩ := classify s base pc live full bad pending
  have frm : Frame s u := by
    refine ⟨k.live,k.direction,k.memory,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [k.regs] <;> rfl
  have pos : position u = position s := frm.cursor
  have status : u.regs.rax = 3 := by
    change (execute (headerPath s) s).regs.rax = _
    rw [k.regs]; rfl
  have view := qword_view s.mem (position s) n
  rw [visitPath,execute_append]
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
    have result := body_effect u base ip frm.live bad ok port safe
    rw [frm.memory,pos,sz,tg] at result
    have checked := x.checked view
    cases outcome : probe (s.mem.readSize .q) (position s) len.toNat tag.toNat with
    | localResult valid =>
      rw [outcome] at checked result
      exact ⟨frm.trans result.2.toFrame,_,checked,result.1,result.2.status.trans status⟩
    | owned q len =>
      rw [outcome] at checked result
      exact ⟨frm.trans result.2.2.2,_,checked,result.1,result.2.1,result.2.2.1⟩

end Discv5.Step.X86_64
