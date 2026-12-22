import ImportedProofs.Secp256k1Sign.StepCheck
import ImportedProofs.Secp256k1Sign.StepBodyPathARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def visitPath (s : State) (b : Stream) (p n : Nat) :=
  headerPath s ++
    match head b p n with
    | .item sz tag => bodyPath (s.mem.read64) (position s) sz tag
    | _ => []

def Visited (s t : State) (base : Word) (b : Stream) (p n : Nat) : Head → Prop
  | .done => t.pc = base+460 ∧ n = 0 ∧ scan b p n = some []
  | .malformed => t.pc = base+680 ∧ t.readReg64 .x0 = 3 ∧ scan b p n = none
  | .item sz tag =>
    ∃ result, CheckedItem s.mem.read8 (position s) (limit s) b p n sz tag result ∧
      match result with
      | .localResult valid =>
        t.pc = base+(if valid then 444 else 680) ∧ t.readReg64 .x0 = 3
      | .owned q len =>
        t.pc = base+380 ∧ t.readReg64 .x0 = q ∧
        t.readReg64 .x1 = BitVec.ofNat 64 len

theorem visit (s : State) (base : Word) (pc : s.pc = base+88)
    {b p n} (pending : Pending s.mem.read8 (position s) (limit s) b p n)
    (read : ∀ j : Nat, j+8 ≤ n → j%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true) :
    let t := runDecoded (visitPath s b p n) s
    Frame s t ∧ Visited s t base b p n (head b p n) := by
  let u := runDecoded (headerPath s) s
  obtain ⟨k,h⟩ := classify s base pc pending read
  have frm : Frame s u := ⟨k.live,k.stack,k.memory,fun r hi => by
      rw [k.args r hi]
      have ne : r ≠ 0#5 := by bv_omega
      simp [State.writeReg64,State.readReg64,RegFile.write,RegFile.read,ne]⟩
  have pos : position u = position s := frm.args 24 (by decide)
  have status : u.readReg64 .x0 = 3 := k.status
  have view := word_view s.mem (position s) n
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
    have result := body_effect u base ip (by
      intro j room aligned
      rw [sz] at room
      rw [frm.memory,pos]
      exact read _ (room.trans x.fits) aligned)
    rw [frm.memory,pos,sz,tg] at result
    have checked := x.checked view
    cases outcome : probe (s.mem.read64) (position s) len.toNat tag.toNat with
    | localResult valid =>
      rw [outcome] at checked result
      exact ⟨frm.trans result.2.toFrame,_,checked,result.1,result.2.status.trans status⟩
    | owned q len =>
      rw [outcome] at checked result
      exact ⟨frm.trans result.2.2.2,_,checked,result.1,result.2.1,result.2.2.1⟩

end Discv5.Step.ARM64
