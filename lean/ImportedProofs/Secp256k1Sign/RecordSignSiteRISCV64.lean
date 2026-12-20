import ImportedProofs.Secp256k1Sign.RecordSignPositionRISCV64
import ImportedProofs.Secp256k1Sign.RecordSavedSignRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open Discv5.IDSign.RISCV64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)

variable {s t : CPU} {n v : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {env : Policy layout p} {tick : Nat} {seen : List Access}
    {c d : Nested (linkedAddress l + relative l .sign)}

private theorem sign_entry (l : LinkLayout) (a : CPU) :
    let z := entryState .sign l (linkedAddress l) a
    z.reg 1 = a.pc + 4 ∧ z.reg 2 = a.reg 2 ∧ z.reg 9 = a.reg 9 ∧ z.reg 18 = a.reg 18 ∧
    z.reg 10 = a.reg 10 ∧ z.reg 11 = a.reg 11 ∧ z.reg 12 = a.reg 12 ∧ z.mem = a.mem := by
  simp (config := {decide := true}) [entryState,CPU.advance,CPU.put,CPU.reg]

theorem HashRun.sign_position (h : HashRun layout p l state work x s n env tick v t seen)
    (code : CallerCode l t) :
    let child := signCall l t
    SignPosition state work child ∧
    child.pc = linkedAddress l + relative l .sign ∧ child.reg 1 = linkedAddress l + 0xaa ∧ child.mem = t.mem := by
  obtain ⟨_,ip,mem,sp,_,_,key,hash,dst⟩ := sign_args code h.pc
  obtain ⟨back,r2,_,_,r10,r11,r12,ram⟩ := sign_entry l (execute signArgs t)
  refine ⟨⟨r10.trans (key.trans h.stateReg),?_,?_,?_⟩,rfl,?_,ram.trans mem⟩
  · change (entryState .sign l (linkedAddress l) (execute signArgs t)).reg 11 = _
    rw [r11,hash,← h.stack,BitVec.add_assoc];rfl
  · change (entryState .sign l (linkedAddress l) (execute signArgs t)).reg 12 = _
    rw [r12,dst,← h.stack,BitVec.add_assoc];rfl
  · exact (r2.trans sp).trans (by rw [← h.stack];bv_omega)
  · exact back.trans (by rw [ip,BitVec.add_assoc];cases l <;> rfl)

open Crypto.HMACSHA256 (stackRegion regionSlice_inside)
open Crypto.Secp256k1.Sign.RISCV64 (borrowScope privateStack resultBuffer)

theorem SignPosition.protect {child : CPU} (pos : SignPosition state work child)
    (room : SignSpace state work 2224) (q : Address) (hit : liveAt state work q) :
    ¬(borrowScope base child).exclusive q := by
  rintro (stack | result)
  · rw [pos.private_window] at stack
    have lower := regionSlice_inside _ 0 2112 room.valid (by change 0 + 2112 ≤ 2224;decide) q stack
    rcases hit with h | h
    · exact room.distinct _ ⟨lower,h⟩
    · apply room.lower_workspace _ ⟨lower,?_⟩
      simp only [Discv5.Baseline.Region.Contains,Crypto.Baseline.Region.Contains,workspaceRegion] at h ⊢
      omega
  · rw [pos.output_eq] at result
    rcases hit with h | h
    · exact room.disjoint q h (room.result_inside _ result)
    · have room' := room.workValid
      have offset : (work + 1712).toNat = work.toNat + 1712 := offset_nat (i := 1712) (by omega)
      simp only [Discv5.Baseline.Region.Contains,Crypto.Baseline.Region.Contains,resultRegion,offset] at h result
      omega

theorem SignPosition.saved {child initial : CPU}
    (pos : SignPosition state (workPtr initial) child) (q : Address) (hit : savedAt initial q) :
    ¬(borrowScope base child).exclusive q := by
  rintro (stack | result)
  · obtain ⟨j,hj,rfl⟩ := hit
    rw [privateStack,stackRegion,pos.top,workPtr] at stack
    obtain ⟨k,hk,eq⟩ := contains_offset stack
    bv_omega
  · rw [pos.output_eq] at result
    obtain ⟨j,hj,rfl⟩ := contains_offset result
    apply saved_off initial _ hit
    exact .inl ⟨1712+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc];rfl⟩

end Discv5.RecordBuild.RISCV64
