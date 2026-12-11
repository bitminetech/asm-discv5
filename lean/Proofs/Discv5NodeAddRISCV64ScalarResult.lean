import Proofs.Discv5NodeAddRISCV64ScalarControl
import Proofs.Discv5NodeAddRISCV64ScalarData
import Proofs.Discv5NodeAddRISCV64PeerData
import Proofs.Discv5SetEndpointRISCV64ScalarPeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR_stack regNumber
  ScalarRead ScalarWrite JumpAligned allowedDst load_base_present store_registers_present)

abbrev executeScalar := Discv5.NodeFind.RISCV64.executeScalar

def ScalarSupported : instruction → Prop
  | .ITYPE (_,_,dst,_) | .RTYPE (_,_,dst,_) | .SHIFTIOP (_,_,dst,_)
  | .UTYPE (_,dst,.LUI) => allowedDst dst
  | .JAL (_,dst) | .JALR (_,_,dst) => allowedDst dst ∧ regNumber dst ≠ 2
  | .LOAD (_,_,dst,unsigned,width) => allowedDst dst ∧ regNumber dst ≠ 2 ∧
      ((unsigned = false ∧ width = 8) ∨ (unsigned = true ∧ width = 1))
  | .STORE (_,_,_,width) => width = 8 ∨ width = 1
  | .BTYPE _ => True
  | _ => False

private instance (dst : regidx) : Decidable (allowedDst dst) := by
  unfold allowedDst
  infer_instance

instance (op : instruction) : Decidable (ScalarSupported op) := by
  cases op <;> try (exact isFalse id)
  case ITYPE args => exact (inferInstance : Decidable (allowedDst args.2.2.1))
  case RTYPE args => exact (inferInstance : Decidable (allowedDst args.2.2.1))
  case SHIFTIOP args => exact (inferInstance : Decidable (allowedDst args.2.2.1))
  case UTYPE args =>
    rcases args with ⟨imm,dst,op⟩
    cases op <;> first | exact isFalse id | exact (inferInstance : Decidable (allowedDst dst))
  case JAL args => exact (inferInstance : Decidable (allowedDst args.2 ∧ regNumber args.2 ≠ 2))
  case JALR args =>
    exact (inferInstance : Decidable (allowedDst args.2.2 ∧ regNumber args.2.2 ≠ 2))
  case LOAD args =>
    exact (inferInstance : Decidable (allowedDst args.2.2.1 ∧ regNumber args.2.2.1 ≠ 2 ∧
      ((args.2.2.2.1 = false ∧ args.2.2.2.2 = 8) ∨ (args.2.2.2.1 = true ∧ args.2.2.2.2 = 1))))
  case STORE args => exact (inferInstance : Decidable (args.2.2.2 = 8 ∨ args.2.2.2 = 1))
  case BTYPE => exact isTrue trivial

structure ScalarLoans (p : Placement) (initial s : Machine) (pc : Address) (instr : instruction) : Prop where
  read : ∀ a w, ScalarRead s instr = some (a,w) → SpanOf (Readable p initial) a w
  write : ∀ a w, ScalarWrite s instr = some (a,w) → SpanOf (Writable p initial) a w
  readAligned : ∀ a, ScalarRead s instr = some (a,8) → a.toNat % 8 = 0
  writeAligned : ∀ a, ScalarWrite s instr = some (a,8) → a.toNat % 8 = 0
  jump : JumpAligned pc instr

def scalarDestination : instruction → Option regidx
  | .SHIFTIOP (_,_,dst,_) => some dst
  | op => Discv5.SetEndpoint.RISCV64.scalarDst op

structure ScalarResult (p : Placement) (initial s t : Machine) (base : Address) (instr : instruction) : Prop where
  frame : Frame p initial t
  stack : (∀ dst, scalarDestination instr = some dst → regNumber dst ≠ 2) →
    t.regs.get? .x2 = s.regs.get? .x2
  patch : ∀ peer byte, PeerOutside p initial base peer →
    (executeScalar instr).run (patch s peer byte) = .ok (.Retire_Success ()) (patch t peer byte)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem scalar_result {p : Placement} {initial s t : Machine} {base pc next : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (instr : instruction) (supported : ScalarSupported instr) (loans : ScalarLoans p initial s pc instr)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (effect : (executeScalar instr).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base instr := by
  cases instr <;> try contradiction
  case ITYPE args =>
    rcases args with ⟨imm,src,dst,op⟩
    change (execute_ITYPE imm src dst op).run s = _ at effect
    have patched := fun peer byte (_ : PeerOutside p initial base peer) => immediate_patch peer byte effect
    obtain ⟨value,rfl⟩ := immediate_form effect
    exact ⟨frame.assign dst value supported,fun fixed => by rw [assignGPR_stack,if_neg (fixed dst rfl)],patched⟩
  case RTYPE args =>
    rcases args with ⟨b,a,dst,op⟩
    change (execute_RTYPE b a dst op).run s = _ at effect
    have patched := fun peer byte (_ : PeerOutside p initial base peer) => register_binary_patch peer byte effect
    obtain ⟨value,rfl⟩ := register_binary_form effect
    exact ⟨frame.assign dst value supported,fun fixed => by rw [assignGPR_stack,if_neg (fixed dst rfl)],patched⟩
  case SHIFTIOP args =>
    rcases args with ⟨shift,src,dst,op⟩
    change (execute_SHIFTIOP shift src dst op).run s = _ at effect
    have patched := fun peer byte (_ : PeerOutside p initial base peer) => shift_immediate_patch peer byte effect
    obtain ⟨value,rfl⟩ := shift_immediate_form effect
    exact ⟨frame.assign dst value supported,fun fixed => by rw [assignGPR_stack,if_neg (fixed dst rfl)],patched⟩
  case UTYPE args =>
    rcases args with ⟨imm,dst,op⟩
    cases op <;> try contradiction
    change (execute_UTYPE imm dst .LUI).run s = _ at effect
    have patched := fun peer byte (_ : PeerOutside p initial base peer) => lui_patch peer byte effect
    obtain ⟨value,rfl⟩ := lui_form effect
    exact ⟨frame.assign dst value supported,fun fixed => by rw [assignGPR_stack,if_neg (fixed dst rfl)],patched⟩
  case BTYPE args =>
    rcases args with ⟨imm,b,a,op⟩
    change (execute_BTYPE imm b a op).run s = _ at effect
    have zca := (entry.platform.profile s frame.1.1).1
    obtain ⟨post,stack⟩ := scalar_branch_frame frame atPC loans.jump zca effect
    exact ⟨post,fun _ => stack,fun peer byte outside =>
      Discv5.SetEndpoint.RISCV64.branch_patch peer byte atPC loans.jump zca
        (entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1).1 effect⟩
  case JAL args =>
    rcases args with ⟨imm,dst⟩
    change (execute_JAL imm dst).run s = _ at effect
    have ok : allowedDst dst ∧ regNumber dst ≠ 2 := supported
    have zca := (entry.platform.profile s frame.1.1).1
    obtain ⟨post,stack⟩ := scalar_jal_frame frame atPC atNext loans.jump zca ok.1 ok.2 effect
    exact ⟨post,fun _ => stack,fun peer byte outside =>
      Discv5.SetEndpoint.RISCV64.jal_patch peer byte atPC atNext loans.jump zca
        (entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1).1 effect⟩
  case JALR args =>
    rcases args with ⟨imm,src,dst⟩
    change (execute_JALR imm src dst).run s = _ at effect
    have ok : allowedDst dst ∧ regNumber dst ≠ 2 := supported
    obtain ⟨zca,elp⟩ := entry.platform.profile s frame.1.1
    obtain ⟨post,stack⟩ := scalar_jalr_frame frame atNext zca elp ok.1 ok.2 effect
    exact ⟨post,fun _ => stack,fun peer byte outside => by
      obtain ⟨patchedZca,patchedElp⟩ := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
      exact Discv5.SetEndpoint.RISCV64.jalr_patch peer byte atNext zca elp patchedZca patchedElp effect⟩
  case LOAD args =>
    rcases args with ⟨imm,src,dst,unsigned,width⟩
    change (execute_LOAD imm src dst unsigned width).run s = _ at effect
    rcases supported with ⟨allowed,sp,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · obtain ⟨v,baseReg⟩ := load_base_present src dst imm false (.inr rfl) effect
      have seen : ScalarRead s (.LOAD (imm,src,dst,false,8)) = some (v + imm.signExtend 64,8) := by
        simp only [ScalarRead,baseReg,Option.map_some]; rfl
      have loan := loans.read _ _ seen
      have align := loans.readAligned _ seen
      obtain ⟨post,stack⟩ := load_word_frame entry frame baseReg allowed sp loan align effect
      exact ⟨post,fun _ => stack,fun _ byte outside =>
        load_dword_patch entry frame.1 outside byte src dst imm baseReg loan align effect⟩
    · obtain ⟨v,baseReg⟩ := load_base_present src dst imm true (.inl rfl) effect
      have seen : ScalarRead s (.LOAD (imm,src,dst,true,1)) = some (v + imm.signExtend 64,1) := by
        simp only [ScalarRead,baseReg,Option.map_some]; rfl
      have loan := loans.read _ _ seen
      obtain ⟨post,stack⟩ := load_byte_frame entry frame baseReg allowed sp loan effect
      exact ⟨post,fun _ => stack,fun _ byte outside =>
        load_unsigned_byte_patch entry frame.1 outside byte src dst imm baseReg loan effect⟩
  case STORE args =>
    rcases args with ⟨imm,src,dst,width⟩
    change (execute_STORE imm src dst width).run s = _ at effect
    rcases supported with rfl | rfl
    · obtain ⟨v,d,baseReg,dataReg⟩ := store_registers_present src dst imm (.inr rfl) effect
      have seen : ScalarWrite s (.STORE (imm,src,dst,8)) = some (v + imm.signExtend 64,8) := by
        simp only [ScalarWrite,baseReg,Option.map_some]; rfl
      have loan := loans.write _ _ seen
      have align := loans.writeAligned _ seen
      obtain ⟨post,stack⟩ := store_word_frame entry frame baseReg dataReg loan align effect
      exact ⟨post,fun _ => stack,fun _ byte outside =>
        store_dword_patch entry frame.1 outside byte src dst imm baseReg dataReg loan align effect⟩
    · obtain ⟨v,d,baseReg,dataReg⟩ := store_registers_present src dst imm (.inl rfl) effect
      have seen : ScalarWrite s (.STORE (imm,src,dst,1)) = some (v + imm.signExtend 64,1) := by
        simp only [ScalarWrite,baseReg,Option.map_some]; rfl
      have loan := loans.write _ _ seen
      obtain ⟨post,stack⟩ := store_byte_frame entry frame baseReg dataReg loan effect
      exact ⟨post,fun _ => stack,fun _ byte outside =>
        store_byte_patch entry frame.1 outside byte src dst imm baseReg dataReg loan effect⟩

end Discv5.NodeAdd.RISCV64
