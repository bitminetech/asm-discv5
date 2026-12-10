import Proofs.Discv5SetEndpointRISCV64ScalarFrame
import Proofs.Discv5SetEndpointRISCV64RegisterPeer

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view patchWord word_regs)
open Discv5.StoreBE.RISCV64 (patchRAM)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def allowedDst (dst : regidx) : Prop := regNumber dst ≠ 3 ∧ regNumber dst ≠ 4

def ScalarSupported : instruction → Prop
  | .ITYPE (_,_,dst,.ADDI) => allowedDst dst
  | .RTYPE (_,_,dst,op) => allowedDst dst ∧ (match op with | .ADD | .OR => True | _ => False)
  | .MUL (_,_,dst,_) | .UTYPE (_,dst,.AUIPC) | .JAL (_,dst) | .JALR (_,_,dst) => allowedDst dst
  | .LOAD (_,_,dst,signed,width) => allowedDst dst ∧ ((signed = false ∧ width = 8) ∨ (signed = true ∧ width = 1))
  | .STORE (_,_,_,width) => width = 8 ∨ width = 1
  | .BTYPE _ => True
  | _ => False

def scalarDst : instruction → Option regidx
  | .ITYPE (_,_,dst,_) | .RTYPE (_,_,dst,_) | .MUL (_,_,dst,_) | .UTYPE (_,dst,_)
  | .JAL (_,dst) | .JALR (_,_,dst) | .LOAD (_,_,dst,_,_) => some dst
  | _ => none

def ScalarRead (s : Machine) : instruction → Option (Address × Nat)
  | .LOAD (imm,src,_,_,width) => (decodeGPR s src).map (fun v => (v + imm.signExtend 64,width.toNat))
  | _ => none

def ScalarWrite (s : Machine) : instruction → Option (Address × Nat)
  | .STORE (imm,_,dst,width) => (decodeGPR s dst).map (fun v => (v + imm.signExtend 64,width.toNat))
  | _ => none

def JumpAligned (pc : Address) : instruction → Prop
  | .JAL (imm,_) => Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1
  | .BTYPE (imm,_,_,_) => Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1
  | _ => True

structure ScalarGrants (p : Placement) (initial s : Machine) (base pc : Address) (op : instruction) : Prop where
  read : ∀ a n, ScalarRead s op = some (a,n) → ∀ i < n, Readable initial base (a + BitVec.ofNat 64 i)
  write : ∀ a n, ScalarWrite s op = some (a,n) → ∀ i < n, Writable initial (a + BitVec.ofNat 64 i)
  readAligned : ∀ a, ScalarRead s op = some (a,8) → a.toNat % 8 = 0
  writeAligned : ∀ a, ScalarWrite s op = some (a,8) → a.toNat % 8 = 0
  jumpAligned : JumpAligned pc op

structure ScalarResult (p : Placement) (initial s t : Machine) (base : Address) (op : instruction) : Prop where
  frame : Frame p initial t
  patch : ∀ peer byte, PeerOutside p initial base peer →
    (executeScalar op).run (patchRAM s peer byte) = .ok (.Retire_Success ()) (patchRAM t peer byte)
  registers : ∀ reg, reg ≠ .nextPC →
    (∀ dst, scalarDst op = some dst → reg ≠ numberedReg (regNumber dst)) →
    t.regs.get? reg = s.regs.get? reg

theorem scalar_addi_result {p : Placement} {initial s t : Machine} {base : Address}
    (frame : Frame p initial s) (imm : BitVec 12) (src dst : regidx) (allow : allowedDst dst)
    (effect : (executeScalar (.ITYPE (imm,src,dst,.ADDI))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.ITYPE (imm,src,dst,.ADDI)) := by
  change (execute_ITYPE imm src dst .ADDI).run s = _ at effect
  have patched := fun peer byte (_ : PeerOutside p initial base peer) => addi_patch peer byte effect
  obtain ⟨value,_,rfl⟩ := addi_form effect
  exact ⟨frame.assign dst _ allow,patched,fun _ _ no => assignGPR_other (no dst rfl)⟩

theorem scalar_rtype_result {p : Placement} {initial s t : Machine} {base : Address}
    (frame : Frame p initial s) (a b dst : regidx) (op : rop) (allow : allowedDst dst)
    (supported : op = .ADD ∨ op = .OR)
    (effect : (executeScalar (.RTYPE (b,a,dst,op))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.RTYPE (b,a,dst,op)) := by
  change (execute_RTYPE b a dst op).run s = _ at effect
  have patched := fun peer byte (_ : PeerOutside p initial base peer) => rtype_patch peer byte supported effect
  obtain ⟨x,y,_,_,rfl⟩ := rtype_form supported effect
  exact ⟨frame.assign dst _ allow,patched,fun _ _ no => assignGPR_other (no dst rfl)⟩

theorem scalar_mul_result {p : Placement} {initial s t : Machine} {base : Address}
    (frame : Frame p initial s) (a b dst : regidx) (op : mul_op) (allow : allowedDst dst)
    (effect : (executeScalar (.MUL (b,a,dst,op))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.MUL (b,a,dst,op)) := by
  change (execute_MUL b a dst op).run s = _ at effect
  have patched := fun peer byte (_ : PeerOutside p initial base peer) => mul_patch peer byte effect
  obtain ⟨x,y,_,_,rfl⟩ := mul_form effect
  exact ⟨frame.assign dst _ allow,patched,fun _ _ no => assignGPR_other (no dst rfl)⟩

theorem scalar_auipc_result {p : Placement} {initial s t : Machine} {base pc : Address}
    (frame : Frame p initial s) (imm : BitVec 20) (dst : regidx) (allow : allowedDst dst)
    (atPC : s.regs.get? .PC = some pc)
    (effect : (executeScalar (.UTYPE (imm,dst,.AUIPC))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.UTYPE (imm,dst,.AUIPC)) := by
  change (execute_UTYPE imm dst .AUIPC).run s = _ at effect
  have patched := fun peer byte (_ : PeerOutside p initial base peer) => auipc_patch peer byte atPC effect
  rw [auipc_form atPC effect] at patched ⊢
  exact ⟨frame.assign dst _ allow,patched,fun _ _ no => assignGPR_other (no dst rfl)⟩

theorem scalar_jal_result {p : Placement} {initial s t : Machine} {base pc next : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (imm : BitVec 21) (dst : regidx) (allow : allowedDst dst)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (align : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (effect : (executeScalar (.JAL (imm,dst))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.JAL (imm,dst)) := by
  change (execute_JAL imm dst).run s = _ at effect
  have zca := (entry.platform.profile s frame.stable.1).1
  have patched := fun peer byte (outside : PeerOutside p initial base peer) =>
    jal_patch peer byte atPC atNext align zca
      (entry.platform.profile _ (patch_stable frame.stable outside.1).1).1 effect
  rw [jal_form atPC atNext align zca effect] at patched ⊢
  refine ⟨(frame.put .nextPC _ rfl).assign dst _ allow,patched,?_⟩
  intro reg notNext no
  rw [assignGPR_other (no dst rfl),read_put_other _ _ _ _ notNext]

theorem scalar_branch_result {p : Placement} {initial s t : Machine} {base pc : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (imm : BitVec 13) (a b : regidx) (op : bop)
    (atPC : s.regs.get? .PC = some pc) (align : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (effect : (executeScalar (.BTYPE (imm,b,a,op))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.BTYPE (imm,b,a,op)) := by
  change (execute_BTYPE imm b a op).run s = _ at effect
  have zca := (entry.platform.profile s frame.stable.1).1
  have patched := fun peer byte (outside : PeerOutside p initial base peer) =>
    branch_patch peer byte atPC align zca
      (entry.platform.profile _ (patch_stable frame.stable outside.1).1).1 effect
  obtain ⟨x,y,_,_,rfl⟩ := branch_form atPC align zca effect
  refine ⟨?_,patched,?_⟩
  · split
    · exact frame.put .nextPC _ rfl
    · exact frame
  · intro reg notNext _
    split
    · exact read_put_other _ _ _ _ notNext
    · rfl

theorem scalar_jalr_result {p : Placement} {initial s t : Machine} {base next : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (imm : BitVec 12) (src dst : regidx) (allow : allowedDst dst) (atNext : s.regs.get? .nextPC = some next)
    (effect : (executeScalar (.JALR (imm,src,dst))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.JALR (imm,src,dst)) := by
  change (execute_JALR imm src dst).run s = _ at effect
  obtain ⟨zca,elp,_,_⟩ := entry.platform.profile s frame.stable.1
  have patched (peer : Address) (byte : BitVec 8) (outside : PeerOutside p initial base peer) := by
    obtain ⟨patchedZca,patchedElp,_,_⟩ := entry.platform.profile (patchRAM s peer byte)
      (patch_stable frame.stable outside.1).1
    exact jalr_patch peer byte atNext zca elp patchedZca patchedElp effect
  obtain ⟨v,_,rfl⟩ := jalr_form atNext zca elp effect
  refine ⟨(frame.put .nextPC _ rfl).assign dst _ allow,patched,?_⟩
  intro reg notNext no
  rw [assignGPR_other (no dst rfl),read_put_other _ _ _ _ notNext]

theorem scalar_load_result {p : Placement} {initial s t : Machine} {base pc : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (imm : BitVec 12) (src dst : regidx) (sign : Bool) (width : word_width)
    (allow : allowedDst dst) (supported : (sign = false ∧ width = 8) ∨ (sign = true ∧ width = 1))
    (grants : ScalarGrants p initial s base pc (.LOAD (imm,src,dst,sign,width)))
    (effect : (executeScalar (.LOAD (imm,src,dst,sign,width))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.LOAD (imm,src,dst,sign,width)) := by
  change (execute_LOAD imm src dst sign width).run s = _ at effect
  rcases supported with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨v,based⟩ := load_base_present src dst imm false (.inr rfl) effect
    let addr := v + imm.signExtend 64
    have seen : ScalarRead s (.LOAD (imm,src,dst,false,8)) = some (addr,8) := by
      simp [ScalarRead,based,addr]
    have grant := grants.read addr 8 seen
    have align := grants.readAligned addr seen
    have patched := fun peer byte (outside : PeerOutside p initial base peer) =>
      load_word_patch (byte := byte) entry frame.stable outside based grant align effect
    have h := load_word_result imm src dst _ (mapped_word_load entry frame.stable src v imm based grant align)
    rw [(EStateM.Result.ok.inj (effect.symm.trans h)).2] at patched ⊢
    exact ⟨frame.assign dst _ allow,patched,fun _ _ no => assignGPR_other (no dst rfl)⟩
  · obtain ⟨v,based⟩ := load_base_present src dst imm true (.inl rfl) effect
    let addr := v + imm.signExtend 64
    have seen : ScalarRead s (.LOAD (imm,src,dst,true,1)) = some (addr,1) := by
      simp [ScalarRead,based,addr]
    have grant : Readable initial base addr := by simpa using grants.read addr 1 seen 0 (by decide)
    have patched := fun peer byte (outside : PeerOutside p initial base peer) =>
      load_byte_patch (byte := byte) entry frame.stable outside based grant effect
    have h := load_byte_result imm src dst _ (mapped_byte_load entry frame.stable src v imm based grant)
    rw [(EStateM.Result.ok.inj (effect.symm.trans h)).2] at patched ⊢
    exact ⟨frame.assign dst _ allow,patched,fun _ _ no => assignGPR_other (no dst rfl)⟩

theorem scalar_store_result {p : Placement} {initial s t : Machine} {base pc : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (imm : BitVec 12) (src dst : regidx) (width : word_width) (supported : width = 8 ∨ width = 1)
    (grants : ScalarGrants p initial s base pc (.STORE (imm,src,dst,width)))
    (effect : (executeScalar (.STORE (imm,src,dst,width))).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base (.STORE (imm,src,dst,width)) := by
  change (execute_STORE imm src dst width).run s = _ at effect
  rcases supported with rfl | rfl
  · obtain ⟨v,value,based,loaded⟩ := store_registers_present src dst imm (.inr rfl) effect
    let addr := v + imm.signExtend 64
    have seen : ScalarWrite s (.STORE (imm,src,dst,8)) = some (addr,8) := by
      simp [ScalarWrite,based,addr]
    have grant := grants.write addr 8 seen
    have align := grants.writeAligned addr seen
    have patched := fun peer byte (outside : PeerOutside p initial base peer) =>
      store_word_patch (byte := byte) entry frame.stable outside based loaded grant align effect
    have h := store_word_result src dst imm (entry.platform.writeWord s frame.stable addr grant align) align based loaded rfl
    rw [(EStateM.Result.ok.inj (effect.symm.trans h)).2] at patched ⊢
    exact ⟨frame.patchWord entry value grant align,patched,fun _ _ _ => by rw [word_regs]⟩
  · obtain ⟨v,value,based,loaded⟩ := store_registers_present src dst imm (.inl rfl) effect
    let addr := v + imm.signExtend 64
    have seen : ScalarWrite s (.STORE (imm,src,dst,1)) = some (addr,1) := by
      simp [ScalarWrite,based,addr]
    have grant : Writable initial addr := by simpa using grants.write addr 1 seen 0 (by decide)
    have patched := fun peer byte (outside : PeerOutside p initial base peer) =>
      store_byte_patch (byte := byte) entry frame.stable outside based loaded grant effect
    have h := mapped_store_byte src dst imm (entry.platform.writeByte s frame.stable addr grant) based loaded rfl
    rw [(EStateM.Result.ok.inj (effect.symm.trans h)).2] at patched ⊢
    exact ⟨frame.patchByte entry grant _,patched,fun _ _ _ => rfl⟩

theorem scalar_result {p : Placement} {initial s t : Machine} {base pc next : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) (op : instruction)
    (supported : ScalarSupported op) (grants : ScalarGrants p initial s base pc op)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (effect : (executeScalar op).run s = .ok (.Retire_Success ()) t) :
    ScalarResult p initial s t base op := by
  cases op <;> try exact (show False from supported).elim
  case ITYPE args =>
    rcases args with ⟨imm,src,dst,op⟩
    cases op <;> try exact (show False from supported).elim
    exact scalar_addi_result frame imm src dst supported effect
  case RTYPE args =>
    rcases args with ⟨b,a,dst,op⟩
    have h : op = .ADD ∨ op = .OR := by cases op <;> first | exact .inl rfl | exact .inr rfl | exact (show False from supported.2).elim
    exact scalar_rtype_result frame a b dst op supported.1 h effect
  case MUL args =>
    rcases args with ⟨b,a,dst,op⟩
    exact scalar_mul_result frame a b dst op supported effect
  case UTYPE args =>
    rcases args with ⟨imm,dst,op⟩
    cases op <;> try exact (show False from supported).elim
    exact scalar_auipc_result frame imm dst supported atPC effect
  case JAL args =>
    rcases args with ⟨imm,dst⟩
    exact scalar_jal_result entry frame imm dst supported atPC atNext grants.jumpAligned effect
  case BTYPE args =>
    rcases args with ⟨imm,b,a,op⟩
    exact scalar_branch_result entry frame imm a b op atPC grants.jumpAligned effect
  case JALR args =>
    rcases args with ⟨imm,src,dst⟩
    exact scalar_jalr_result entry frame imm src dst supported atNext effect
  case LOAD args =>
    rcases args with ⟨imm,src,dst,sign,width⟩
    exact scalar_load_result entry frame imm src dst sign width supported.1 supported.2 grants effect
  case STORE args =>
    rcases args with ⟨imm,src,dst,width⟩
    exact scalar_store_result entry frame imm src dst width supported grants effect

end Discv5.SetEndpoint.RISCV64
