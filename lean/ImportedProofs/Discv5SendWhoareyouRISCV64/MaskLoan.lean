import ImportedProofs.Discv5SendWhoareyouRISCV64.CarryFinish

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer argScratch)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.LogDistance.RISCV64 (link)

open Crypto.ARM64.Imported (read8_write64_outside_ne read8_of_cell)
open Crypto.Keccak256 (byteLength)

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64 Fragment.run

open Crypto.AES128CTR.RISCV64
open Crypto.ChaCha20 (atByte)

structure MaskImage (base : Addr) (s : CPU) (layout : TranslatedMemory) : Prop where
  aligned : base.toNat % 2 = 0
  code : CtrCodeLoaded base s.mem
  executable : CodeExecutable base s
  literals : CtrLiteralsLoaded base s.mem
  fetches : CtrUserFetchGrants base s
  constants : (constantRegion base).Valid
  literalAlignment : (constantRegion base).base.toNat % 8 = 2
  read : ∀ a, (constantRegion base).Contains a → s.mem.canRead a 1 = true
  text : ∀ a, codeBytes base a ∨ (constantRegion base).Contains a →
    layout.observed a ∧ ¬(privateStack s).Contains a ∧ ¬(scratch s).Contains a

structure DataAccess (s : CPU) : Prop where
  recordAlign : (s.reg 11#5).toNat % 8 = 0
  recordCtx : (challengeSlot s).Disjoint (scratch s)
  scratchRead : ∀ a, (scratch s).Contains a → s.mem.canRead a 1 = true
  scratchWrite : ∀ a, (scratch s).Contains a → s.mem.canWrite a 1 = true
  recordRead : ∀ a, (challengeSlot s).Contains a → s.mem.canRead a 1 = true
  stackRead : ∀ a, (privateStack s).Contains a → s.mem.canRead a 1 = true
  stackWrite : ∀ a, (privateStack s).Contains a → s.mem.canWrite a 1 = true

variable {binary : Binary} {base : Addr} {s t : CPU} {layout : TranslatedMemory}
    {actual : Nat} {p : Placement} {challenge : Challenge}

theorem MaskImage.carry {target : Addr} {u : CPU}
    (image : MaskImage target s layout) (pre : Carried s t layout)
    (stack : (privateStack s).Valid) (rights : SamePermission s t)
    (mem : u.mem = t.mem) :
    CtrCodeLoaded target u.mem ∧ CodeExecutable target u ∧
      CtrLiteralsLoaded target u.mem ∧ CtrUserFetchGrants target u := by
  have same (a : Addr) (hit : codeBytes target a ∨ (constantRegion target).Contains a) :
      u.mem.read8 a = s.mem.read8 a := by
    obtain ⟨obs, low, ctx⟩ := image.text a hit
    rw [mem]
    exact pre.original stack obs low (.inl ctx)
  have perm : SamePermission s u := fun a => by rw [mem]; exact rights a
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro r i hit
    exact (congrArg UInt8.ofBitVec (same _ (.inl ⟨r, i, by omega, rfl⟩))).trans
      (image.code.bytes r i hit)
  · intro r i hit
    simp only [← perm _]
    exact image.code.readOnly r i hit
  · intro r
    refine ⟨(image.executable r).align, ?_⟩
    rw [ctr_same_exec perm]
    exact (image.executable r).executable
  · intro i
    have fit : (⟨(constantRegion target).base, 30⟩ : Region).Valid := image.constants
    have hit : (constantRegion target).Contains (literalAddress target i) := region_byte fit i.isLt
    exact (same _ (.inr hit)).trans (image.literals.bytes i)
  · intro i
    rw [← perm]
    exact image.literals.immutable i
  · intro r
    rw [ctr_same_exec perm]
    exact image.fetches r

theorem mask_loan (space : QueueSpace binary base s layout p actual)
    (data : DataAccess s) (image : MaskImage (Callee.ctr.target binary base) s layout)
    (aligned : base.toNat % 4 = 0)
    (pre : Carried s t layout) (rights : SamePermission s t) (eager : KeepsEager s.mem t.mem)
    (ready : HeaderReady s t challenge) :
    MaskNativeLoan (Callee.ctr.target binary base)
      (Callee.ctr.enter binary base (Fragment.mask.run t)) layout.observed := by
  let cpu := Callee.ctr.enter binary base (Fragment.mask.run t)
  have mem : cpu.mem = t.mem := (mask_arguments t).2.2.2.2.2
  have perm : SamePermission s cpu := fun a => by rw [mem]; exact rights a
  have read (a : Addr) (ok : s.mem.canRead a 1 = true) : cpu.mem.canRead a 1 = true := by
    rw [mem]
    exact carry_read rights _ _ (fun i _ => eager _) ok
  have write (a : Addr) (ok : s.mem.canWrite a 1 = true) : cpu.mem.canWrite a 1 = true :=
    (carry_write perm _ _).trans ok
  obtain ⟨_, key, iv, input, output, _⟩ := mask_arguments t
  have keep (r : Reg) (ne : r ≠ 1#5) := Callee.ctr.non_link_reg binary base (Fragment.mask.run t) r ne
  have sp : cpu.reg 2#5 = s.reg 2#5 - 112#64 :=
    (keep 2 (by decide)).trans ((mask_keeps (by decide) (by decide) (by decide) (by decide)).trans pre.sp)
  have inputArg : cpu.reg 12#5 = (headerListRegion s).base :=
    (keep 12 (by decide)).trans (input.trans ready.work)
  have counter : cpu.reg 11#5 = s.reg 11#5 + 72#64 := by
    exact (keep 11 (by decide)).trans (iv.trans (by rw [ready.record]))
  have offset : cpu.mem.read64 (cpu.reg 12#5 + 8#64) = 24#64 := by
    rw [mem, inputArg]
    exact ready.offset
  have encoding : MaskEncoding cpu challenge := Callee.mask_encoding binary base ready.encoding
  obtain ⟨code, exec, literals, fetch⟩ := image.carry pre space.validStack rights mem
  refine ⟨?_, image.aligned, ?_, code, exec, literals,
    fun a hit => (image.text a (.inl hit)).1, fetch⟩
  · exact mask_geometry encoding sp ((keep 13 (by decide)).trans (output.trans ready.destination))
      inputArg ((keep 10 (by decide)).trans (key.trans ready.record)) counter offset
      space.lower space.align space.ctxAlign data.recordAlign space.ctx space.record space.validStack
      space.stackCtx space.stackRecord data.recordCtx image.constants
      (fun a stack lit => (image.text a (.inr lit)).2.1 stack)
      image.literalAlignment (fun a ctx lit => (image.text a (.inr lit)).2.2 ctx)
      (fun a hit => read a (image.read a hit)) (fun a hit => read a (data.scratchRead a hit))
      (fun a hit => write a (data.scratchWrite a hit)) (fun a hit => read a (data.recordRead a hit))
      (fun a hit => read a (data.stackRead a hit)) (fun a hit => write a (data.stackWrite a hit))
  · rw [(ctr_resumes binary base (Fragment.mask.run t)).2, Callee.resume, BitVec.toNat_add,
      show (BitVec.ofNat 64 (Callee.ctr.site + 4)).toNat = 116 from rfl]
    omega

end Discv5.SendWhoareyou.RISCV64
