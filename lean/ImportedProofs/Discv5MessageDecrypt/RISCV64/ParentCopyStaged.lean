import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentCopyReady

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference (AES128Key ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission ScheduledCopyPath)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure CopyStaged (linked : LinkedImage) (initial g cpu : CPU) (packet : ByteList) (header : Header) : Prop where
  pc : cpu.pc = wrappedAddress linked + 106#64
  sp : cpu.reg 2#5 = privateStack initial
  hdr : cpu.reg 9#5 = initial.reg 10#5
  key : cpu.reg 18#5 = initial.reg 11#5
  outPtr : cpu.reg 20#5 = initial.reg 13#5
  reserved : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → cpu.reg r = g.reg r
  sealed : EncodedByteList cpu.mem (sealedBuffer initial).base (sealedList packet.bytes header)
  frame : ∀ p, ¬(wrapperStack initial).Contains p → cpu.mem.read8 p = initial.mem.read8 p
  saves : ∀ p, (saveBuffer initial).Contains p → cpu.mem.read8 p = (saveMemory initial).read8 p
  rights : SamePermission initial cpu
  eager : ∀ p, cpu.mem.isLazyFree p = false
  loaded : WrapperLoaded linked (wrappedAddress linked) cpu.mem
  executable : cpu.mem.canExec (wrappedAddress linked) extent = true

private theorem copy_entry_regs {linked : LinkedImage} {args : CPU} :
    (copyEntered linked args).reg 10#5 = args.reg 10#5 ∧
    (copyEntered linked args).reg 11#5 = args.reg 11#5 ∧
    (copyEntered linked args).reg 12#5 = args.reg 12#5 ∧
    (copyEntered linked args).reg 1#5 = resumePC linked .copy := by
  refine ⟨entered_preserves_register _ _ _ _ (by decide),
    entered_preserves_register _ _ _ _ (by decide), entered_preserves_register _ _ _ _ (by decide), ?_⟩
  change (args.put 1#5 (resumePC linked .copy)).reg 1#5 = _
  simp

theorem after_linked_copy {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {s t g args out : CPU} {m final : RegisterMachine} {packet : ByteList} {header : Header} {key : AES128Key}
    {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (gate : ParentGate linked s t g packet header) (prepared : CopyReady linked s g args packet header)
    (copy : CopyResult linked layout ordinary (copyEntered linked args) out m final) :
    CopyStaged linked s g (restoreRights s out) packet header ∧
      VirtualState layout final (restoreRights s out) := by
  let entered := copyEntered linked args
  let cpu := restoreRights s out
  obtain ⟨dst, src, len, link⟩ := copy_entry_regs (linked := linked) (args := args)
  have dst' : entered.reg 10 = (sealedBuffer s).base + 24#64 := dst.trans prepared.destination
  have n : (entered.reg 12).toNat = (sealed packet.bytes header).size := by
    change (entered.reg 12#5).toNat = _
    rw [len]
    exact prepared.length
  have spilled (i : Nat) (hit : i < (entered.reg 12).toNat) :
      (sealedBuffer s).Contains (entered.reg 10 + BitVec.ofNat 64 i) := by
    obtain ⟨_, _, decoded⟩ := entry.matched
    have max := decoded.sealed_size.2
    rw [dst', BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (sealed_buffer_valid entry) _ (by rw [n] at hit; change 24 + i < 1304; omega)
  have unmodified (p : Addr) (outside : ¬(sealedBuffer s).Contains p) : cpu.mem.read8 p = args.mem.read8 p :=
    copy.outside p (fun i within same => outside (same.symm ▸ spilled i within))
  have frame (p : Addr) (off : ¬(wrapperStack s).Contains p) : cpu.mem.read8 p = s.mem.read8 p :=
    (unmodified p (fun hit => off (sealed_inside_stack entry p hit))).trans (prepared.outerFrame p off)
  have copiedEquiv : EncodedByteList out.mem (g.reg 2#5 + 112#64) (sealedList packet.bytes header) := by
    apply copied_sealed_header entry.matched (linked := linked) (inp := entered) (guard := g)
    · exact dst'.trans (by rw [(stack_geometry s).2.1, gate.sp])
    · exact n
    · exact gate.count
    · exact prepared.mem
    · exact copy
    · change ∀ i : Fin (sealed packet.bytes header).size,
        args.mem.read8 (entered.reg 11#5 + BitVec.ofNat 64 i.val) = _
      rw [src]
      exact prepared.payload
  have sealed : EncodedByteList cpu.mem (sealedBuffer s).base (sealedList packet.bytes header) := by
    rw [(stack_geometry s).2.1, ← gate.sp]
    exact ⟨copiedEquiv.size, copiedEquiv.offset, copiedEquiv.count, copiedEquiv.bytes⟩
  have projection (r : Reg) (hit : r ∈ copyPreserved) (notLink : r ≠ 1) : cpu.reg r = args.reg r :=
    (copy.logicalRegister r hit).trans (entered_preserves_register _ _ _ r notLink)
  have perm := restore_permission s out
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, sealed, frame, ?_, perm, restore_lazy s out, ?_, ?_⟩,
    restored_view copy.cpu⟩
  · change out.pc = _
    rw [copy.returnPC]
    exact link.trans (by cases linked <;> rfl)
  · exact (projection 2#5 (by decide) (by decide)).trans prepared.stack
  · exact (projection 9#5 (by decide) (by decide)).trans prepared.hdr
  · exact (projection 18#5 (by decide) (by decide)).trans prepared.key
  · exact (projection 20#5 (by decide) (by decide)).trans prepared.out
  · intro r hit
    have ok : r ∈ copyPreserved := by rcases hit with rfl | rfl <;> decide
    have neq : r ≠ 1 := by rcases hit with rfl | rfl <;> decide
    exact (projection r ok neq).trans (prepared.platform r hit)
  · intro p hp
    exact (unmodified p (fun hit => sealed_separate_saves entry p ⟨hp, hit⟩)).trans (prepared.saveFrame p hp)
  · intro i fit
    have inside := caller_region_contains_offset (wrapperCode linked) (wrapper_fits linked) i
      (by change i < extent; rw [image_extent] at fit; exact fit)
    exact (frame _ (fun hit => entry.exclusive _ (.inl hit) (.inr (.inr (.inr (.inl inside)))))).trans
      (entry.loaded i fit)
  · exact (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perm (·.x) _ _).symm.trans entry.executable

#print axioms after_linked_copy
end Discv5.MessageDecrypt.RISCV64
