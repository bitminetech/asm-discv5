import ImportedProofs.Discv5MessageDecrypt.X86_64.PrepareOpen

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.AES128GCMAD.X86_64 (callScope childAuthority Invocation imageRegion aesBase)
open Crypto.AES128CTR.X86_64 (literalRegion)
open Crypto.AES128GCMAE.X86_64 (ReadRegion WriteRegion wrapperPC wrapperOutputCapacity)
open Crypto.Keccak256 (byteLength)

def nested (s : Cpu) : Region := regionSlice (wrapperStack s) 0 1536

private theorem child_read {a : Authority} {scope : BorrowScope} {r : Region}
    (rights : ReadRegion a r) (held : ∀ p, r.Contains p → scope.protected p) :
    ReadRegion (childAuthority a scope) r :=
  ⟨rights.valid, fun p hit => ⟨(rights.read p hit).1, (rights.read p hit).2, held p hit⟩⟩

private theorem child_write {a : Authority} {scope : BorrowScope} {r : Region}
    (rights : WriteRegion a r) (held : ∀ p, r.Contains p → scope.exclusive p) :
    WriteRegion (childAuthority a scope) r :=
  ⟨child_read rights.toReadRegion (fun p hit => Or.inr (held p hit)),
    fun p hit => ⟨(rights.write p hit).1, (rights.write p hit).2, held p hit⟩⟩

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

theorem open_entry {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s cpu : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {events : List Event} (run : LinkedReplay (fullFamily base copy gcm wc wg) a s events cpu)
    (ready : OpenPrepared s cpu base gcm packet header) :
    ∃ entry : OpenEntry gcm cpu packet.bytes header key capacity,
      entry.invocation.authority = childAuthority a entry.invocation.scope := by
  let iv := regionSlice (headerBuffer s) 16 12
  let aad := regionSlice (headerBuffer s) 528 536
  let extent := 1304
  let scope := callScope gcm cpu extent 536 capacity
  have keyEq : Crypto.AES128GCMAE.X86_64.keyBuffer cpu = keyBuffer s := by
    unfold Crypto.AES128GCMAE.X86_64.keyBuffer keyBuffer
    rw [show cpu.regs.get .rdi = s.regs.rsi from ready.keyArg]
  have ivEq : Crypto.AES128GCMAE.X86_64.ivBuffer cpu = iv := by
    unfold Crypto.AES128GCMAE.X86_64.ivBuffer iv regionSlice headerBuffer
    rw [show cpu.regs.get .rsi = s.regs.rdi + 16#64 from ready.nonceArg]
  have inputEq : Crypto.AES128GCMAE.X86_64.inputBuffer cpu extent = sealedBuffer s := by
    unfold Crypto.AES128GCMAE.X86_64.inputBuffer sealedBuffer
    rw [show cpu.regs.get .rdx = privateStack s from ready.sealedArg, private_stack_offset]
    rfl
  have aadEq : Crypto.AES128GCMAE.X86_64.aadBuffer cpu 536 = aad := by
    unfold Crypto.AES128GCMAE.X86_64.aadBuffer aad regionSlice headerBuffer
    rw [show cpu.regs.get .rcx = s.regs.rdi + 528#64 from ready.aadArg]
  have outEq : Crypto.AES128GCMAE.X86_64.outputBuffer cpu capacity = messageBuffer s capacity := by
    unfold Crypto.AES128GCMAE.X86_64.outputBuffer messageBuffer
    rw [show cpu.regs.get .r8 = s.regs.rcx from ready.outputArg]
  have returnEq : Crypto.AES128GCMAE.X86_64.returnSlot cpu = childReturn s := by
    unfold Crypto.AES128GCMAE.X86_64.returnSlot childReturn
    rw [ready.stack]
    rfl
  have stackEq : Crypto.AES128GCMAE.X86_64.callStack cpu = nested s := by
    unfold Crypto.AES128GCMAE.X86_64.callStack nested
    rw [ready.stack]
    change (⟨(wrapperStack s).base + 1536#64 - 1536#64, 1536⟩ : Region) =
      ⟨(wrapperStack s).base + 0#64, 1536⟩
    rw [BitVec.add_sub_cancel, BitVec.add_zero]
  have shared (p : Val) : scope.shared p ↔
      (keyBuffer s).Contains p ∨ iv.Contains p ∨ (sealedBuffer s).Contains p ∨ aad.Contains p ∨
      (childReturn s).Contains p ∨ (literalRegion (aesBase gcm)).Contains p ∨
        ∃ image, (imageRegion gcm image).Contains p := by
    dsimp only [scope, callScope]
    rw [keyEq, ivEq, inputEq, aadEq, returnEq]
  have own (p : Val) : scope.exclusive p ↔ (nested s).Contains p ∨ (messageBuffer s capacity).Contains p := by
    dsimp only [scope, callScope]
    rw [stackEq, outEq]
  have insideStack (off n : Nat) (fit : off + n ≤ 2912) (p : Val)
      (inside : (regionSlice (wrapperStack s) off n).Contains p) : (wrapperStack s).Contains p :=
    regionSlice_inside _ _ _ h.stackAccess.valid fit p inside
  have insideHeader (off n : Nat) (fit : off + n ≤ 1064) (p : Val)
      (inside : (regionSlice (headerBuffer s) off n).Contains p) : (headerBuffer s).Contains p :=
    regionSlice_inside _ _ _ h.headerAccess.valid fit p inside
  have ivIn p (hit : iv.Contains p) := insideHeader 16 12 (by decide) p hit
  have aadIn p (hit : aad.Contains p) := insideHeader 528 536 (by decide) p hit
  have nestedIn p (hit : (nested s).Contains p) := insideStack 0 1536 (by decide) p hit
  have retIn p (hit : (childReturn s).Contains p) := insideStack 1536 8 (by decide) p hit
  have sealedIn p (hit : (sealedBuffer s).Contains p) := insideStack 1544 1304 (by decide) p hit
  have separate : ∀ p, scope.exclusive p → ¬scope.shared p := by
    intro p owns sh
    have parentOwn : (parentScope base copy gcm s packet capacity).exclusive p :=
      ((own p).mp owns).elim (fun q => Or.inl (nestedIn p q)) Or.inr
    have reject := h.exclusive p parentOwn
    rcases (shared p).mp sh with keyHit | ivHit | inputHit | aadHit | retHit | litHit | imageHit
    · exact reject (Or.inr (Or.inl keyHit))
    · exact reject (Or.inl (ivIn p ivHit))
    · rcases (own p).mp owns with stk | out
      · exact regionSlices_disjoint (wrapperStack s) 0 1536 1544 1304 h.stackAccess.valid
          (show 1536 ≤ 1544 by decide) (show 2848 ≤ 2912 by decide) p ⟨stk, inputHit⟩
      · exact h.stackMessage p ⟨sealedIn p inputHit, out⟩
    · exact reject (Or.inl (aadIn p aadHit))
    · rcases (own p).mp owns with stk | out
      · exact regionSlices_disjoint (wrapperStack s) 0 1536 1536 8 h.stackAccess.valid
          (show 1536 ≤ 1536 by decide) (show 1544 ≤ 2912 by decide) p ⟨stk, retHit⟩
      · exact h.stackMessage p ⟨retIn p retHit, out⟩
    · exact reject (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl litHit)))))))
    · exact reject (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr imageHit)))))))
  have stackAvailable : 1536 ≤ (cpu.regs.get .rsp).toNat := by
    rw [ready.stack]
    change 1536 ≤ (s.regs.rsp - 2912#64 + 1536#64).toNat
    have bound := frame_base_end s.regs.rsp 1376 (Nat.le_trans (by decide) h.stackAvailable)
    rw [show s.regs.rsp - 2912#64 + 1536#64 = s.regs.rsp - 1376#64 by bv_omega]
    have room := h.stackAvailable
    omega
  have stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8 := by
    rw [ready.stack]
    change (s.regs.rsp - 2912#64 + 1536#64).toNat % 16 = 8
    rw [show s.regs.rsp - 2912#64 + 1536#64 = s.regs.rsp - 1376#64 by bv_omega]
    have bound := frame_base_end s.regs.rsp 1376 (Nat.le_trans (by decide) h.stackAvailable)
    have align := h.stackAligned
    omega
  have capacityExact : (wrapperOutputCapacity cpu).toNat = capacity := by
    have same : cpu.mem.readSize .q s.regs.rcx = s.mem.readSize .q s.regs.rcx := by
      have perms := h.messageAccess.valid
      have result := span_read64 (m := cpu.mem) (n := s.mem) (r := messageBuffer s capacity) (off := 0)
        h.readableSizeField perms
      have agree : ∀ p, (messageBuffer s capacity).Contains p → cpu.mem.read p = s.mem.read p := by
        intro p inside
        have noStack : ¬(wrapperStack s).Contains p := fun hit => h.stackMessage p ⟨hit, inside⟩
        exact (ready.frame p (fun hit => noStack (insideStack 1536 1312 (by decide) p hit))).trans
          (pushSaves_outside h.stackAccess.valid (fun hit => noStack (insideStack 2864 48 (by decide) p hit)))
      simpa only [messageBuffer, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using result agree
    unfold wrapperOutputCapacity
    rw [show cpu.regs.get .r8 = s.regs.rcx from ready.outputArg, same]
    exact h.capacityField
  let authority := childAuthority a scope
  have literalShared p (hit : (literalRegion (aesBase gcm)).Contains p) : scope.shared p :=
    (shared p).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))
  have aadAccess : ReadRegion a aad := read_slice h.headerAccess 528 536 (show 1064 ≤ 1064 by decide)
  let inv : Invocation gcm := {
    cpu := cpu
    authority := authority
    inputExtent := extent
    aadExtent := 536
    outputExtent := capacity
    key := key
    iv := header.nonce
    sealed := sealedList packet.bytes header
    associated := associatedList header
    pc := by simpa [wrapperPC] using ready.pc
    live := ready.live
    direction := ready.direction
    link := by
      rw [ready.link]
      exact (h.codeRights.code 132 (by rw [chunks_length]; decide)).1
    images := fun image => run.keeps_code (h.gcmRights image) (h.gcmLoaded image)
    imagesAllowed := fun image => ⟨fun off fit => by
      have right := (h.gcmRights image).code off fit
      exact ⟨right.1, right.2,
        Or.inl ((shared _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨image, contains_at (h.gcmValid image) off fit⟩)))))))⟩,
      fun p exec writes => (h.gcmRights image).separate p exec.1 writes.1⟩
    imageValid := h.gcmValid
    aesSpan := h.aesSpan
    literalsLoaded := fun i =>
      (run.keeps_unwritable _ (h.aesLiteralRights.immutable _
        (contains_at h.aesLiteralRights.valid i.val i.isLt))).trans (h.aesLiterals i)
    literalsAllowed := ⟨h.aesLiteralRights.valid,
      fun p hit => ⟨(h.aesLiteralRights.read p hit).1, (h.aesLiteralRights.read p hit).2,
        Or.inl (literalShared p hit)⟩, fun p hit w => h.aesLiteralRights.immutable p hit w.1⟩
    inputLayout := h.matching.layouts.2
    aadLayout := h.matching.layouts.1
    inputSize := Nat.le_refl _
    aadSize := Nat.le_refl _
    inputEncoding := by
      rw [inputEq, show (sealedBuffer s).base = privateStack s from (private_stack_offset s).symm]
      exact ready.encoded
    aadEncoding := by
      rw [aadEq]
      apply h.aadEncoding.preserved h.matching.layouts.1 (Nat.le_refl 536) aadAccess.valid
      intro p hit
      show some (none, cpu.mem.read p) = some (none, s.mem.read p)
      exact congrArg (fun x => some (none, x)) (run.keeps_unwritable p (h.header_readonly (aadIn p hit)))
    keyEncoding := fun i => by
      rw [keyEq]
      exact (run.keeps_unwritable _ (h.shared_readonly (Or.inr (Or.inl
        (contains_at h.keyAccess.valid i.val i.isLt))))).trans (h.keyEncoding i)
    ivEncoding := fun i => by
      rw [ivEq]
      exact (run.keeps_unwritable _ (h.header_readonly (ivIn _
        (contains_at (read_slice h.headerAccess 16 12 (show 28 ≤ 1064 by decide)).valid i.val i.isLt)))).trans
        (h.nonceEncoding i)
    keyAccess := by
      rw [keyEq]
      exact child_read h.keyAccess (fun p hit => Or.inl ((shared p).mpr (Or.inl hit)))
    ivAccess := by
      rw [ivEq]
      exact child_read (read_slice h.headerAccess 16 12 (show 28 ≤ 1064 by decide))
        (fun p hit => Or.inl ((shared p).mpr (Or.inr (Or.inl hit))))
    inputAccess := by
      rw [inputEq]
      exact child_read (read_slice h.stackAccess.toReadRegion 1544 1304 (show 2848 ≤ 2912 by decide))
        (fun p hit => Or.inl ((shared p).mpr (Or.inr (Or.inr (Or.inl hit)))))
    aadAccess := by
      rw [aadEq]
      exact child_read aadAccess (fun p hit => Or.inl ((shared p).mpr (Or.inr (Or.inr (Or.inr (Or.inl hit))))))
    returnAccess := by
      rw [returnEq]
      exact child_read (read_slice h.stackAccess.toReadRegion 1536 8 (show 1544 ≤ 2912 by decide))
        (fun p hit => Or.inl ((shared p).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hit)))))))
    outputAccess := by
      rw [outEq]
      exact child_write h.messageAccess (fun p hit => (own p).mpr (Or.inr hit))
    stackAccess := by
      rw [stackEq]
      exact child_write (write_slice h.stackAccess 0 1536 (show 1536 ≤ 2912 by decide))
        (fun p hit => (own p).mpr (Or.inl hit))
    headers := h.readableSizeField
    capacity := capacityExact.le
    stackAvailable := stackAvailable
    stackOutput := by
      rw [stackEq, outEq]
      exact fun p ⟨n, out⟩ => h.stackMessage p ⟨nestedIn p n, out⟩
    separate := separate
    permissions := ⟨fun _ a => a.2, fun _ a => a.2, fun _ a => a.2⟩
    stackAligned := stackAligned }
  exact ⟨⟨inv, rfl, rfl, rfl, rfl, rfl, rfl, capacityExact⟩, rfl⟩

end Discv5.MessageDecrypt.X86_64
