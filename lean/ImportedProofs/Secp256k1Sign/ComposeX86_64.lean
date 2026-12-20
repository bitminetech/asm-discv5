import ImportedProofs.Secp256k1Sign.PreimageX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect copySetup copy_setup_effect read8_to_octets)


open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (Environment byteView)
open AES128GHASH.RV64 (octets)
open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (destination)

private theorem outside_region (base p : Val) (count : Nat)
    (separate : ∀ i < count, p ≠ base + BitVec.ofNat 64 i) : ¬(Region.mk base count).Contains p := by
  rintro ⟨low, high⟩
  let offset := p.toNat - base.toNat
  have inside : offset < count := by change base.toNat ≤ p.toNat at low; change p.toNat < base.toNat + count at high
                                     dsimp only [offset]; omega
  have offsetValue : (p - base).toNat = offset := BitVec.toNat_sub_of_le low
  apply separate offset inside
  rw [← offsetValue, BitVec.ofNat_toNat]
  change p = base + (p - base)
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

private theorem narrow_copy_frame {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {part : Piece} {tick next : Nat} {s out : Cpu} {window sp : Val} {count : Nat}
    (run : CopyStage env base layout authority part tick next s out)
    (dest : (execute part.setup s).regs.rdi = window)
    (size : (execute part.setup s).regs.rdx.toNat = count)
    (stack : (execute part.setup s).regs.rsp = sp) :
    ∀ p, outer.protected p → (∀ i < count, p ≠ window + BitVec.ofNat 64 i) →
      (∀ i < 8, p ≠ sp - 8#64 + BitVec.ofNat 64 i) → out.mem.read p = (execute part.setup s).mem.read p := by
  intro p held offWindow offLink
  apply run.frame p held
  · change ¬(Region.mk (execute part.setup s).regs.rdi (execute part.setup s).regs.rdx.toNat).Contains p
    rw [dest, size]
    exact outside_region window p count offWindow
  · rw [stack]
    exact offLink

structure CopyFrames (observe : Val → Prop) (initial domain challenge ephemeral destination : Cpu) : Prop where
  first : let b := initial.regs.get .rsp - 248#64
    ∀ p, observe p → (∀ i < 27, p ≠ b + BitVec.ofNat 64 i) →
      (∀ i < 8, p ≠ b - 8#64 + BitVec.ofNat 64 i) → domain.mem.read p = (execute entry initial).mem.read p
  second : let b := initial.regs.get .rsp - 248#64
    ∀ p, observe p → (∀ i < 63, p ≠ b + 27#64 + BitVec.ofNat 64 i) →
      (∀ i < 8, p ≠ b - 8#64 + BitVec.ofNat 64 i) → challenge.mem.read p = domain.mem.read p
  third : let b := initial.regs.get .rsp - 248#64
    ∀ p, observe p → (∀ i < 33, p ≠ b + 90#64 + BitVec.ofNat 64 i) →
      (∀ i < 8, p ≠ b - 8#64 + BitVec.ofNat 64 i) → ephemeral.mem.read p = challenge.mem.read p
  fourth : let b := initial.regs.get .rsp - 248#64
    ∀ p, observe p → (∀ i < 32, p ≠ b + 123#64 + BitVec.ofNat 64 i) →
      (∀ i < 8, p ≠ b - 8#64 + BitVec.ofNat 64 i) → destination.mem.read p = ephemeral.mem.read p

theorem copy_window_frames {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {initial domain challenge ephemeral destination : Cpu} {t td tc te tf : Nat}
    (live : initial.ms = none)
    (first : CopyStage env base layout authority .domain t td initial domain)
    (second : CopyStage env base layout authority .challenge td tc domain challenge)
    (third : CopyStage env base layout authority .ephemeral tc te challenge ephemeral)
    (fourth : CopyStage env base layout authority .destination te tf ephemeral destination) :
    CopyFrames outer.protected initial domain challenge ephemeral destination := by
  have copies : CopySequence base initial domain challenge ephemeral destination :=
    ⟨first.result, second.result, third.result, fourth.result⟩
  obtain ⟨secondDst, _, secondSize, thirdDst, _, thirdSize, fourthDst, _, fourthSize, _, _, _⟩ := copies.arguments live
  have entered := entry_effect initial live
  have secondPrep := copy_setup_effect .challenge domain first.result.live
  have thirdPrep := copy_setup_effect .ephemeral challenge second.result.live
  have fourthPrep := copy_setup_effect .destination ephemeral third.result.live
  have secondSP := (secondPrep.retained .rsp (by decide) (by decide) (by decide)).trans
    (first.result.stack.trans entered.stack)
  have thirdSP := (thirdPrep.retained .rsp (by decide) (by decide) (by decide)).trans (second.result.stack.trans secondSP)
  have fourthSP := (fourthPrep.retained .rsp (by decide) (by decide) (by decide)).trans (third.result.stack.trans thirdSP)
  refine ⟨narrow_copy_frame first entered.payload ?_ entered.stack, ?_, ?_, ?_⟩
  · exact congrArg BitVec.toNat entered.count
  · dsimp only
    intro p held data link
    exact (narrow_copy_frame second secondDst (congrArg BitVec.toNat secondSize) secondSP p held data link).trans
      (congrArg (fun m : Mem => m.read p) secondPrep.memory)
  · dsimp only
    intro p held data link
    exact (narrow_copy_frame third thirdDst (congrArg BitVec.toNat thirdSize) thirdSP p held data link).trans
      (congrArg (fun m : Mem => m.read p) thirdPrep.memory)
  · dsimp only
    intro p held data link
    exact (narrow_copy_frame fourth fourthDst (congrArg BitVec.toNat fourthSize) fourthSP p held data link).trans
      (congrArg (fun m : Mem => m.read p) fourthPrep.memory)

theorem CopyFrames.retained {observe : Val → Prop} {initial domain challenge ephemeral destination : Cpu}
    (copies : CopyFrames observe initial domain challenge ephemeral destination)
    (p : Val) (held : observe p)
    (offPayload : ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ i < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i) :
    domain.mem.read p = (execute entry initial).mem.read p ∧
    challenge.mem.read p = (execute entry initial).mem.read p ∧
    ephemeral.mem.read p = (execute entry initial).mem.read p ∧
      destination.mem.read p = (execute entry initial).mem.read p := by
  let b := initial.regs.get .rsp - 248#64
  have window (start count : Nat) (fit : start + count ≤ 155) :
      ∀ i < count, p ≠ b + BitVec.ofNat 64 start + BitVec.ofNat 64 i := by
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offPayload (start + i) (by omega)
  have first := copies.first p held (fun i within => offPayload i (by omega)) offLink
  have second := (copies.second p held (window 27 63 (by decide)) offLink).trans first
  have third := (copies.third p held (window 90 33 (by decide)) offLink).trans second
  have fourth := (copies.fourth p held (window 123 32 (by decide)) offLink).trans third
  exact ⟨first, second, third, fourth⟩

theorem CopyFrames.original {observe : Val → Prop} {initial domain challenge ephemeral destination : Cpu}
    (copies : CopyFrames observe initial domain challenge ephemeral destination)
    (live : initial.ms = none)
    (p : Val) (held : observe p)
    (offSaved : 48 ≤ (p - savedBase initial).toNat)
    (offPayload : ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ i < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i) :
    (execute entry initial).mem.read p = initial.mem.read p ∧ domain.mem.read p = initial.mem.read p ∧
    challenge.mem.read p = initial.mem.read p ∧ ephemeral.mem.read p = initial.mem.read p ∧
      destination.mem.read p = initial.mem.read p := by
  have prep := entered_frame_keeps initial live p offSaved
  obtain ⟨first, second, third, fourth⟩ := copies.retained p held offPayload offLink
  exact ⟨prep, first.trans prep, second.trans prep, third.trans prep, fourth.trans prep⟩

def preimageAddress (s : Cpu) (a : Val) : Prop :=
  (∃ i < 27, a = s.rip - 0x1f8#64 + BitVec.ofNat 64 i) ∨
    (∃ i < 63, a = s.regs.get .rsi + BitVec.ofNat 64 i) ∨
    (∃ i < 33, a = s.regs.get .rdx + BitVec.ofNat 64 i) ∨
    (∃ i < 32, a = s.regs.get .rcx + BitVec.ofNat 64 i)

theorem copied_preimage {base : Val} {initial domain challenge ephemeral destination : Cpu} {observe : Val → Prop}
    (ran : CopySequence base initial domain challenge ephemeral destination) (linked : LinkLayout)
    (frames : CopyFrames observe initial domain challenge ephemeral destination) (live : initial.ms = none)
    (domainBytes : octets (byteView initial.mem) (initial.rip - 0x1f8#64) 27 =
      "discovery v5 identity proof".toUTF8.data.toList)
    (payloadVisible : ∀ i < 155, observe (initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i))
    (visible : ∀ a, preimageAddress initial a → observe a)
    (offSaved : ∀ a, preimageAddress initial a → 48 ≤ (a - savedBase initial).toNat)
    (offPayload : ∀ a, preimageAddress initial a →
      ∀ i < 155, a ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ a, preimageAddress initial a →
      ∀ i < 8, a ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i)
    (hashLinkApart : ∀ i < 155, ∀ j < 8,
      destination.regs.get .rsp + BitVec.ofNat 64 i ≠ destination.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) :
    let child := Edge.digest.enter linked base (execute digestSetup destination)
    (Discv5.Hash.X86_64.messageAt child 155).bytes = (inputs initial).preimage ∧ child.regs.get .rcx = 0 := by
  obtain ⟨domainOut, challengeOut, ephemeralOut, destinationOut⟩ :=
    copied_payload ran live payloadVisible frames.second frames.third frames.fourth
  have same (p : Val) (input : preimageAddress initial p) :=
    frames.original live p (visible p input) (offSaved p input) (offPayload p input) (offLink p input)
  have domainSame := read8_to_octets (fun i within => (same _ (.inl ⟨i, within, rfl⟩)).1)
  have challengeSame := read8_to_octets (fun i within => (same _ (.inr (.inl ⟨i, within, rfl⟩))).2.1)
  have ephemeralSame := read8_to_octets (fun i within => (same _ (.inr (.inr (.inl ⟨i, within, rfl⟩)))).2.2.1)
  have destinationSame := read8_to_octets (fun i within => (same _ (.inr (.inr (.inr ⟨i, within, rfl⟩)))).2.2.2.1)
  have digestStack := (ran.arguments live).2.2.2.2.2.2.2.2.2.1
  apply digest_call_preimage linked base destination (inputs initial) ran.destinationResult.live hashLinkApart
  · rw [digestStack]
    exact domainOut.trans (domainSame.trans domainBytes)
  · rw [digestStack, caller_challenge_bytes]
    exact challengeOut.trans challengeSame
  · rw [digestStack, caller_ephemeral_bytes]
    exact ephemeralOut.trans ephemeralSame
  · rw [digestStack, caller_destination_bytes]
    exact destinationOut.trans destinationSame


open Crypto.HMACSHA256.X86_64 (savedOffset)
open Crypto.X86_64 (savedReg)

theorem saved_through_copies {observe : Val → Prop} {initial domain challenge ephemeral destination : Cpu}
    (copies : CopyFrames observe initial domain challenge ephemeral destination)
    (live : initial.ms = none)
    (visible : ∀ i < 56, observe (savedBase initial + BitVec.ofNat 64 i)) :
    destination.mem.readSize .q (initial.regs.get .rsp) = initial.mem.readSize .q (initial.regs.get .rsp) ∧
      ∀ i : Fin 6, destination.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
        initial.regs.get (savedReg i) := by
  have kept (i : Nat) (fit : i < 56) :
      destination.mem.read (savedBase initial + BitVec.ofNat 64 i) =
        (execute entry initial).mem.read (savedBase initial + BitVec.ofNat 64 i) := by
    apply (copies.retained _ (visible i fit) ?_ ?_).2.2.2
    · intro j within equal
      unfold savedBase at equal
      bv_omega
    · intro j within equal
      unfold savedBase at equal
      bv_omega
  have word (offset : Nat) (within : offset + 8 ≤ 56) :
      destination.mem.readSize .q (savedBase initial + BitVec.ofNat 64 offset) =
        (execute entry initial).mem.readSize .q (savedBase initial + BitVec.ofNat 64 offset) := by
    apply Mem.readN_congr
    intro i fit
    change i < 8 at fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept (offset + i) (by omega)
  have link := word 48 (by decide)
  have address : savedBase initial + BitVec.ofNat 64 48 = initial.regs.get .rsp := by
    unfold savedBase
    bv_omega
  rw [address] at link
  refine ⟨link.trans (entered_return_slot initial live), ?_⟩
  intro i
  have within : ∀ j : Fin 6, savedOffset j + 8 ≤ 56 := by decide +kernel
  exact (word (savedOffset i) (within i)).trans (entered_saved_slots initial live i)


open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Hash.X86_64 (modeledABI writableStack digestOutput)
open Discv5.Imported

end Discv5.IDSign.X86_64
