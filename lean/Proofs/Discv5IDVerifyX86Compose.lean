import Proofs.Discv5IDVerifyX86CopiesRun
import Proofs.Discv5IDVerifyX86SavedMemory
import Proofs.Discv5IDVerifyX86HashInput
import Proofs.Discv5IDVerifyX86Inputs
import Proofs.Discv5IDVerifyX86VerifyInput

namespace Discv5.IDVerify.X86_64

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
  obtain ⟨secondDst, _, secondSize, thirdDst, _, thirdSize, fourthDst, _, fourthSize, _, _, _, _⟩ := copies.arguments live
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
  (∃ i < 27, a = s.rip - 0x2a8#64 + BitVec.ofNat 64 i) ∨
    (∃ i < 63, a = s.regs.get .rsi + BitVec.ofNat 64 i) ∨
    (∃ i < 33, a = s.regs.get .rdx + 160#64 + BitVec.ofNat 64 i) ∨
    (∃ i < 32, a = s.regs.get .rcx + BitVec.ofNat 64 i)

theorem copied_preimage {base : Val} {initial domain challenge ephemeral destination : Cpu} {observe : Val → Prop}
    (ran : CopySequence base initial domain challenge ephemeral destination) (linked : LinkLayout)
    (frames : CopyFrames observe initial domain challenge ephemeral destination) (live : initial.ms = none)
    (domainBytes : octets (byteView initial.mem) (initial.rip - 0x2a8#64) 27 =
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

def verifierAddress (s : Cpu) (a : Val) : Prop :=
  (∃ i < 33, a = s.regs.get .rdi + BitVec.ofNat 64 i) ∨
    (∃ i < 64, a = s.regs.get .rdx + 96#64 + BitVec.ofNat 64 i)

theorem verifier_after_hash {base : Val} {linked : LinkLayout} {initial domain challenge ephemeral before hashed : Cpu}
    {observe : Val → Prop}
    (copies : CopySequence base initial domain challenge ephemeral before)
    (frames : CopyFrames observe initial domain challenge ephemeral before)
    (live : initial.ms = none) (hashLive : hashed.ms = none)
    (hashABI : modeledABI (Edge.digest.enter linked base (execute digestSetup before)) hashed)
    (digest : memoryBytes32 (byteView hashed.mem) ((Edge.digest.enter linked base (execute digestSetup before)).regs.get .rdx) =
      (inputs initial).digest.map UInt8.toBitVec)
    (visible : ∀ a, verifierAddress initial a → observe a)
    (offSaved : ∀ a, verifierAddress initial a → 48 ≤ (a - savedBase initial).toNat)
    (offPayload : ∀ a, verifierAddress initial a →
      ∀ i < 155, a ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ a, verifierAddress initial a →
      ∀ i < 8, a ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i)
    (offHash : ∀ a, verifierAddress initial a →
      let child := Edge.digest.enter linked base (execute digestSetup before)
      ¬(writableStack child).Contains a ∧ ¬(digestOutput child).Contains a)
    (hashFrame : ∀ a, observe a →
      let child := Edge.digest.enter linked base (execute digestSetup before)
      ¬(writableStack child).Contains a → ¬(digestOutput child).Contains a →
        hashed.mem.read a = child.mem.read a)
    (digestLinkApart : ∀ i < 32, ∀ j < 8, hashed.regs.get .rsp + 160#64 + BitVec.ofNat 64 i ≠
      hashed.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) :
    let child := verifierCall linked base (execute verifySetup hashed)
    Secp256k1Verify.X86_64.nativeInput child =
      Secp256k1Verify.inputOfBytes (inputs initial).publicKey.toList (inputs initial).digest.toList
        (inputs initial).signature.data.toList ∧ child.regs.get .rcx = initial.regs.get .r8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, stack, keyPtr, headerPtr, resultPtr⟩ := copies.arguments live
  obtain ⟨hashSP, hashKey, hashHeader, hashOutput⟩ := hash_return_registers copies.destinationResult.live hashABI
  have keptKey := hashKey.trans keyPtr
  have keptHeader := hashHeader.trans headerPtr
  have hashSetup := digest_setup_effect before copies.destinationResult.live
  have readySP := (hashSetup.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans stack
  have same (a : Val) (input : verifierAddress initial a) : hashed.mem.read a = initial.mem.read a := by
    obtain ⟨offStack, offDigest⟩ := offHash a input
    have retained := frames.original live a (visible a input) (offSaved a input) (offPayload a input) (offLink a input)
    have beforeCall : (Edge.digest.enter linked base (execute digestSetup before)).mem.read a = before.mem.read a := by
      change ((execute digestSetup before).mem.writeSize .q _ _).read a = _
      rw [hashSetup.memory, readySP, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
      exact offLink a input
    exact (hashFrame a (visible a input) offStack offDigest).trans (beforeCall.trans retained.2.2.2.2)
  have key : octets (byteView hashed.mem) (hashed.regs.get .rbx) 33 = (inputs initial).publicKey.toList := by
    rw [keptKey, caller_key_bytes]
    exact read8_to_octets (fun i within => same _ (.inl ⟨i, within, rfl⟩))
  have signature : octets (byteView hashed.mem) (hashed.regs.get .rbp + 96#64) 64 =
      (inputs initial).signature.data.toList := by
    rw [keptHeader, caller_signature_bytes]
    exact read8_to_octets (fun i within => same _ (.inr ⟨i, within, rfl⟩))
  have digestPtr : (Edge.digest.enter linked base (execute digestSetup before)).regs.get .rdx =
      hashed.regs.get .rsp + 160#64 := by
    rw [hashSP]
    exact hashSetup.destination
  rw [digestPtr] at digest
  have verifierSetup := verify_setup_effect hashed hashLive
  have keyApart : ∀ i < 33, ∀ j < 8,
      hashed.regs.get .rbx + BitVec.ofNat 64 i ≠ hashed.regs.get .rsp - 8#64 + BitVec.ofNat 64 j := by
    rw [keptKey, hashSP, stack]
    exact fun i within => offLink _ (.inl ⟨i, within, rfl⟩)
  have signatureApart : ∀ i < 64, ∀ j < 8,
      hashed.regs.get .rbp + 96#64 + BitVec.ofNat 64 i ≠ hashed.regs.get .rsp - 8#64 + BitVec.ofNat 64 j := by
    rw [keptHeader, hashSP, stack]
    exact fun i within => offLink _ (.inr ⟨i, within, rfl⟩)
  exact ⟨verifier_call_input linked base hashed (inputs initial) hashLive key digest signature
    keyApart digestLinkApart signatureApart, verifierSetup.output.trans (hashOutput.trans resultPtr)⟩


theorem saved_through_hash_verifier {base : Val} {linked : LinkLayout}
    {initial domain challenge ephemeral before hashed returned : Cpu} {observe : Val → Prop}
    (copies : CopySequence base initial domain challenge ephemeral before)
    (frames : CopyFrames observe initial domain challenge ephemeral before)
    (live : initial.ms = none)
    (hashABI : modeledABI (Edge.digest.enter linked base (execute digestSetup before)) hashed)
    (visible : ∀ i < 56, observe (savedBase initial + BitVec.ofNat 64 i))
    (hashMemory : ∀ p, observe p →
      let child := Edge.digest.enter linked base (execute digestSetup before)
      ¬(writableStack child).Contains p → ¬(digestOutput child).Contains p →
        hashed.mem.read p = child.mem.read p)
    (hashFootprint : ∀ i < 56,
      let p := savedBase initial + BitVec.ofNat 64 i
      let child := Edge.digest.enter linked base (execute digestSetup before)
      ¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p)
    (verifyMemory : ∀ p, observe p →
      let child := verifierCall linked base (execute verifySetup hashed)
      ¬(Secp256k1Verify.X86_64.stack child).Contains p → ¬(Secp256k1Verify.X86_64.output child).Contains p →
      (∀ i < 8, p ≠ hashed.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) → returned.mem.read p = hashed.mem.read p)
    (verifyFootprint : ∀ i < 56,
      let p := savedBase initial + BitVec.ofNat 64 i
      let child := verifierCall linked base (execute verifySetup hashed)
      ¬(Secp256k1Verify.X86_64.stack child).Contains p ∧ ¬(Secp256k1Verify.X86_64.output child).Contains p) :
    returned.mem.readSize .q (initial.regs.get .rsp) = initial.mem.readSize .q (initial.regs.get .rsp) ∧
      ∀ i : Fin 6, returned.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
        initial.regs.get (savedReg i) := by
  have beforeStack := (copies.arguments live).2.2.2.2.2.2.2.2.2.1
  have hashStack := (hash_return_registers copies.destinationResult.live hashABI).1.trans beforeStack
  have setup := digest_setup_effect before copies.destinationResult.live
  have setupSP := (setup.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans beforeStack
  have unchanged (i : Nat) (fit : i < 56) :
      returned.mem.read (savedBase initial + BitVec.ofNat 64 i) =
        before.mem.read (savedBase initial + BitVec.ofNat 64 i) := by
    let p := savedBase initial + BitVec.ofNat 64 i
    have offSpill : ∀ j < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 j := by
      intro j within equal
      dsimp only [p, savedBase] at equal
      bv_omega
    obtain ⟨offHashStack, offDigest⟩ := hashFootprint i fit
    obtain ⟨offVerifyStack, offOutput⟩ := verifyFootprint i fit
    have observed := visible i fit
    have returnFrame := verifyMemory p observed offVerifyStack offOutput (fun j within => hashStack.symm ▸ offSpill j within)
    have hashFrame := hashMemory p observed offHashStack offDigest
    have branchFrame : (Edge.digest.enter linked base (execute digestSetup before)).mem.read p = before.mem.read p := by
      change ((execute digestSetup before).mem.writeSize .q _ _).read p = _
      rw [setup.memory, setupSP, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
      exact offSpill
    exact returnFrame.trans (hashFrame.trans branchFrame)
  have word (offset : Nat) (within : offset + 8 ≤ 56) :
      returned.mem.readSize .q (savedBase initial + BitVec.ofNat 64 offset) =
        before.mem.readSize .q (savedBase initial + BitVec.ofNat 64 offset) := by
    apply Mem.readN_congr
    intro i fit
    change i < 8 at fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact unchanged (offset + i) (by omega)
  have link := word 48 (by decide)
  have address : savedBase initial + BitVec.ofNat 64 48 = initial.regs.get .rsp := by
    unfold savedBase
    bv_omega
  rw [address] at link
  obtain ⟨savedLink, savedRegisters⟩ := saved_through_copies frames live visible
  refine ⟨link.trans savedLink, ?_⟩
  intro i
  have within : ∀ j : Fin 6, savedOffset j + 8 ≤ 56 := by decide +kernel
  exact (word (savedOffset i) (within i)).trans (savedRegisters i)


end Discv5.IDVerify.X86_64
