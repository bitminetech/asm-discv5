import ImportedProofs.Secp256k1Sign.HashFrameX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect copySetup copy_setup_effect read8_to_octets)
open Discv5.IDVerify.X86_64 (narrowEnvironment)


open X86
open Crypto.Baseline (BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64.FieldReplay (loaded)
open Discv5.Hash.X86_64 (writableStack digestOutput)


private theorem loaded_of_same_bytes {layout : LinkLayout} {base : Val} {s out : Cpu}
    (image : loaded (chunks layout) base s)
    (same : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      out.mem.read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i)) :
    loaded (chunks layout) base out := by
  intro i within
  change UInt8.ofBitVec (out.mem.read (base + BitVec.ofNat 64 i)) = _
  rw [same i within]
  exact image i within

theorem CopyFrames.wrapper_image {outer : BorrowScope} {base : Val} {layout : LinkLayout}
    {initial domain challenge ephemeral destination : Cpu}
    (copies : CopyFrames outer.protected initial domain challenge ephemeral destination)
    (live : initial.ms = none) (image : loaded (chunks layout) base initial)
    (held : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (saveApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      48 ≤ (base + BitVec.ofNat 64 i - savedBase initial).toNat)
    (payloadApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout), ∀ j < 155,
      base + BitVec.ofNat 64 i ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 j)
    (linkApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout), ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 j) :
    loaded (chunks layout) base destination :=
  loaded_of_same_bytes image fun i h =>
    (copies.original live _ (held i h) (saveApart i h) (payloadApart i h) (linkApart i h)).2.2.2.2

theorem wrapper_image_after_hash {outer : BorrowScope} {base : Val} {layout : LinkLayout} {s out : Cpu}
    (live : s.ms = none) (image : loaded (chunks layout) base s)
    (held : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (apart : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      let p := base + BitVec.ofNat 64 i
      let child := Edge.digest.enter layout base (execute digestSetup s)
      ¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p ∧
        ∀ j < 8, p ≠ (execute digestSetup s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    (frame : ∀ p, outer.protected p →
      let child := Edge.digest.enter layout base (execute digestSetup s)
      ¬(writableStack child).Contains p → ¬(digestOutput child).Contains p →
        out.mem.read p = child.mem.read p) :
    loaded (chunks layout) base out := by
  apply loaded_of_same_bytes image
  intro i within
  obtain ⟨offStack, offDigest, offLink⟩ := apart i within
  refine (frame _ (held i within) offStack offDigest).trans ?_
  change ((execute digestSetup s).mem.writeSize .q _ _).read _ = _
  rw [(digest_setup_effect s live).memory, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact offLink



open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (DataByte Environment byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.ARM64.Imported (memoryBytes32)
open AES128GHASH.RV64 (octets)
open Discv5.Hash.X86_64 (Entry Runs allEvents instructionBound modeledABI scope writableStack digestOutput)

def hashCallerTrace (layout : LinkLayout) (s : Cpu) :=
  let ready := execute digestSetup s
  parentTrace digestSetup s ++ [(ready.rip, Edge.digest.branch layout,
    [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]

structure HashStage {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (caller : Authority) (sha keccak : Val) (shaWord keccakWord : UInt32) (tick : Nat)
    (initial before out : Cpu) : Prop where
  run : let child := Edge.digest.enter layout base (execute digestSetup before)
    ∃ mem events, ∃ held : ∀ p, (scope child 155 (hashAddress layout base) sha keccak).protected p → outer.protected p,
    ∃ owned : ∀ p, (scope child 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p,
      LinkedSchedule (family base layout) caller env tick before (hashCallerTrace layout before) {child with mem := mem} ∧
      Runs (hashAddress layout base) sha keccak shaWord keccakWord {child with mem := mem} out 155
        (narrowEnvironment env held owned) (tick + (hashCallerTrace layout before).length) events ∧
      mem.readSize .q (child.regs.get .rsp) = base + 0x7b#64 ∧
      (allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 events).length ≤ instructionBound child ∧
      (∀ e ∈ allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 events,
        Discv5.Hash.X86_64.AllowedEvent outer e)
  abi : modeledABI (Edge.digest.enter layout base (execute digestSetup before)) out
  pc : out.rip = base + 0x7b#64
  live : out.ms = none
  image : loaded (chunks layout) base out
  digest : memoryBytes32 (byteView out.mem) ((Edge.digest.enter layout base (execute digestSetup before)).regs.get .rdx) =
    (inputs initial).digest.map UInt8.toBitVec
  frame : ∀ p, outer.protected p →
    let child := Edge.digest.enter layout base (execute digestSetup before)
    ¬(writableStack child).Contains p → ¬(digestOutput child).Contains p → out.mem.read p = child.mem.read p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem hash_after_copies {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {caller callee : Authority} {sha keccak : Val} {shaWord keccakWord : UInt32}
    {initial domain challenge ephemeral before : Cpu} {t td tc te tf : Nat}
    (live : initial.ms = none)
    (first : CopyStage env base layout caller .domain t td initial domain)
    (second : CopyStage env base layout caller .challenge td tc domain challenge)
    (third : CopyStage env base layout caller .ephemeral tc te challenge ephemeral)
    (fourth : CopyStage env base layout caller .destination te tf ephemeral before)
    (image : loaded (chunks layout) base initial) (code : CodeAuthority (chunks layout) base caller)
    (rights : ScopedAuthority outer caller)
    (imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (domainLoaded : octets (byteView initial.mem) (initial.rip - 0x1f8#64) 27 =
      "discovery v5 identity proof".toUTF8.data.toList)
    (payloadVisible : ∀ i < 155, outer.protected (initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i))
    (heldSources : ∀ a, preimageAddress initial a ∨
      (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) → outer.protected a)
    (offSaved : ∀ a, preimageAddress initial a ∨
      (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) →
      48 ≤ (a - savedBase initial).toNat)
    (offPayload : ∀ a, preimageAddress initial a ∨
      (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) →
      ∀ i < 155, a ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ a, preimageAddress initial a ∨
      (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) →
      ∀ i < 8, a ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i)
    (hashApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      let p := base + BitVec.ofNat 64 i
      let child := Edge.digest.enter layout base (execute digestSetup before)
      ¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p)
    (data : DataGrants caller digestSetup before)
    (spill : ∀ p, DataByte ⟨true, (execute digestSetup before).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ caller.writable p)
    (target : canonical (hashAddress layout base) = true)
    (openEntry : let child := Edge.digest.enter layout base (execute digestSetup before)
      ∀ m : Mem, KeepsBorrowed outer child.mem.read m.read →
        Entry (hashAddress layout base) sha keccak shaWord keccakWord {child with mem := m} 155 callee)
    (held : let child := Edge.digest.enter layout base (execute digestSetup before)
      ∀ p, (scope child 155 (hashAddress layout base) sha keccak).protected p → outer.protected p)
    (owned : let child := Edge.digest.enter layout base (execute digestSetup before)
      ∀ p, (scope child 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p) :
    ∃ out, HashStage env base layout caller sha keccak shaWord keccakWord tf initial before out := by
  let instructionByte (a : Val) := ∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i
  have codeByte (i : Nat) (within : i < Crypto.Keccak256.byteLength (chunks layout)) :
      instructionByte (base + BitVec.ofNat 64 i) := ⟨i, within, rfl⟩
  have copies : CopySequence base initial domain challenge ephemeral before :=
    ⟨first.result, second.result, third.result, fourth.result⟩
  have frames := copy_window_frames live first second third fourth
  have localImage := frames.wrapper_image live image imageHeld
    (fun i h => offSaved _ (.inr (codeByte i h))) (fun i h => offPayload _ (.inr (codeByte i h)))
    (fun i h => offLink _ (.inr (codeByte i h)))
  have noOverlap (i : Nat) (within : i < 155) (j : Nat) (inside : j < 8) :
      before.regs.get .rsp + BitVec.ofNat 64 i ≠ before.regs.get .rsp - 8#64 + BitVec.ofNat 64 j := by
    bv_omega
  obtain ⟨preimage, _⟩ := copied_preimage copies layout frames live domainLoaded payloadVisible
    (fun a h => heldSources a (.inl h)) (fun a h => offSaved a (.inl h))
    (fun a h => offPayload a (.inl h)) (fun a h => offLink a (.inl h)) noOverlap
  obtain ⟨mem, out, events, args, body, link, abi, pc, outLive, digest, cost, frame, access⟩ :=
    scheduled_hash_call fourth.result.pc fourth.result.live localImage code rights imageHeld data spill target
      openEntry held owned (inputs initial) preimage env tf before.mem (fun _ _ => rfl)
  have readySP := ((digest_setup_effect before fourth.result.live).retained .rsp
    (by decide) (by decide) (by decide) (by decide)).trans (copies.arguments live).2.2.2.2.2.2.2.2.2.1
  have finalImage := wrapper_image_after_hash fourth.result.live localImage imageHeld (fun i h => by
    obtain ⟨offStack, offDigest⟩ := hashApart i h
    rw [readySP]
    exact ⟨offStack, offDigest, offLink _ (.inr (codeByte i h))⟩) frame
  exact ⟨out, ⟨⟨mem, events, held, owned, args, body, link, cost, access⟩, abi, pc, outLive, finalImage, digest, frame⟩⟩

end Discv5.IDSign.X86_64
