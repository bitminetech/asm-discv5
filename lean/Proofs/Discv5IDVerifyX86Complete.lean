import Proofs.Discv5IDVerifyX86VerifierRun

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (Environment savedReg Event platformState)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open AES128GHASH.RV64 (octets)
open Crypto.X86_64 (byteView)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.Copy.X86_64 (ImageLoaded)

structure CopiesLoader (outer : BorrowScope) (base : Val) (layout : LinkLayout)
    (authority : Authority) (initial : Cpu) : Prop where
  pc : initial.rip = base
  live : initial.ms = none
  forward : initial.flags.df = false
  alignment : initial.regs.rsp.toNat % 16 = 8
  code : CodeAuthority (chunks layout) base authority
  rights : ScopedAuthority outer authority
  wrapper : loaded (chunks layout) base initial
  copy : ImageLoaded (base - 0x13b0#64) initial.mem
  wrapperScope : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
    let a := base + BitVec.ofNat 64 i
    outer.protected a ∧ OutsideCopyWrites initial a
  copyScope : ∀ i < Discv5.Copy.Image.x86_64.length,
    let a := base - 0x13b0#64 + BitVec.ofNat 64 i
    outer.protected a ∧ OutsideCopyWrites initial a
  grants : ∀ part : Piece, CopyFootprint base authority outer initial part
  setup : DataGrants authority entry initial
  target : canonical (base - 0x13b0#64) = true
  link : ∀ j < 8, let a := (copyLinkSlot initial).base + BitVec.ofNat 64 j
    canonical a = true ∧ authority.writable a
  offLink : ∀ part : Piece, ∀ i < part.byteCount, ∀ j < 8,
    part.sourceAddress initial + BitVec.ofNat 64 i ≠ (copyLinkSlot initial).base + BitVec.ofNat 64 j

structure HashCaller (outer : BorrowScope) (base : Val) (layout : LinkLayout)
    (authority : Authority) (sha keccak : Val) (initial : Cpu) : Prop where
  domainLoaded : octets (byteView initial.mem) (initial.rip - 0x2a8#64) 27 =
    "discovery v5 identity proof".toUTF8.data.toList
  payloadVisible : ∀ i < 155, outer.protected (initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
  heldSources : ∀ a, preimageAddress initial a ∨
    (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) → outer.protected a
  offSaved : ∀ a, preimageAddress initial a ∨
    (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) → 48 ≤ (a - savedBase initial).toNat
  offPayload : ∀ a, preimageAddress initial a ∨
    (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) →
    ∀ i < 155, a ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i
  offLink : ∀ a, preimageAddress initial a ∨
    (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) →
    ∀ i < 8, a ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i
  outsideHashWrites : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
    ¬(hashBorrow (hashAddress layout base) sha keccak initial).exclusive (base + BitVec.ofNat 64 i)
  link : ∀ i < 8, let p := (hashLinkRegion initial).base + BitVec.ofNat 64 i
    canonical p = true ∧ authority.writable p
  target : canonical (hashAddress layout base) = true

structure ResultPlacement (initial : Cpu) : Prop where
  saveApart : ∀ p, (Region.mk (initial.regs.get .r8) 8).Contains p → 48 ≤ (p - savedBase initial).toNat
  payloadApart : ∀ p, (Region.mk (initial.regs.get .r8) 8).Contains p →
    ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i
  linkApart : ∀ p, (Region.mk (initial.regs.get .r8) 8).Contains p →
    ∀ i < 8, p ≠ initial.regs.get .rsp - 256#64 + BitVec.ofNat 64 i
  digestApart : ∀ p, (Region.mk (initial.regs.get .r8) 8).Contains p → outsideDigestWrites initial p

def published (initial : Cpu) : Val :=
  match reference (inputs initial) with
  | .invalidKey => initial.mem.readSize .q (initial.regs.get .r8)
  | .checked valid => if valid then 1#64 else 0#64

private theorem schedule_platform {kind : Type} {f : Family kind} {authority : Authority}
    {outer : BorrowScope} {env : Environment outer} {tick : Nat} {s out : Cpu} {events : List Event}
    (ran : LinkedSchedule f authority env tick s events out) : platformState out = platformState s := by
  induction ran with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (f.platform form _ live)

private theorem CopyStage.platform {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {piece : Piece}
    {tick next : Nat} {s out : Cpu} (stage : CopyStage env base layout authority piece tick next s out) :
    platformState out = platformState s := by
  obtain ⟨_, _, caller, _, _, _, _, _⟩ := stage.executed
  have setup := schedule_platform caller
  change platformState (execute piece.setup s) = platformState s at setup
  exact (congrArg platformState stage.result.retained).trans setup

structure Complete (initial final : Cpu) : Prop where
  pc : final.rip = Verify.returnPC initial
  stack : final.regs.rsp = initial.regs.rsp + 8#64
  saved : ∀ i : Fin 6, final.regs.get (savedReg i) = initial.regs.get (savedReg i)
  platform : platformState final = platformState initial
  alive : final.ms = none
  status : final.regs.rax = BitVec.ofNat 64 (status (reference (inputs initial)))
  output : final.mem.readSize .q (initial.regs.get .r8) = published initial
  invalid : reference (inputs initial) = .invalidKey →
    ∀ p, (Region.mk (initial.regs.get .r8) 8).Contains p → final.mem.read p = initial.mem.read p

set_option maxRecDepth 27000 in
set_option maxHeartbeats 7000000 in
theorem run_from_loader {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller hashAuthority verifyAuthority : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat} {initial : Cpu}
    (copies : CopiesLoader outer base layout caller initial)
    (hashCaller : HashCaller outer base layout caller sha keccak initial)
    (hashLoader : DigestLoader outer hashAuthority (hashAddress layout base) sha keccak
      (base + 0x82#64) shaWord keccakWord initial)
    (verifyCaller : VerifierCaller outer base layout caller initial)
    (verifyLoader : VerifierPlacement outer verifyAuthority base layout initial)
    (resident : VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout)) initial verifyAuthority initial.mem)
    (result : ResultPlacement initial) :
    ∃ td tc te tf domain challenge ephemeral before hashed final,
      CopyStage env base layout caller .domain tick td initial domain ∧
      CopyStage env base layout caller .challenge td tc domain challenge ∧
      CopyStage env base layout caller .ephemeral tc te challenge ephemeral ∧
      CopyStage env base layout caller .destination te tf ephemeral before ∧
      HashStage env base layout caller sha keccak shaWord keccakWord tf initial before hashed ∧
      (∃ mem events,
        let hashChild := Edge.digest.enter layout base (execute digestSetup before)
        let hashTrace := allEvents (hashAddress layout base) sha keccak {hashChild with mem := mem} 155 events
        let next := tf + (hashCallerTrace layout before).length + hashTrace.length
        ∃ held : ∀ p, (Discv5.Hash.X86_64.scope hashChild 155 (hashAddress layout base) sha keccak).protected p → outer.protected p,
        ∃ owned : ∀ p, (Discv5.Hash.X86_64.scope hashChild 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p,
        Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env tf before
          (hashCallerTrace layout before) {hashChild with mem := mem} ∧
        Discv5.Hash.X86_64.Runs (hashAddress layout base) sha keccak shaWord keccakWord {hashChild with mem := mem} hashed 155
          (narrowEnvironment env held owned) (tf + (hashCallerTrace layout before).length) events ∧
        mem.readSize .q (hashChild.regs.get .rsp) = base + 0x82#64 ∧
        hashTrace.length ≤ Discv5.Hash.X86_64.instructionBound hashChild ∧
        (∀ e ∈ hashTrace, Discv5.Hash.X86_64.AllowedEvent outer e) ∧
        VerifyStage env base layout caller verifyAuthority next initial hashed final) ∧ Complete initial final := by
  obtain ⟨td, tc, te, tf, domain, challenge, ephemeral, before, first, second, third, fourth, copied⟩ :=
    copies_from_loader (env := env) (tick := tick) copies.pc copies.live copies.forward copies.alignment copies.code copies.rights
      copies.wrapper copies.copy copies.wrapperScope copies.copyScope copies.grants copies.setup copies.target copies.link copies.offLink
  obtain ⟨hashed, hashedRun⟩ :=
    hash_after_copies_from_loader copies.live first second third fourth copies.wrapper copies.code copies.rights
      hashCaller.domainLoaded hashCaller.payloadVisible hashCaller.heldSources hashCaller.offSaved hashCaller.offPayload
      hashCaller.offLink hashCaller.outsideHashWrites hashCaller.link hashCaller.target hashLoader
  obtain ⟨mem, events, final, held, owned, setup, run, link, bound, access, verified⟩ :=
    verifier_from_loader copies.live first second third fourth hashedRun verifyCaller verifyLoader resident
  let child := verifierCall layout base (execute verifySetup hashed)
  have v := verifier_boundary_after_hash copied copies.live hashedRun.abi hashedRun.live
  have o : Discv5.IDVerify.Supplier.X86_64.output child = ⟨initial.regs.get .r8, 8⟩ := by
    unfold Discv5.IDVerify.Supplier.X86_64.output Crypto.Secp256k1.Verify.X86_64.resultBuffer
    rw [v.outputPtr]
  have invalid (bad : reference (inputs initial) = .invalidKey) (p : Val)
      (inside : (Region.mk (initial.regs.get .r8) 8).Contains p) : final.mem.read p = initial.mem.read p := by
    have a := verified.answer
    rw [bad] at a
    have q := verifyLoader.held p (.inr (.inr inside))
    exact (a p (o.symm ▸ inside)).trans
      (verifier_byte_from_initial copies.live first second third fourth hashedRun p q (result.saveApart p inside)
        (result.payloadApart p inside) (result.linkApart p inside) (result.digestApart p inside).1
        (result.digestApart p inside).2)
  have copiesPlatform : platformState before = platformState initial :=
    fourth.platform.trans (third.platform.trans (second.platform.trans first.platform))
  have hashPlatform : platformState hashed = platformState before := by
    have caller := schedule_platform setup
    change platformState (Edge.digest.enter layout base (execute digestSetup before)) = platformState before at caller
    exact hashedRun.abi.2.2.2.trans caller
  have verifyPlatform : platformState final = platformState hashed := by
    obtain ⟨_, _, _, _, args, call, _, callee, _, _, _, tail, _⟩ := verified.run
    exact (schedule_platform tail).trans ((schedule_platform callee).trans
      ((schedule_platform call).trans (schedule_platform args)))
  refine ⟨td, tc, te, tf, domain, challenge, ephemeral, before, hashed, final, first, second, third, fourth, hashedRun,
    ⟨mem, events, held, owned, setup, run, link, bound, access, verified⟩,
    ⟨verified.pc, verified.sp, verified.saves, verifyPlatform.trans (hashPlatform.trans copiesPlatform),
      verified.live, verified.status, ?_, invalid⟩⟩
  unfold published
  cases decision : reference (inputs initial) with
  | invalidKey =>
    have word := read_word_of_agreement initial.mem final.mem (Region.mk (initial.regs.get .r8) 8)
      verifyLoader.result (invalid decision) 0 (by change 0 + 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using word
  | checked valid =>
    have a := verified.answer
    rwa [decision] at a

end Discv5.IDVerify.X86_64
