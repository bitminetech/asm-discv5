import ImportedProofs.Secp256k1Sign.CompleteX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset pushedMemory)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants DataPermitted)
open Crypto.X86_64 (Environment Event savedReg byteView byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned leave leave_effect)
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect)
open Discv5.Hash.X86_64 (writableStack digestOutput)
open Crypto.Secp256k1.Sign.X86_64 (borrowScope privateStack)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 5400000
set_option maxRecDepth 30000

variable {layout : LinkLayout} {s child prior before : Cpu} {outer : BorrowScope}
    {env : Environment outer} {a b : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {tick td tc te tf : Nat}
    {domain challenge ephemeral : Cpu}

variable {c : Nested false .linux (signAddress s.rip layout)} {out : Cpu}
    {next : Nat} {trace events : List Event}


open AES128GHASH.RV64 (octets)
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
  copy : ImageLoaded (base - 0x1300#64) initial.mem
  wrapperScope : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
    let a := base + BitVec.ofNat 64 i
    outer.protected a ∧ OutsideCopyWrites initial a
  copyScope : ∀ i < Discv5.Copy.Image.x86_64.length,
    let a := base - 0x1300#64 + BitVec.ofNat 64 i
    outer.protected a ∧ OutsideCopyWrites initial a
  grants : ∀ part : Piece, CopyFootprint base authority outer initial part
  setup : DataGrants authority entry initial
  target : canonical (base - 0x1300#64) = true
  link : ∀ j < 8, let a := (copyLinkSlot initial).base + BitVec.ofNat 64 j
    canonical a = true ∧ authority.writable a
  offLink : ∀ part : Piece, ∀ i < part.byteCount, ∀ j < 8,
    part.sourceAddress initial + BitVec.ofNat 64 i ≠ (copyLinkSlot initial).base + BitVec.ofNat 64 j

structure HashCaller (outer : BorrowScope) (base : Val) (layout : LinkLayout)
    (authority : Authority) (sha keccak : Val) (initial : Cpu) : Prop where
  domainLoaded : octets (byteView initial.mem) (initial.rip - 0x1f8#64) 27 =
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

structure Resources (outer : BorrowScope) (layout : LinkLayout) (s : Cpu)
    (a b digest : Authority) (sha keccak : Val) (shaWord keccakWord : UInt32) : Prop where
  copies : CopiesLoader outer s.rip layout a s
  hash : HashCaller outer s.rip layout a sha keccak s
  digestLoader : DigestLoader outer digest (hashAddress layout s.rip) sha keccak (s.rip + 0x7b#64)
    shaWord keccakWord s
  sign : SignLoader outer layout s a b
  tail : TailLoader outer layout s a

variable {digest : Authority}

theorem Resources.prefix
    (r : Resources outer layout s a b digest sha keccak shaWord keccakWord)
    (env : Environment outer) (tick : Nat) :
    ∃ td tc te tf domain challenge ephemeral before prior,
      Prefix env layout a sha keccak shaWord keccakWord tick td tc te tf
        s domain challenge ephemeral before prior := by
  have copies := r.copies
  have hashCaller := r.hash
  have hashLoader := r.digestLoader
  obtain ⟨td, tc, te, tf, domain, challenge, ephemeral, before, first, second, third, fourth, copied⟩ :=
    copies_from_loader (env := env) (tick := tick) copies.pc copies.live copies.forward copies.alignment copies.code copies.rights
      copies.wrapper copies.copy copies.wrapperScope copies.copyScope copies.grants copies.setup copies.target copies.link copies.offLink
  obtain ⟨hashed, hashedRun⟩ :=
    hash_after_copies_from_loader copies.live first second third fourth copies.wrapper copies.code copies.rights
      hashCaller.domainLoaded hashCaller.payloadVisible hashCaller.heldSources hashCaller.offSaved hashCaller.offPayload
      hashCaller.offLink hashCaller.outsideHashWrites hashCaller.link hashCaller.target hashLoader
  exact ⟨td,tc,te,tf,domain,challenge,ephemeral,before,hashed,
    copies.live,first,second,third,fourth,copied,hashedRun⟩

end Discv5.IDSign.X86_64
