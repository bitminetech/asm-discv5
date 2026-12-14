import ImportedProofs.Discv5ENRDecode.X86HashImage

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.Hash.X86_64 (wrapperBytes shaBytes keccakBytes originalInput writableStack digestOutput callerLink)
variable {sha keccak ptr dst : Val} {sw kw : UInt32} {n : Nat} {child : Authority} {trace : List Event}

def hashBase (base : Val) := base + BitVec.ofInt 64 (-464)

def hashScope (p sha keccak sp ptr dst : Val) (n : Nat) : BorrowScope :=
  ⟨fun q => (Region.mk ptr n).Contains q ∨ (Region.mk sp 8).Contains q ∨
      (wrapperBytes p).Contains q ∨ (shaBytes sha).Contains q ∨ (keccakBytes keccak).Contains q,
    fun q => (Region.mk (sp - 904#64) 904).Contains q ∨ (Region.mk dst 32).Contains q⟩

structure HashMapping (p sha keccak : Val) (sw kw : UInt32) (a : Authority) : Prop where
  code : (wrapperBytes p).Valid
  shaValid : (shaBytes sha).Valid
  keccakValid : (keccakBytes keccak).Valid
  relocation : Discv5.Hash.X86_64.CallRelocation p sha keccak sw kw
  fixed : ∀ q, hashResidentByte p sha keccak q → ¬a.writable q
  wrapper : ∀ q, (wrapperBytes p).Contains q → a.executable q
  shaExec : ∀ q, (shaBytes sha).Contains q → a.executable q
  keccakExec : ∀ q, (keccakBytes keccak).Contains q → a.executable q

structure HashPlacement (p sha keccak sp ptr dst : Val) (n : Nat) (a : Authority) : Prop where
  room : 904 ≤ sp.toNat
  stack : (Region.mk sp 8).Valid
  source : (Region.mk ptr n).Valid
  output : (Region.mk dst 32).Valid
  distinct : (Region.mk (sp - 904#64) 904).Disjoint (Region.mk dst 32)
  separate : ∀ q, (hashScope p sha keccak sp ptr dst n).exclusive q →
    ¬(hashScope p sha keccak sp ptr dst n).shared q
  canonicalData : ∀ q, (hashScope p sha keccak sp ptr dst n).protected q → canonical q = true
  read : ∀ q, (hashScope p sha keccak sp ptr dst n).protected q → a.readable q
  write : ∀ q, (hashScope p sha keccak sp ptr dst n).exclusive q → a.writable q

structure HashBoundary (p sp ptr dst : Val) (n : Nat) (t : Cpu) : Prop where
  live : t.ms = none
  ip : t.rip = p
  forward : t.flags.df = false
  stack : t.regs.get .rsp = sp
  src : t.regs.get .rdi = ptr
  out : t.regs.get .rdx = dst
  count : t.regs.get .rsi = BitVec.ofNat 64 n
  selector : t.regs.get .rcx = 1#64

variable {sp : Val}

theorem HashBoundary.scope (b : HashBoundary p sp ptr dst n t) :
    Discv5.Hash.X86_64.scope t n p sha keccak = hashScope p sha keccak sp ptr dst n := by
  simp only [Discv5.Hash.X86_64.scope, hashScope, originalInput, callerLink, writableStack, digestOutput,
    b.src, b.stack, b.out]

theorem HashBoundary.entry (b : HashBoundary p sp ptr dst n t)
    (m : HashMapping p sha keccak sw kw a) (pl : HashPlacement p sha keccak sp ptr dst n a)
    (image : HashResident p sha keccak sw kw t) (size : n ≤ 304) (align : sp.toNat % 16 = 8)
    (ret : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true) :
    Discv5.Hash.X86_64.Entry p sha keccak sw kw t n a := by
  refine ⟨?_, b.live, b.ip, b.forward, b.count, size, ret, image.wrapper, m.relocation,
    image.shaCode, image.keccakCode, image.keccakTable, ?_, ?_, m.wrapper, m.shaExec, m.keccakExec⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, m.code, m.shaValid, m.keccakValid, ?_, ?_, ?_⟩
    · rw [b.stack]; exact pl.room
    · rw [callerLink, b.stack]; exact pl.stack
    · rw [b.stack]; exact align
    · rw [originalInput, b.src]; exact pl.source
    · rw [digestOutput, b.out]; exact pl.output
    · rw [b.scope]; exact pl.separate
    · rw [writableStack, digestOutput, b.stack, b.out]; exact pl.distinct
    · rw [b.scope]; exact pl.canonicalData
  · rw [b.scope]; exact pl.read
  · rw [b.scope]; exact pl.write

end Discv5.ENRDecode.X86_64
