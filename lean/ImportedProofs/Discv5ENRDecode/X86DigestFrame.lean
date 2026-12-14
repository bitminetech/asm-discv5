import ImportedProofs.Discv5ENRDecode.X86DigestSetup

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

open EthLib.Networking.Enr (Enr)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
variable {record : Enr} {key : ByteArray} {initial : Mem} {capacity : Nat} {bytes : List UInt8}

def digestScope (p sha keccak : Val) (s : Cpu) (n : Nat) :=
  hashScope p sha keccak (callSlot s) (contentPtr s) (digestPtr s) n

structure DigestContext (base sha keccak : Val) (sw kw : UInt32)
    (a : Authority) (s : Cpu) (off : Nat) (wire : ByteArray) : Prop where
  mapping : HashMapping (hashBase base) sha keccak sw kw a
  placement : ∀ n ≤ 238,
    HashPlacement (hashBase base) sha keccak (callSlot s) (contentPtr s) (digestPtr s) n a
  safe : ∀ n ≤ 238, PreservesScan (digestScope (hashBase base) sha keccak s n) s off wire
  signature : ∀ n ≤ 238, Outside (digestScope (hashBase base) sha keccak s n) (signaturePtr s) 64

structure DigestStep (base : Val) (layout : LinkLayout) (sha keccak : Val) (sw kw : UInt32)
    (a : Authority) (s t u : Cpu) (wire : ByteArray) (rows : Array Record) (trace : List Event) : Prop where
  setup : LinkedReplay (family base layout) a t (parentTrace Block.at1084.ops t) (digestSetup t)
  call : HashCall base layout a .digest sha keccak sw kw s (digestSetup t) u
    (contentPtr s) (digestPtr s) (signedSize wire rows) trace
  front : parentTrace Block.at1084.ops t = blockEvents base .at1084 {}
  edge : edgeTrace .digest layout (digestSetup t) = callEvents base (localBase s) layout .digest

theorem HashCall.digest_frame
    (c : HashCall base layout a .digest sha keccak sw kw s t u (contentPtr s) (digestPtr s) n trace)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (w : WorkBuffer base a s off wire) (h : DigestContext base sha keccak sw kw a s off wire)
    (bound : n ≤ 238) :
    ScanState s u a off wire rows ∧ Unchanged t.mem u.mem (outputBase s) 3208 ∧
      Unchanged t.mem u.mem (signaturePtr s) 64 := by
  have link := Edge.digest.field_frame r.regs ctx.mapping ctx.input
  have safe := h.safe n bound
  have output := c.run.unchanged c.boundary safe.output
  have frame : FieldFrame s off wire (Edge.digest.enter layout base t).mem u.mem :=
    ⟨⟨c.run.unchanged c.boundary safe.locals, c.run.unchanged c.boundary safe.saved,
      c.run.unchanged c.boundary safe.table⟩, c.run.unchanged c.boundary safe.data,
      output.word (j := 72) (by decide)⟩
  obtain ⟨after, table, data, _⟩ := c.run.after c.boundary
    ⟨r.regs.input, r.regs.scratch, r.regs.output⟩
  have keep := Edge.digest.output r.regs ctx.mapping.toClearRights
  have before := w.link_frame r.regs ctx.mapping.toClearRights .digest
  exact ⟨(link.trans frame).scan r after table data, keep.trans output,
    (before.subrange (by decide : 8 + 64 ≤ 480)).trans (c.run.unchanged c.boundary (h.signature n bound))⟩

end Discv5.ENRDecode.X86_64
