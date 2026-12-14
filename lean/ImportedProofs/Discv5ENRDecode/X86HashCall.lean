import ImportedProofs.Discv5ENRDecode.X86HashRun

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

variable {edge : Edge}

structure HashCall (base : Val) (layout : LinkLayout) (a : Authority) (edge : Edge)
    (sha keccak : Val) (sw kw : UInt32) (s t u : Cpu) (ptr dst : Val) (n : Nat) (trace : List Event) : Prop where
  call : LinkedReplay (family base layout) a t (edgeTrace edge layout t) (edge.enter layout base t)
  boundary : HashBoundary (hashBase base) (callSlot s) ptr dst n (edge.enter layout base t)
  run : HashRun (hashBase base) sha keccak sw kw a (edge.enter layout base t) u n trace

theorem HashBoundary.call (b : HashBoundary (hashBase base) (callSlot s) ptr dst n
    (edge.enter layout base t))
    (r : ParseRegisters s t) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) (pc : t.rip = base + BitVec.ofNat 64 edge.offset)
    (m : HashMapping (hashBase base) sha keccak sw kw a)
    (pl : HashPlacement (hashBase base) sha keccak (callSlot s) ptr dst n a)
    (resident : HashResident (hashBase base) sha keccak sw kw t) (small : n ≤ 304)
    (site : edge = .nodeId ∨ edge = .digest) :
    ∃ u trace, HashCall base layout a edge sha keccak sw kw s t u ptr dst n trace := by
  have call := edge.replay pc r.live img.parent ctx.mapping.code (by
    rw [r.push]
    rintro _ ⟨i, hi, rfl⟩
    have grant := ctx.mapping.linkGranted _ (Discv5.Bucket.X86_64.offset_in ctx.mapping.linkValid hi)
    exact ⟨grant.2.2, grant.2.1⟩) (by
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ m.code 0
      (by change 0 < Discv5.Hash.X86_64.extent; decide +kernel)
    have first := pl.canonicalData _ (.inl (.inr (.inr (.inl hit))))
    rcases site with rfl | rfl <;> simpa [hashBase, Edge.destinationOffset] using first)
  have live := resident.transport (out := edge.enter layout base t) m.code m.shaValid m.keccakValid
    (fun q hit => call.keeps_unwritable q (m.fixed q hit))
  have aligned : (callSlot s).toNat % 16 = 8 := by
    rw [callSlot, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, ctx.mapping.alignment]
    decide
  have ret : canonical (Discv5.LoadBE.X86_64.continuation (edge.enter layout base t)) = true := by
    rw [edge.link]
    refine (ctx.mapping.code.code _ ?_).1
    rw [size_eq]
    rcases site with rfl | rfl <;> decide
  obtain ⟨u, trace, run⟩ := b.invoke m pl live small aligned ret
  exact ⟨u, trace, call, b, run⟩

theorem HashCall.pc (c : HashCall base layout a edge sha keccak sw kw s t u ptr dst n trace) :
    u.rip = base + BitVec.ofNat 64 (edge.offset + 5) := c.run.abi.1.trans (edge.link base layout t)

end Discv5.ENRDecode.X86_64
