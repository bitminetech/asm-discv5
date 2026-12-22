import ImportedProofs.Discv5ENRDecode.X86PointBytes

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

def enterPoint (base : Val) (layout : LinkLayout) (t : Cpu) :=
  Edge.decompress.enter layout base (pointSetup t)

structure PointCall (base : Val) (layout : LinkLayout) (a child : Authority)
    (s t u : Cpu) (key : ByteArray) (events : List Event) : Prop where
  setup : LinkedReplay (family base layout) a t (parentTrace Block.at929.ops t) (pointSetup t)
  call : LinkedReplay (family base layout) a (pointSetup t) (edgeTrace .decompress layout (pointSetup t))
    (enterPoint base layout t)
  boundary : PointBoundary (pointBase base layout) (base + 959#64) s (enterPoint base layout t)
  execution : PointRun (pointBase base layout) child (enterPoint base layout t) u events
  count : (pointSetup t).mem = outputWrite s t.mem 128 (localRead s t.mem 16)
  keyBytes : publishedKey s (enterPoint base layout t).mem = key.data.toList
  front : parentTrace Block.at929.ops t = blockEvents base .at929 {rsp := localBase s, r12 := outputBase s}
  edge : edgeTrace .decompress layout (pointSetup t) = callEvents base (localBase s) layout .decompress

variable {child : Authority} {events : List Event} {key : ByteArray}

open Crypto.Secp256k1.Decompress.X86_64 (inputBytes agrees outputBuffer)
open Crypto.Secp256k1.Decompress (reference)
open Crypto.X86_64 (byteView)
open AES128GHASH.RV64 (octets)

attribute [local irreducible] Crypto.Secp256k1.Decompress.reference inputBytes decompressKey agrees

theorem PointCall.source_key (c : PointCall base layout a child s t u key events) :
    (inputBytes (enterPoint base layout t)).toList = key.data.toList := by
  rw [point_input,c.boundary.input]
  exact c.keyBytes

theorem PointCall.result (c : PointCall base layout a child s t u key events) :
    u.rip = base + 959#64 ∧
    u.regs.get .rax = BitVec.ofNat 64 (Discv5.Imported.Secp256k1Decompress.status
      (decompressKey key.data.toList)) ∧
    ∀ bytes, decompressKey key.data.toList = some bytes →
      octets (byteView u.mem) (pointPtr s) 64 = bytes := by
  have spec := Discv5.IDVerify.Supplier.point_reference (inputBytes (enterPoint base layout t))
  rw [c.source_key] at spec
  have done := c.execution.result
  have val := done.value
  rw [agrees] at val
  rw [← spec]
  refine ⟨done.pc.trans c.boundary.ret,?_⟩
  cases ans : Crypto.Secp256k1.Decompress.reference (inputBytes (enterPoint base layout t)) with
  | none =>
    rw [ans] at val
    exact ⟨val.1,by simp⟩
  | some k =>
    rw [ans] at val
    refine ⟨val.1,?_⟩
    intro bytes ok
    have written := Discv5.Init.SupplierPoint.read_output (m := byteView u.mem)
      (p := (enterPoint base layout t).regs.get .rsi) k val.2
    rw [c.boundary.output] at written
    exact written.trans (Option.some.inj ok)

theorem ScanState.point_call (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 929#64)
    (place : PointPlacement (pointBase base layout) s child)
    (rights : PointAuthority (pointBase base layout) a)
    (resident : PointImage (pointBase base layout) t)
    (external : ¬(pointRegion (pointBase base layout)).Contains (base + 959#64))
    (bytes : publishedKey s t.mem = key.data.toList) :
    ∃ u events, PointCall base layout a child s t u key events := by
  obtain ⟨setup, state, here, src, out, mem, data⟩ := r.point_setup ctx img pc
  have current := (img.after ctx (.parent (limit := 16) ⟨setup, by count_steps⟩)).parent
  have call := Edge.decompress.replay here state.regs.live current ctx.mapping.code (by
    rw [state.regs.push]
    rintro _ ⟨i, hi, rfl⟩
    have grant := ctx.mapping.linkGranted _ (Discv5.Bucket.X86_64.offset_in ctx.mapping.linkValid hi)
    exact ⟨grant.2.2, grant.2.1⟩) (by
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ rights.read.extent 0
      (by decide : 0 < 0x2498)
    have first := (rights.read.read _ hit).1
    simpa [pointRegion, pointBase, Edge.destinationOffset] using first)
  have b : PointBoundary (pointBase base layout) (base + 959#64) s (enterPoint base layout t) :=
    ⟨rfl, src, out, state.regs.push, Edge.decompress.link base layout (pointSetup t), state.regs.live⟩
  have target := (ctx.mapping.code.code 959 (by rw [size_eq]; decide)).1
  have aligned : (callSlot s).toNat % 16 = 8 := by
    rw [callSlot, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, ctx.mapping.alignment]
    decide
  have live := resident.after rights (.parent (limit := 16) ⟨setup.append call, by count_steps⟩)
  obtain ⟨u, events, run⟩ := b.invoke place live aligned target external
  have keep := Edge.decompress.output state.regs ctx.mapping.toClearRights
  exact ⟨u, events, setup, call, b, run, mem,
    (sameKey (s := s) (keep.subrange (by decide : 32 + 33 ≤ 3208))).trans (data.trans bytes),
    trace929 r.regs.live rfl pc r.regs.stack r.regs.output, edge_events state.regs here⟩

end Discv5.ENRDecode.X86_64
