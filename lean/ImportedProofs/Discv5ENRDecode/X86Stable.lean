import ImportedProofs.Discv5ENRDecode.X86HashCall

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

def Stable (a : Authority) (t u : Cpu) := ∀ q, ¬a.writable q → u.mem.read q = t.mem.read q

theorem Stable.code (f : Stable a t u)
    {parts : List (Array UInt8)} {addr : Val} (code : Crypto.X86_64.Linked.CodeAuthority parts addr a)
    (image : loaded parts addr t) : loaded parts addr u := by
  intro i hi
  have same := f _ (code.separate _ (code.code i hi).2)
  exact (congrArg UInt8.ofBitVec same).trans (image i hi)

theorem Stable.scan (f : Stable a t u) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) : ScanImages base layout u :=
  ⟨f.code ⟨ctx.mapping.code.code, ctx.mapping.code.separate⟩ img.parent, f.code ctx.names.code img.table,
    f.code (ctx.load.authority ctx.mapping.toClearRights) img.load,
    f.code (ctx.copy.authority ctx.mapping.toClearRights) img.copy⟩

theorem Stable.hash (f : Stable a t u) (m : HashMapping p sha keccak sw kw a)
    (img : HashResident p sha keccak sw kw t) : HashResident p sha keccak sw kw u :=
  img.transport m.code m.shaValid m.keccakValid fun q h => f q (m.fixed q h)

theorem Stable.trans {v : Cpu} (f : Stable a t u) (g : Stable a u v) : Stable a t v :=
  fun q h => (g q h).trans (f q h)

theorem PointCall.stable {key : ByteArray} (c : PointCall base layout a child s t u key trace)
    (write : ∀ q, (pointScope (pointBase base layout) s).exclusive q → a.writable q) :
    Stable a t u := by
  intro q fixed
  have keep := (c.setup.append c.call).keeps_unwritable q fixed
  refine (c.execution.path.keeps_unwritable q ?_).trans keep
  intro h
  apply fixed
  apply write
  rw [← c.boundary.scope]
  exact c.execution.rights.write q h

theorem HashCall.stable {edge : Edge}
    (c : HashCall base layout a edge sha keccak sw kw s t u ptr dst n trace) :
    Stable a t u := by
  intro q fixed
  have keep := c.call.keeps_unwritable q fixed
  have outside := fun h => fixed (c.run.entry.writable q h)
  exact (c.run.execution.frame c.run.entry q (fun h => outside (.inl h))
    (fun h => outside (.inr h))).trans keep

end Discv5.ENRDecode.X86_64
