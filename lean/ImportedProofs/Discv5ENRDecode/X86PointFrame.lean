import ImportedProofs.Discv5ENRDecode.X86PointCall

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

variable {child : Authority} {events : List Event} {key : ByteArray}

def Outside (scope : BorrowScope) (ptr : Val) (n : Nat) : Prop :=
  ∀ i < n, ¬scope.exclusive (ptr + BitVec.ofNat 64 i)

structure PreservesScan (scope : BorrowScope) (s : Cpu) (off : Nat) (wire : ByteArray) : Prop where
  locals : Outside scope (localBase s) 56
  saved : Outside scope (savedBase s) 56
  table : Outside scope (itemsPtr s) 9624
  data : Outside scope (dataBase s off) wire.size
  output : Outside scope (outputBase s) 3208

theorem PointCall.unchanged (c : PointCall base layout a child s t u key events)
    {q : Val} {n : Nat} (safe : Outside (pointScope (pointBase base layout) s) q n) :
    Unchanged (enterPoint base layout t).mem u.mem q n := by
  intro i hi
  apply c.execution.path.keeps_unwritable
  intro writable
  have hit := c.execution.rights.write _ writable
  rw [c.boundary.scope] at hit
  exact safe i hi hit

theorem PointCall.preserves (c : PointCall base layout a child s t u key events)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) (pc : t.rip = base + 929#64)
    (safe : PreservesScan (pointScope (pointBase base layout) s) s off wire) :
    ScanState s u a off wire rows ∧ Unchanged (pointSetup t).mem u.mem (outputBase s) 3208 := by
  have state := (r.point_setup ctx img pc).2.1
  have link := Edge.decompress.field_frame state.regs ctx.mapping ctx.input
  have output := c.unchanged safe.output
  have frame : FieldFrame s off wire (enterPoint base layout t).mem u.mem :=
    ⟨⟨c.unchanged safe.locals, c.unchanged safe.saved, c.unchanged safe.table⟩,
      c.unchanged safe.data, output.word (j := 72) (by decide)⟩
  have done := c.execution.result
  have regs := done.registers
  have df := congrArg (fun p => p.2.2.2.2.2) done.platform
  have after : ParseRegisters s u := by
    refine ⟨done.live, df.trans state.regs.forward, ?_, (regs 0).trans state.regs.input,
      (regs 1).trans state.regs.scratch, (regs 2).trans state.regs.output⟩
    rw [done.sp, c.boundary.sp, callSlot]
    bv_omega
  exact ⟨(link.trans frame).scan state after (regs 4) (regs 3),
    (Edge.decompress.output state.regs ctx.mapping.toClearRights).trans output⟩

end Discv5.ENRDecode.X86_64
