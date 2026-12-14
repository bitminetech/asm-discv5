import ImportedProofs.Discv5ENRDecode.X86PointFrame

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

def pointTest (s : Cpu) : Cpu :=
  {afterTest s with rip := if s.regs.get .rax = 0 then s.rip + 9#64 else s.rip + 199#64}

theorem run_pointTest (a : Authority) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 199#64) = true) : Run a s Block.at959.ops (pointTest s) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  have effect := test_effect s live
  unfold testStatus at effect
  rw [effect, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 3#64 + 6#64 + 190#64) = true
    simp only [BitVec.add_assoc]; exact target)]
  simp [pointTest, afterTest, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, BitVec.add_assoc]

variable {child : Authority} {events : List Event} {key : ByteArray}

theorem PointCall.test (c : PointCall base layout a child s t u key events)
    (r : ScanState s u a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout u) :
    LinkedReplay (family base layout) a u (parentTrace Block.at959.ops u) (pointTest u) ∧
    ScanState s (pointTest u) a off wire rows ∧
    (pointTest u).rip = if (decompressKey key.data.toList).isSome then base + 968#64 else base + 1158#64 := by
  obtain ⟨pc, status, _⟩ := c.result
  have run := run_pointTest a u r.regs.live (by
    rw [pc, BitVec.add_assoc]
    exact (ctx.mapping.code.code 1158 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at959) pc img.parent ctx.mapping.code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_⟩
  simp only [pointTest, status, pc, BitVec.add_assoc]
  cases decompressKey key.data.toList <;> rfl

end Discv5.ENRDecode.X86_64
