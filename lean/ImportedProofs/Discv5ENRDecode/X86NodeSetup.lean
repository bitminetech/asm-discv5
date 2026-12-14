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

theorem run_small (a : Authority) (t : Cpu) (dst : GPR) (value : Val) (live : t.ms = none)
    (small : ∀ old, Value.writeView .d old (Value.trunc .d value) = value) :
    Run a t [⟨.mov .d (.reg dst) (.imm value), 5⟩] (setImmediate t dst value 5) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_imm _ _ _ live]
  rw [small]
  rfl

def nodeSetup (t : Cpu) :=
  setImmediate (moveAddress (setImmediate (moveAddress t .rdi .rbp 376 7) .rsi 64 5)
    .rdx .r12 0 4) .rcx 1 5

theorem ScanState.node_setup (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 968#64) :
    LinkedReplay (family base layout) a t (parentTrace Block.at968.ops t) (nodeSetup t) ∧
    ScanState s (nodeSetup t) a off wire rows ∧ (nodeSetup t).rip = base + 989#64 ∧
    HashBoundary (hashBase base) (callSlot s) (pointPtr s) (outputBase s) 64
      (Edge.nodeId.enter layout base (nodeSetup t)) := by
  have first := run_lea a t .rdi .rbp 376 7 r.regs.live
  have size := run_small a _ .rsi 64 first.live (by intro; rfl)
  have dest := run_lea a _ .rdx .r12 0 4 size.live
  have mode := run_small a _ .rcx 1 dest.live (by intro; rfl)
  have run : Run a t Block.at968.ops (nodeSetup t) := first.append (size.append (dest.append mode))
  refine ⟨run.replay (b := .at968) pc img.parent ctx.mapping.code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_,
    r.regs.live, rfl, r.regs.forward, r.regs.push, ?_, ?_, rfl, rfl⟩
  · simp only [nodeSetup, moveAddress, setImmediate, pc, BitVec.add_assoc]; rfl
  · change t.regs.get .rbp + 376 = _
    rw [r.regs.scratch]; rfl
  · change t.regs.get .r12 + 0#64 = _
    rw [BitVec.add_zero]; exact r.regs.output

end Discv5.ENRDecode.X86_64
