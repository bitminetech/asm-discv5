import ImportedProofs.Discv5ENRDecode.X86SuffixStep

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

def digestPtr (s : Cpu) := workPtr s 440
def digestLength (t : Cpu) := subReg (copyReg (moveAddress t .rdi .rbp 72 4) .rsi .rax) .rsi .rdi
def digestSetup (t : Cpu) := setImmediate (moveAddress (digestLength t) .rdx .rbp 440 7) .rcx 1 5

theorem Edge.hash_arguments (e : Edge) (target : e.destinationOffset layout = -464)
    (r : ParseRegisters s t) (ip : t.regs.get .rdi = ptr) (op : t.regs.get .rdx = dst)
    (len : t.regs.get .rsi = BitVec.ofNat 64 n) (mode : t.regs.get .rcx = 1#64) :
    HashBoundary (hashBase base) (callSlot s) ptr dst n (e.enter layout base t) := by
  refine ⟨r.live, ?_, r.forward, r.push, ip, op, len, mode⟩
  simp only [Edge.enter, hashBase, target]

theorem digest_registers (r : ParseRegisters s t) : ParseRegisters s (digestSetup t) :=
  ⟨r.live, r.forward, r.stack, r.input, r.scratch, r.output⟩

theorem digest_args (r : ParseRegisters s t)
    (endPtr : t.regs.rax = contentPtr s + BitVec.ofNat 64 n) :
    HashBoundary (hashBase base) (callSlot s) (contentPtr s) (digestPtr s) n
      (Edge.digest.enter layout base (digestSetup t)) := by
  apply Edge.digest.hash_arguments rfl (digest_registers r)
  · change t.regs.get .rbp + 72#64 = _
    rw [r.scratch]; rfl
  · change t.regs.get .rbp + 440#64 = _
    rw [r.scratch]; rfl
  · change t.regs.rax - (t.regs.get .rbp + 72#64) = _
    have atContent : t.regs.get .rbp + 72#64 = contentPtr s := by rw [r.scratch]; rfl
    rw [endPtr, atContent]
    bv_omega
  · rfl

theorem ScanState.digest_setup (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 1084#64)
    (endPtr : t.regs.rax = contentPtr s + BitVec.ofNat 64 (signedSize wire rows)) :
    LinkedReplay (family base layout) a t (parentTrace Block.at1084.ops t) (digestSetup t) ∧
    ScanState s (digestSetup t) a off wire rows ∧ (digestSetup t).rip = base + 1106#64 ∧
    HashBoundary (hashBase base) (callSlot s) (contentPtr s) (digestPtr s) (signedSize wire rows)
      (Edge.digest.enter layout base (digestSetup t)) := by
  have first := run_lea a t .rdi .rbp 72 4 r.regs.live
  have last := run_copyReg a _ .rsi .rax first.live
  have size := run_sub a _ .rsi .rdi last.live
  have dest := run_lea a _ .rdx .rbp 440 7 size.live
  have mode := run_small a _ .rcx 1 dest.live (by intro; rfl)
  have run : Run a t Block.at1084.ops (digestSetup t) :=
    first.append (last.append (size.append (dest.append mode)))
  refine ⟨run.replay (b := .at1084) pc img.parent ctx.mapping.code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_,
    digest_args r.regs endPtr⟩
  simp only [digestSetup, digestLength, moveAddress, copyReg, subReg, setImmediate, pc, BitVec.add_assoc]
  rfl

end Discv5.ENRDecode.X86_64
