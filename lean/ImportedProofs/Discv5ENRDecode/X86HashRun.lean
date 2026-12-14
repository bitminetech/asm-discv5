import ImportedProofs.Discv5ENRDecode.X86HashEntry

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

variable {sp : Val}

structure HashRun (p sha keccak : Val) (sw kw : UInt32) (a : Authority) (t u : Cpu)
    (n : Nat) (trace : List Event) : Prop where
  entry : Discv5.Hash.X86_64.Entry p sha keccak sw kw t n a
  execution : Discv5.Hash.X86_64.Completed p sha keccak sw kw t u n trace
  abi : Discv5.Hash.X86_64.modeledABI t u
  matchesReference : Discv5.Hash.X86_64.digestMatches t u n
  live : u.ms = none
  bound : (Discv5.Hash.X86_64.allEvents p sha keccak t n trace).length ≤ Discv5.Hash.X86_64.instructionBound t
  accesses : ∀ e ∈ Discv5.Hash.X86_64.allEvents p sha keccak t n trace,
    CallAccess (Discv5.Hash.X86_64.scope t n p sha keccak) (ReportedAccess e.1 e.2.1 e.2.2)

theorem HashBoundary.invoke (b : HashBoundary p sp ptr dst n t)
    (m : HashMapping p sha keccak sw kw a) (pl : HashPlacement p sha keccak sp ptr dst n a)
    (image : HashResident p sha keccak sw kw t) (size : n ≤ 304) (align : sp.toNat % 16 = 8)
    (ret : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true) :
    ∃ u trace, HashRun p sha keccak sw kw a t u n trace := by
  have entry := b.entry m pl image size align ret
  have proof := _root_.X86_64.discv5_hash.equal
  obtain ⟨u, trace, run, live, _, bound⟩ := proof.termination.1 p sha keccak sw kw t n a entry
  exact ⟨u, trace, entry, run, proof.abi p sha keccak sw kw t u n a trace entry run,
    proof.reference p sha keccak sw kw t u n a trace entry run, live, bound,
    fun e he => ((proof.memorySafety p sha keccak sw kw t u n a trace entry run).2 e he).1⟩

theorem HashRun.unchanged (run : HashRun p sha keccak sw kw a t u n trace)
    (b : HashBoundary p sp ptr dst n t) {q : Val} {len : Nat}
    (safe : Outside (hashScope p sha keccak sp ptr dst n) q len) :
    Unchanged t.mem u.mem q len := by
  intro i hi
  have away := safe i hi
  rw [← b.scope] at away
  exact run.execution.frame run.entry _ (fun h => away (.inl h)) (fun h => away (.inr h))

theorem HashRun.after (run : HashRun p sha keccak sw kw a t u n trace)
    (b : HashBoundary p (callSlot s) ptr dst n t)
    (regs : (t.regs.get .rbx = s.regs.get .rdi ∧ t.regs.get .rbp = s.regs.get .rsi ∧
        t.regs.get .r12 = s.regs.get .rdx)) :
    ParseRegisters s u ∧ u.regs.get .r14 = t.regs.get .r14 ∧ u.regs.get .r13 = t.regs.get .r13 ∧
    u.regs.get .r15 = t.regs.get .r15 := by
  obtain ⟨_, stack, saved, platform⟩ := run.abi
  have df := congrArg (fun q => q.2.2.2.2.2) platform
  obtain ⟨input, scratch, output⟩ := regs
  refine ⟨⟨run.live, df.trans b.forward, ?_, (saved 0).trans input, (saved 1).trans scratch,
    (saved 2).trans output⟩, saved 4, saved 3, saved 5⟩
  rw [stack, b.stack, callSlot]
  bv_omega

end Discv5.ENRDecode.X86_64
