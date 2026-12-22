import ImportedProofs.Secp256k1Sign.WhoRestoreX86_64
import ImportedProofs.Secp256k1Sign.WhoMatchX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 48000
set_option maxHeartbeats 2400000

structure Gate (s : Cpu) (i : Input) (v : Cpu) : Prop where
  pc : v.rip = s.rip + if (waiting i).isSome then 51 else 593
  live : v.ms = none
  sp : v.regs.rsp = s.regs.rsp - 56
  saved : RecordBuild.X86_64.Saved s v
  work : v.regs.r15 = i.layout.scratch.base
  slot : ∀ j, waiting i = some j → v.regs.rbx = request i j
  pointer : v.mem.readSize .q (i.layout.scratch.base + 8) = i.layout.state

variable {a : Authority} {l : LinkLayout} {s t v : Cpu} {i : Input} {xs : List RequestFind.X86_64.Access}

theorem Launch.gate (start : Launch a l s i)
    (run : Lookup.Ran a (target l s.rip .findRequest) (s.regs.rsp - 64) (s.rip + 29)
      i (toLookup l s) t xs)
    (check : Decision s.rip i t v) :
    Gate s i v := by
  obtain ⟨_,_,sp,work,_,_,mem,_⟩ := entry_shape l s start.live start.targetOK
  obtain ⟨_,stack,_,_,_,_,_,keep,_⟩ := run.abi
  refine ⟨check.next,check.live,?_,?_,check.kept.trans (keep.trans (work.trans start.arg)),?_,?_⟩
  · rw [check.stack,stack,sp]
    bv_omega
  · intro b hb
    rw [check.mem,run.safe.2,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    · intro k hk
      unfold savedBase
      change s.regs.rsp - 48#64 + BitVec.ofNat 64 b ≠ s.regs.rsp - 64 + BitVec.ofNat 64 k
      change k < 8 at hk
      intro eq
      have value := congrArg BitVec.toNat eq
      simp [BitVec.toNat_add,BitVec.toNat_sub] at value
      omega
    · unfold RequestFind.X86_64.stack savedBase
      rw [sp]
      change ¬(Discv5.Baseline.Region.mk (s.regs.rsp - 64 - 64) 64).Contains
        (s.regs.rsp - 48 + BitVec.ofNat 64 b)
      simp [Discv5.Baseline.Region.Contains,BitVec.toNat_add,BitVec.toNat_sub]
      omega
  · intro j w
    have hit := (waiting_iff.mp w).1
    exact (check.slot j hit).trans (pointer_slot hit)
  · rw [check.mem,← start.state,byteView_read64,byteView_read64]
    apply PacketEncode.read64_agrees
    intro b hb
    apply run.safe.2
    intro bad
    apply (start.find.stackSeparate _ bad).2.2.1
    rw [← run.loan.scratch]
    have fit := start.find.contextValid
    simp [RequestFind.X86_64.contextLoan,RequestFind.X86_64.context,
      Discv5.Baseline.Region.Contains,BitVec.toNat_add]
    omega

theorem Gate.ignore (h : Gate s i v) (skip : waiting i = none)
    (live : s.ms = none) (target : canonical (returnPC s) = true) (l : LinkLayout) :
    let z := execute (block l .exit) v
    v.rip = s.rip + 593 ∧ reference i = [] ∧ Returned s v z ∧ z.mem = v.mem := by
  rw [exit_decoded]
  exact ⟨by rw [h.pc,skip]; rfl,ignored skip,
    RecordChange.X86_64.finish_frame h.saved live h.live target h.sp⟩

end Discv5.OnWhoareyou.X86_64
