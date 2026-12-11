import ImportedProofs.Discv5HashRISCV64.PostCopy
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule
import ImportedProofs.Discv5ReseedRISCV64.PostCopy

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Crypto.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite CopyPeerAuthority ScheduledCopyPath
  applyHistory VirtualState projectedCPU projectedMemory)
open Discv5.Copy.RISCV64 (Placement Entry input output Call inputBytes outputBacking)

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

structure CopyArguments (m : Machine) (source stack length : Address) : Prop where
  output : m.regs.get? .x10 = some (stack + 136#64)
  input : m.regs.get? .x11 = some source
  count : m.regs.get? .x12 = some length
  stack : m.regs.get? .x2 = some stack

theorem setup_copy_arguments (base stack : Address) (m : Machine) (a : Inputs) (p : HeaderBacking)
    (stackPointer : m.regs.get? .x2 = some stack) :
    CopyArguments (copyArgumentStates base stack m a p 10) a.source stack a.length := by
  constructor
  · simp only [copyArgumentStates, stepReg_same (dst := .x10) (by decide)]
  · simp only [copyArgumentStates, stepReg_read (k := .x11) (dst := .x10) (by decide) (by decide) (by decide)]
    exact stepReg_same (dst := .x11) (by decide)
  · simp only [copyArgumentStates, stepReg_read (k := .x12) (dst := .x10) (by decide) (by decide) (by decide),
      stepReg_read (k := .x12) (dst := .x11) (by decide) (by decide) (by decide)]
    exact stepReg_same (dst := .x12) (by decide)
  · simp only [copyArgumentStates, stepReg, stepWord]
    repeat first | rw [read_put_other _ _ _ _ (by decide)] | rw [Discv5.Bucket.RISCV64.word_regs]
    exact stackPointer

theorem actual_hash_copy {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : Machine} {source stack length : Address}
    (entry : Entry p base m) (args : CopyArguments m source stack length)
    (peers : List (Option (PeerWrite layout ordinary)))
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p base m peer)
    (ticks : peers.length = 7 * length.toNat + 2) :
    ∃ out events, Call base m out events ∧
      ScheduledCopyPath layout ordinary base m peers events (applyHistory peers.reverse out) ∧
      events = Discv5.Copy.RISCV64.publicTrace base length.toNat (stack + 136#64) source ∧
      (applyHistory peers.reverse out).regs.get? .x2 = some stack ∧
      (applyHistory peers.reverse out).regs.get? .PC = some (Discv5.Copy.RISCV64.link m) ∧
      Discv5.Copy.RISCV64.Kept m out ∧
      inputBytes p out length.toNat (stack + 136#64) = inputBytes p m length.toNat source := by
  have count : (output m).size = length.toNat := by
    simp [Discv5.Copy.RISCV64.output, Discv5.Copy.RISCV64.count, args.count]
  have src : Discv5.Copy.RISCV64.sourcePointer m = source := by
    simp [Discv5.Copy.RISCV64.sourcePointer, args.input]
  have dst : Discv5.Copy.RISCV64.pointer m = stack + 136#64 := by
    simp [Discv5.Copy.RISCV64.pointer, args.output]
  obtain ⟨⟨out,events,call,runLength⟩,_⟩ := _root_.RISCV64.discv5_copy.equal.termination p base m entry
  obtain ⟨kept,sp,pc⟩ := _root_.RISCV64.discv5_copy.equal.abi p base m out events entry call
  obtain ⟨bytes,_⟩ := _root_.RISCV64.discv5_copy.equal.reference p base m out events entry call
  have peersMatch : peers.length = events.length := by rw [ticks, runLength, count]
  have scheduled := Discv5.Reseed.RISCV64.scheduledCopy entry call permits peers peersMatch
  have exactEvents := Discv5.Reseed.RISCV64.actualCopyTrace entry call
  rw [count,src,dst] at exactEvents
  simp only [Discv5.Copy.RISCV64.disclosed,Discv5.Copy.reference,Discv5.Copy.RISCV64.input,Discv5.Copy.RISCV64.count,args.count,Option.getD_some,count,dst,src] at bytes
  have regs := Discv5.Reseed.RISCV64.applyHistory_regs peers.reverse out
  exact ⟨out,events,call,scheduled,exactEvents,
    (congrArg (fun regs => regs.get? Register.x2) regs).trans (sp.trans args.stack),
    (congrArg (fun regs => regs.get? Register.PC) regs).trans pc,kept,bytes⟩

#print axioms actual_hash_copy

end Discv5.Hash.RISCV64
