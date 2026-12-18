import Proofs.Discv5DeriveKeysRISCV64Public

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.Reference (ByteList)

private theorem callee_public (base : Address) {s t : CPU} {saltA saltB ikmA ikmB : ByteList}
    (same : EntryPublic s t saltA saltB ikmA ikmB) :
    EntryPublic (extractCallee base s) (extractCallee base t) saltA saltB ikmA ikmB := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · simp only [extractCallee_sp, extractStack, same.sp]
  · simp only [extractCallee_link]
  · simpa only [extractCallee_reg base _ 10#5 (by decide) (by decide) (by decide)] using same.key
  · simpa only [extractCallee_reg base _ 11#5 (by decide) (by decide) (by decide)] using same.message
  · simpa only [extractCallee_reg base _ 12#5 (by decide) (by decide) (by decide)] using same.scratch
  · simpa only [extractCallee_reg base _ 13#5 (by decide) (by decide) (by decide)] using same.mac

theorem Extraction.agree {other : Address} {c : ExtractInvocation base}
    {d : ExtractInvocation other} {xs ys : List (List Crypto.RISCV64.Access)}
    (l : Extraction c u xs) (k : Extraction d v ys) (eq : base = other)
    (same : EntryPublic c.state d.state c.salt d.salt c.ikm d.ikm)
    (cap : c.capacity = d.capacity) : xs = ys := by
  subst other
  obtain ⟨first, rfl, traceA⟩ := l.trace
  obtain ⟨second, rfl, traceB⟩ := k.trace
  have right : EntryTrace base (extractCallee base d.state) d.salt d.ikm c.capacity second :=
    cap.symm ▸ traceB
  have inner := entry_same_trace traceA right (callee_public base same)
  simp only [ExtractInvocation.events, extractStack, same.sp, inner]

variable {t : CPU} {other : ByteArray}

theorem ExtractSite.public (l : ExtractSite layout s u secret) (k : ExtractSite layout t v other)
    (p : Public s t) (len : secret.size = other.size) :
    EntryPublic u v (salt (inputs s)) (salt (inputs t)) (ikm secret) (ikm other) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, len⟩
  · rw [l.pc, k.pc, p.pc]
  · exact l.stack.trans (p.frame.trans k.stack.symm)
  · exact l.link.trans ((show Setup.extract.link s = Setup.extract.link t by
      unfold Setup.link; rw [p.pc]).trans k.link.symm)
  · exact l.saltPtr.trans ((congrArg (· + 64#64) p.workspace).trans k.saltPtr.symm)
  · exact l.pointPtr.trans (p.workspace.trans k.pointPtr.symm)
  · exact l.scratchPtr.trans ((congrArg (· + 152#64) p.workspace).trans k.scratchPtr.symm)
  · exact l.prkPtr.trans ((congrArg (· + 312#64) p.workspace).trans k.prkPtr.symm)
  · exact (inputs s).challenge.size_toArray.trans (inputs t).challenge.size_toArray.symm

theorem Success.extract_public {l : Resources layout s} {k : Resources layout t}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    one.extractEvents = two.extractEvents := by
  have agree := (one.extractReady.dispatch l.geometry layout).public
    (two.extractReady.dispatch k.geometry layout) p
    (one.extractReady.length.trans two.extractReady.length.symm)
  exact one.extractRun.agree two.extractRun (p.hashBase layout) agree rfl

end Discv5.DeriveKeys.RISCV64
