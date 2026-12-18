import Proofs.Discv5DeriveKeysARM64Public

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.ARM64
open Crypto.HMACSHA256.ARM64
open Crypto.Reference (ByteList)

private theorem callee_public (base : Address) {s t : Arm64.State} {a b c d : ByteList}
    (same : EntryPublic s t a b c d) : EntryPublic (extractCallee base s) (extractCallee base t) a b c d := by
  refine ⟨rfl, congrArg (· - 16#64) same.sp, rfl, ?_, ?_, ?_, ?_,
    same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · simpa [extractCallee, Arm64.Reg.x0] using same.key
  · simpa [extractCallee, Arm64.Reg.x1] using same.message
  · simpa [extractCallee, Arm64.Reg.x2] using same.scratch
  · simpa [extractCallee, Arm64.Reg.x3] using same.mac

theorem Extraction.agree {other : Address} {c : ExtractInvocation base}
    {d : ExtractInvocation other} {xs ys : List Crypto.ARM64.Imported.InstructionObservation}
    (l : Extraction c u xs) (k : Extraction d v ys) (eq : base = other)
    (same : EntryPublic c.state d.state c.salt d.salt c.ikm d.ikm)
    (cap : c.capacity = d.capacity) : xs = ys := by
  subst other
  obtain ⟨first, rfl, traceA⟩ := l.trace
  obtain ⟨second, rfl, traceB⟩ := k.trace
  have right : EntryTrace base (extractCallee base d.state) d.salt d.ikm c.capacity second :=
    cap.symm ▸ traceB
  have inner := traceA.same_trace right (callee_public base same)
  simp only [ExtractInvocation.events, extractStack, same.sp, same.link, inner]

variable {t : State} {other : ByteArray}

theorem ExtractSite.public (l : ExtractSite layout s u secret) (k : ExtractSite layout t v other)
    (p : Public s t) (len : secret.size = other.size) :
    EntryPublic u v (salt (inputs s)) (salt (inputs t)) (ikm secret) (ikm other) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, len⟩
  · rw [l.pc, k.pc, p.pc]
  · rw [l.stack, k.stack, p.frame]
  · rw [l.link, k.link, Setup.link, Setup.link, p.pc]
  · rw [l.saltPtr, k.saltPtr, p.workspace]
  · rw [l.pointPtr, k.pointPtr, p.workspace]
  · rw [l.scratchPtr, k.scratchPtr, p.workspace]
  · rw [l.prkPtr, k.prkPtr, p.workspace]
  · exact (inputs s).challenge.size_toArray.trans (inputs t).challenge.size_toArray.symm

theorem Success.extract_public {l : Resources layout s} {k : Resources layout t}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    one.extractEvents = two.extractEvents := by
  have agree := (one.extractReady.dispatch l.geometry layout).public
    (two.extractReady.dispatch k.geometry layout) p
    (one.extractReady.length.trans two.extractReady.length.symm)
  exact one.extractRun.agree two.extractRun (p.hashBase layout) agree rfl

end Discv5.DeriveKeys.ARM64
