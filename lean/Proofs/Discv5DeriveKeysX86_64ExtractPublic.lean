import Proofs.Discv5DeriveKeysX86_64Public

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

open Crypto.HKDFSHA256.X86_64
open Crypto.HMACSHA256.X86_64
open Crypto.Reference (ByteList)

private theorem callee_public (base : Val) {s t : Cpu} {saltA saltB ikmA ikmB : ByteList}
    (l : s.ms = none) (r : t.ms = none) (same : EntryPublic s t saltA saltB ikmA ikmB) :
    EntryPublic (extractCallee base s) (extractCallee base t) saltA saltB ikmA ikmB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · rw [extractCallee_stack base s l, extractCallee_stack base t r, same.stack]
  · rw [extractCallee_reg base s .rdi (by decide) l, extractCallee_reg base t .rdi (by decide) r, same.key]
  · rw [extractCallee_reg base s .rsi (by decide) l, extractCallee_reg base t .rsi (by decide) r, same.message]
  · rw [extractCallee_reg base s .rdx (by decide) l, extractCallee_reg base t .rdx (by decide) r, same.scratch]
  · rw [extractCallee_reg base s .rcx (by decide) l, extractCallee_reg base t .rcx (by decide) r, same.output]

theorem Extraction.agree {other : Address} {c : ExtractInvocation base}
    {d : ExtractInvocation other} {xs ys : List Crypto.X86_64.Event}
    (l : Extraction c u xs) (k : Extraction d v ys) (eq : base = other)
    (same : EntryPublic c.state d.state c.salt d.salt c.ikm d.ikm)
    (cap : c.capacity = d.capacity) : xs = ys := by
  subst other
  have inner := entry_native_events_equal (base := base) (capacity := c.capacity)
    (callee_public base c.caller.live d.caller.live same)
  rw [l.trace, k.trace]
  simp only [ExtractInvocation.events, same.stack, inner, ← cap]

variable {t : Cpu} {other : ByteArray} {b : Authority}

theorem ExtractSite.public (l : ExtractSite layout s u secret) (k : ExtractSite layout t v other)
    (p : Public s t) (len : secret.size = other.size) :
    EntryPublic u v (salt (inputs s)) (salt (inputs t)) (ikm secret) (ikm other) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, len⟩
  · rw [l.stack, k.stack, p.frame]
  · rw [l.saltPtr, k.saltPtr, p.workspace]
  · rw [l.pointPtr, k.pointPtr, p.workspace]
  · rw [l.scratchPtr, k.scratchPtr, p.workspace]
  · rw [l.prkPtr, k.prkPtr, p.workspace]
  · exact (inputs s).challenge.size_toArray.trans (inputs t).challenge.size_toArray.symm

theorem Success.extract_public {l : Resources layout s a} {k : Resources layout t b}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    one.extractEvents = two.extractEvents := by
  have agree := (one.extractReady.dispatch l.geometry layout).public
    (two.extractReady.dispatch k.geometry layout) p
    (one.extractReady.length.trans two.extractReady.length.symm)
  exact one.extractRun.agree two.extractRun (p.hashBase layout) agree rfl

end Discv5.DeriveKeys.X86_64
