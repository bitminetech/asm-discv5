import Proofs.Discv5ShellOpenX86_64MacOSFetch

namespace Discv5.ShellOpen.X86_64.MacOS

open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)

structure AccessWithin (s : Cpu) (obs : Discv5.Action.X86_64.Access) : Prop where
  reads : ∀ p n, obs.read = some (p,n) → ∀ i < n, Reads s (p + BitVec.ofNat 64 i)
  writes : ∀ p n, obs.write = some (p,n) → ∀ i < n, Writes s (p + BitVec.ofNat 64 i)

theorem AccessWithin.granted {g ep s} {obs : Discv5.Action.X86_64.Access}
    (entry : Entry g ep s) (inside : AccessWithin s obs) :
    (∀ p n, obs.read = some (p,n) → ∀ i < n,
      g.readable (p + BitVec.ofNat 64 i) ∧ canonical (p + BitVec.ofNat 64 i) = true) ∧
    (∀ p n, obs.write = some (p,n) → ∀ i < n,
      g.writable (p + BitVec.ofNat 64 i) ∧ canonical (p + BitVec.ofNat 64 i) = true) :=
  ⟨fun p n read i within => entry.readGrant _ (inside.reads p n read i within),
    fun p n write i within => entry.writeGrant _ (inside.writes p n write i within)⟩

def ReadsSpan (s : Cpu) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, Reads s (p + BitVec.ofNat 64 i)

def WritesSpan (s : Cpu) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, Writes s (p + BitVec.ofNat 64 i)

def FetchWithin (s : Cpu) (pc : Val) (n : Nat) : Prop :=
  ∀ i < n, Code s (pc + BitVec.ofNat 64 i)

def CallWithin (s : Cpu) : Discv5.ShellOpen.MacOS.Call → Prop
  | .errnoAddress | .socket .. | .close .. => True
  | .setOption _ _ _ ptr _ _ => ReadsSpan s ptr 4
  | .bind _ ptr len _ => ReadsSpan s ptr len.toNat
  | .name _ ptr len _ => WritesSpan s ptr 128 ∧ ReadsSpan s len 4 ∧ WritesSpan s len 4

def Observation.Within (s : Cpu) : Observation → Prop
  | .loader access | .user access | .sockaddr access | .endpoint access =>
    FetchWithin s access.pc access.width ∧ AccessWithin s access
  | .resolve pc stack slot cookie index => pc = host.resolver ∧ stack = s.regs.rsp - 224 ∧
      ReadsSpan s stack 16 ∧ WritesSpan s slot 8 ∧ cookie = key s.rip ∧
      ∃ op, slot = pointer s.rip op ∧ index = (route .pinned op).index
  | .native pc stack tls op call => pc = host.exportPC op ∧ stack = s.regs.rsp - 208 ∧
      ReadsSpan s stack 8 ∧ tls = host.tls ∧ WritesSpan s tls 4 ∧ CallWithin s call

def TraceWithin (s : Cpu) (trace : List Observation) : Prop :=
  ∀ obs ∈ trace, obs.Within s

theorem TraceWithin.append {s : Cpu} {a b : List Observation}
    (first : TraceWithin s a) (second : TraceWithin s b) : TraceWithin s (a ++ b) := by
  intro obs h
  rw [List.mem_append] at h
  exact h.elim (first obs) (second obs)

theorem TraceWithin.single {s : Cpu} {obs : Observation} (inside : obs.Within s) :
    TraceWithin s [obs] := by
  intro item contains
  simpa only [List.mem_singleton.mp contains] using inside

theorem AccessWithin.noData {s : Cpu} {obs : Access}
    (rd : obs.read = none) (wr : obs.write = none) : AccessWithin s obs := by
  constructor <;> simp_all

theorem AccessWithin.readOnly {s : Cpu} {obs : Access} {p : Val} {n : Nat}
    (rd : obs.read = some (p,n)) (wr : obs.write = none)
    (span : ReadsSpan s p n) : AccessWithin s obs := by
  constructor
  · intro a k r j fit
    rw [rd] at r
    cases r
    exact span j fit
  · simp [wr]

theorem AccessWithin.writeOnly {s : Cpu} {obs : Access} {p : Val} {n : Nat}
    (rd : obs.read = none) (wr : obs.write = some (p,n))
    (span : WritesSpan s p n) : AccessWithin s obs := by
  constructor
  · simp [rd]
  · intro a k w j fit
    rw [wr] at w
    cases w
    exact span j fit

theorem parent_fetch_within {g ep s p} (e : Entry g ep s)
    {slot : Slot} {length : Nat} (pc : p = pcAt s.rip slot)
    (fit : offsets[slot.val]! + length ≤ mainImage.length) : FetchWithin s p length := by
  intro i within
  subst p
  left
  rw [pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in e.codeValid (by change _ < mainImage.length; omega)

end Discv5.ShellOpen.X86_64.MacOS
