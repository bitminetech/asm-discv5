import Requirements.Discv5ShellSockaddrX86_64
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

theorem shift_span {r : Region} (valid : r.Valid) {off width : Nat} (fit : off + width ≤ r.size) :
    Span r (r.base + BitVec.ofNat 64 off) width := by
  intro i bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem unchanged_between {s : Cpu} {m : Mem} {r : Region}
    (frame : Frame s m) (apart : r.Disjoint (outputRegion s)) :
    ∀ a, r.Contains a → m.read a = s.mem.read a := fun a inside => frame a (apart a inside)

theorem readN_from {m n : Mem} (a : Address) (width : Nat)
    (same : ∀ i < width, m.read (a + BitVec.ofNat 64 i) = n.read (a + BitVec.ofNat 64 i)) :
    m.readN a width = n.readN a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have byte : m.read a = n.read a := by
      have h := same 0 (by omega)
      change m.read (a + 0#64) = n.read (a + 0#64) at h
      rwa [BitVec.add_zero] at h
    have tail : m.readN (a+1) width = n.readN (a+1) width := by
      apply ih
      intro i fit
      change m.read ((a + 1#64) + BitVec.ofNat 64 i) = n.read ((a + 1#64) + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1+i) (by omega)
    simp only [Mem.readN, byte, tail]

theorem framed_write {s : Cpu} {m : Mem} (frame : Frame s m) (size : Size) (v : Address)
    (off : Nat) (fit : off + size.bytes ≤ 32) (valid : (outputRegion s).Valid) :
    Frame s (m.writeSize size (output s + BitVec.ofNat 64 off) v) := by
  intro a outside
  rw [Mem.writeSize, writeN_outside]
  · exact frame a outside
  · intro i atOffset eq
    exact outside (eq ▸ shift_span valid fit i atOffset)

theorem image_after {profile : Profile} {g : Grants} {s : Cpu} {m : Mem}
    (entry : Entry profile g s) (frame : Frame s m) : ImageLoaded profile s.rip m := by
  unfold ImageLoaded
  rw [← entry.image]
  unfold memoryImage
  apply List.map_congr_left
  intro i fit
  exact congrArg UInt8.ofBitVec (unchanged_between frame entry.codeApart _
    (offset_in entry.codeValid (List.mem_range.mp fit)))

theorem Completed.unique {profile : Profile} {base stop : Address}
    {s t u : Cpu} {events other : List Access}
    (first : Completed profile base stop s events t)
    (second : Completed profile base stop s other u) : t = u ∧ events = other := by
  induction first generalizing u other with
  | returned done =>
    cases second with
    | returned => exact ⟨rfl, rfl⟩
    | next _ away _ _ => exact False.elim (away done)
  | next _ away fetched _ ih =>
    cases second with
    | returned done => exact False.elim (away done)
    | next _ _ another tail =>
      rw [fetched] at another
      obtain rfl := Option.some.inj another
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

inductive Segment (profile : Profile) (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | nil (s : Cpu) : Segment profile base stop s [] s
  | next {s t : Cpu} {i : Instr} {events : List Access} :
      s.ms = none → s.rip ≠ stop → fetch profile base s = some i →
      Segment profile base stop (step i s) events t → Segment profile base stop s (observe s i :: events) t

theorem Segment.append {profile : Profile} {base stop : Address} {s t u : Cpu}
    {before after : List Access} (left : Segment profile base stop s before t)
    (right : Segment profile base stop t after u) : Segment profile base stop s (before ++ after) u := by
  induction left with
  | nil => exact right
  | next live away fetched _ ih => exact .next live away fetched (ih right)

theorem Segment.finish {profile : Profile} {base stop : Address} {s t : Cpu}
    {events : List Access} (path : Segment profile base stop s events t)
    (ret : t.rip = stop) : Completed profile base stop s events t := by
  induction path with
  | nil => exact .returned ret
  | next live away fetched _ ih => exact .next live away fetched (ih ret)

def sitePC (base : Address) (off : Nat) : Address := base + BitVec.ofNat 64 off

structure Cursor (profile : Profile) (s : Cpu) (off : Nat) (t : Cpu) : Prop where
  pc : t.rip = sitePC s.rip off
  live : t.ms = none
  frame : Frame s t.mem

abbrev Cursor.state {profile : Profile} {s t : Cpu} {off : Nat} (_ : Cursor profile s off t) : Cpu := t

/-- At each reachable address, the actual loaded suffix is decoded and
the selected instruction retires under the pinned machine semantics. -/
theorem retire {profile : Profile} {g : Grants} {s t u : Cpu} {off : Nat} {i : Instr}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (inside : off < profile.image.length)
    (position : off ∈ profile.offsets) (decoded : decode (profile.image.drop off) = some i)
    (transition : step i t = u) :
    Segment profile s.rip (continuation s) t [observe t i] u := by
  have away : t.rip ≠ continuation s := by
    intro same
    have h := offset_in entry.codeValid inside
    exact entry.returnOutside (same ▸ (cur.pc.symm ▸ h))
  have fetches : fetch profile s.rip t = some i := by
    unfold fetch
    rw [show (t.rip - s.rip).toNat = off by
      rw [cur.pc, sitePC, BitVec.add_comm s.rip, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have h := entry.codeValid; change s.rip.toNat + profile.image.length ≤ 2^64 at h; omega)]
    rw [if_pos position, image_after entry cur.frame]
    exact decoded
  exact .next cur.live away fetches (transition ▸ .nil _)

end Discv5.ShellSockaddr.X86_64
