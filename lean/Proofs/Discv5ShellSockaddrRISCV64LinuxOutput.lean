import Proofs.Discv5ShellSockaddrRISCV64LinuxContract

namespace Discv5.ShellSockaddr.RISCV64.Linux

open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSimpArgs false

private theorem offsets_ne {base : Address} {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro eq
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at values
  exact ne values

private theorem get_writeRAM (s : Machine) (p : Address) (width i : Nat) (bytes : BitVec (8 * width))
    (inside : i < width) (narrow : width ≤ 8) :
    (writeRAM s p width bytes).mem[(p + BitVec.ofNat 64 i).toNat]? =
      some ((bytes >>> (8 * i)).setWidth 8) := by
  unfold writeRAM
  change ((List.range width).foldl _ s.mem)[(p + BitVec.ofNat 64 i).toNat]? = _
  have listed : i ∈ List.range width := List.mem_range.mpr inside
  have small (j : Nat) (member : j ∈ List.range width) : j < 2^64 := by
    have h := List.mem_range.mp member
    omega
  have unique := List.nodup_range (n := width)
  generalize eq : List.range width = indices at listed small unique ⊢
  clear eq inside narrow
  induction indices generalizing s with
  | nil => simp at listed
  | cons j rest ih =>
    simp only [List.foldl_cons]
    let atIndex := fun k => (p + BitVec.ofNat 64 k).toNat
    let b := fun k => (bytes >>> (8 * k)).setWidth 8
    let next : Machine := {s with mem := s.mem.insert (atIndex j) (b j)}
    have tailSmall := fun k member => small k (List.mem_cons_of_mem j member)
    by_cases first : j = i
    · subst j
      have notTail := (List.nodup_cons.mp unique).1
      have same (k : Nat) (member : k ∈ rest) : atIndex k ≠ atIndex i :=
        fun equal => offsets_ne (tailSmall k member) (small i (List.mem_cons_self ..))
          (fun eq => notTail (eq ▸ member)) (BitVec.eq_of_toNat_eq equal)
      have unchanged : ∀ (ls : List Nat) (current : Machine),
          (∀ k ∈ ls, atIndex k ≠ atIndex i) →
          ((ls.foldl (fun mem k => mem.insert (atIndex k) (b k)) current.mem)[atIndex i]?) =
            current.mem[atIndex i]? := by
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons k ks recur =>
          intro current apart
          let after : Machine := {current with mem := current.mem.insert (atIndex k) (b k)}
          refine (recur after (fun n member => apart n (List.mem_cons_of_mem k member))).trans ?_
          change (current.mem.insert (atIndex k) (b k))[atIndex i]? = _
          rw [Std.ExtHashMap.getElem?_insert, if_neg (fun h => apart k (List.mem_cons_self ..) (beq_iff_eq.mp h))]
      refine (unchanged rest next same).trans ?_
      change (s.mem.insert (atIndex i) (b i))[atIndex i]? = _
      rw [Std.ExtHashMap.getElem?_insert, if_pos (beq_self_eq_true _)]
    · have tailListed := (List.mem_cons.mp listed).resolve_left (Ne.symm first)
      exact ih next tailListed tailSmall (List.nodup_cons.mp unique).2

def writeOutput (place : Placement) (m : Machine) (dst : Address) (off w : Nat)
    (bytes : BitVec (8 * w)) : Machine :=
  writeRAM m (place.backing (dst + BitVec.ofNat 64 off)) w bytes

private theorem storeByte {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (off w : Nat) (fits : off + w ≤ 32) (size : w = 2 ∨ w = 4 ∨ w = 8) (aligned : off % w = 0)
    (bytes : BitVec (8 * w)) (j : Nat) (inside : j < w) :
    (outputView place (writeOutput place s (destination initial) off w bytes)).byteAt
      (destination initial + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = (bytes >>> (8 * j)).setWidth 8 := by
  have grant := writeAllowed entry off w fits size aligned bytes
  have cont := entry.boundary.storeContiguous _ w size grant.2.1 grant.2.2 j inside
  unfold outputView writeOutput
  simp only
  rw [cont, get_writeRAM s _ _ j bytes inside (by rcases size with rfl | rfl | rfl <;> decide)]
  rfl

private theorem storeByteOther {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (off w : Nat) (fits : off + w ≤ 32) (size : w = 2 ∨ w = 4 ∨ w = 8) (aligned : off % w = 0)
    (bytes : BitVec (8 * w)) (i : Nat) (inside : i < 32) (apart : ∀ j < w, i ≠ off + j) :
    (outputView place (writeOutput place s (destination initial) off w bytes)).byteAt
      (destination initial + BitVec.ofNat 64 i) =
    (outputView place s).byteAt (destination initial + BitVec.ofNat 64 i) := by
  have grant := writeAllowed entry off w fits size aligned bytes
  have own : (output (destination initial)).Contains (destination initial + BitVec.ofNat 64 i) :=
    offset_in_region entry.outputExtent inside
  have avoid (j : Nat) (fit : j < w) :
      place.backing (destination initial + BitVec.ofNat 64 i) ≠
        place.backing (destination initial + BitVec.ofNat 64 off) + BitVec.ofNat 64 j := by
    rw [← entry.boundary.storeContiguous _ w size grant.2.1 grant.2.2 j fit]
    apply Ne.symm
    apply entry.boundary.noAlias _ _ (grant.2.2 j fit) (Or.inr own)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offsets_ne (by omega) (by omega) (Ne.symm (apart j fit))
  unfold outputView writeOutput
  simp only
  rw [writeRAM_outside s _ _ _ bytes avoid]

structure Write where
  offset : Nat
  width : Nat
  data : BitVec (8 * width)

def Write.granted (w : Write) : Prop :=
  w.offset + w.width ≤ 32 ∧ (w.width = 2 ∨ w.width = 4 ∨ w.width = 8) ∧ w.offset % w.width = 0

def Write.apply (place : Placement) (dst : Address) (s : Machine) (w : Write) : Machine :=
  writeOutput place s dst w.offset w.width w.data

def Write.byte (i : Nat) (previous : BitVec 8) (w : Write) : BitVec 8 :=
  if w.offset ≤ i ∧ i < w.offset + w.width then (w.data >>> (8 * (i - w.offset))).setWidth 8 else previous

def zeroPlan : List Write :=
  [⟨0,8,0⟩, ⟨8,8,0⟩, ⟨16,8,0⟩, ⟨24,8,0⟩]

def writePlan (family : Address) (f : Fields) : List Write :=
  zeroPlan ++
    if family = 4#64 then
      if f.family = 4#64 then [⟨0,2,2⟩, ⟨2,2,swappedPort f.port⟩, ⟨4,4,f.ipv4⟩] else []
    else if family = 6#64 then
      [⟨0,2,10⟩, ⟨2,2,swappedPort f.port⟩] ++
        if f.family = 6#64 then [⟨8,8,f.ipv6Low⟩, ⟨16,8,f.ipv6High⟩]
        else if f.family = 4#64 then [⟨18,2,0xffff#16⟩, ⟨20,4,f.ipv4⟩] else []
    else []

theorem writeEvents_plan (place : Placement) (s : Machine) :
    writeEvents place s (programEvents place s) =
      (writePlan (socketFamily s) (fields place.mapping (source s))).foldl (Write.apply place (destination s)) s := by
  let family := socketFamily s
  let f := fields place.mapping (source s)
  change writeEvents place s (footprints (source s) (destination s) f (route family f.family)) =
    (writePlan family f).foldl (Write.apply place (destination s)) s
  by_cases s4 : family = 4#64 <;> by_cases s6 : family = 6#64 <;>
    by_cases t4 : f.family = 4#64 <;> by_cases t6 : f.family = 6#64
  all_goals
    simp [writePlan, zeroPlan, route, bad, s4, s6, t4, t6, footprints, storeAt, writeEvents,
      Store.commit, Write.apply, writeOutput]

private theorem writePlan_granted (family : Address) (f : Fields) :
    ∀ w ∈ writePlan family f, w.granted := by
  intro w member
  by_cases s4 : family = 4#64 <;> by_cases s6 : family = 6#64 <;>
    by_cases t4 : f.family = 4#64 <;> by_cases t6 : f.family = 6#64
  all_goals
    simp [writePlan, zeroPlan, s4, s6, t4, t6,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' rcases member with rfl | member
  all_goals simp [Write.granted]

private theorem exactWriteByte {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (item : Write) (valid : item.granted) (i : Nat) (inside : i < 32) :
    (outputView place (item.apply place (destination initial) s)).byteAt
      (destination initial + BitVec.ofNat 64 i) =
      item.byte i ((outputView place s).byteAt (destination initial + BitVec.ofNat 64 i)) := by
  obtain ⟨fits, size, align⟩ := valid
  unfold Write.apply Write.byte
  by_cases h : item.offset ≤ i ∧ i < item.offset + item.width
  · have whereByte : i = item.offset + (i - item.offset) := by omega
    rw [if_pos h]
    have fact := storeByte (s := s) entry item.offset item.width fits size align item.data
      (i - item.offset) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← whereByte] at fact
    exact fact
  · rw [if_neg h]
    exact storeByteOther entry item.offset item.width fits size align item.data i inside (by intro j fit; omega)

private theorem foldedByte {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (writes : List Write) (valid : ∀ w ∈ writes, w.granted) (i : Nat) (inside : i < 32) :
    (outputView place (writes.foldl (Write.apply place (destination initial)) s)).byteAt
      (destination initial + BitVec.ofNat 64 i) =
    writes.foldl (Write.byte i) ((outputView place s).byteAt (destination initial + BitVec.ofNat 64 i)) := by
  induction writes generalizing s with
  | nil => rfl
  | cons item tail ih =>
    simp only [List.foldl_cons]
    rw [ih (fun w member => valid w (List.mem_cons_of_mem _ member)),
      exactWriteByte entry item (valid _ (List.mem_cons_self ..)) i inside]

theorem nativeOutputByte {place : Placement} {s t : Machine} (entry : Entry place s)
    (run : VerifiedRun place s t) (i : Nat) (inside : i < 32) :
    let f := fields place.mapping (source s)
    (outputView place t).byteAt (destination s + BitVec.ofNat 64 i) =
      (writePlan (socketFamily s) f).foldl (Write.byte i)
        ((outputView place s).byteAt (destination s + BitVec.ofNat 64 i)) := by
  intro f
  have mem := run.memory
  rw [writeEvents_plan] at mem
  have bytes := foldedByte (s := s) entry (writePlan (socketFamily s) f) (writePlan_granted _ _) i inside
  unfold outputView at bytes ⊢
  rw [mem]
  exact bytes

end Discv5.ShellSockaddr.RISCV64.Linux
