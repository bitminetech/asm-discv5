import Proofs.Discv5ENREndpointRISCV64Contract
import Proofs.Discv5ENREndpoint

namespace Discv5.ENREndpoint.RISCV64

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

private theorem mapped_congr {a b : LinuxMapping} (p : Address) (n : Nat)
    (same : ∀ i < n, a.byteAt (p + BitVec.ofNat 64 i) = b.byteAt (p + BitVec.ofNat 64 i)) :
    mappedBytes a p n = mappedBytes b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : a.byteAt p = b.byteAt p := by simpa using same 0 (by omega)
    cases n with
    | zero => exact head
    | succ n =>
      have tail (i : Nat) (inside : i < n + 1) :
          a.byteAt (p + 1#64 + BitVec.ofNat 64 i) = b.byteAt (p + 1#64 + BitVec.ofNat 64 i) := by
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        exact same (1 + i) (by omega)
      rw [mappedBytes, mappedBytes, head, ih _ tail]

def endpointWord (place : Placement) (s : Machine) (a : Address) : Address :=
  mappedBytes (outputView place s) a 8

private theorem buildWord (place : Placement) (s : Machine) (a v : Address)
    (agreesBytes : ∀ i < 8,
      (outputView place s).byteAt (a + BitVec.ofNat 64 i) = (v >>> (8 * i)).setWidth 8) :
    endpointWord place s a = v := by
  let m := outputView place s
  have byte0 : m.byteAt a = v.setWidth 8 := by
    simpa only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] using agreesBytes 0 (by decide)
  have byte1 : m.byteAt (a + 1#64) = (v >>> (8 : Nat)).setWidth 8 := agreesBytes 1 (by decide)
  have byte2 : m.byteAt (a + (1#64 + (1#64))) = (v >>> (16 : Nat)).setWidth 8 := agreesBytes 2 (by decide)
  have byte3 : m.byteAt (a + (1#64 + (1#64 + (1#64)))) = (v >>> (24 : Nat)).setWidth 8 := agreesBytes 3 (by decide)
  have byte4 : m.byteAt (a + (1#64 + (1#64 + (1#64 + (1#64))))) = (v >>> (32 : Nat)).setWidth 8 := agreesBytes 4 (by decide)
  have byte5 : m.byteAt (a + (1#64 + (1#64 + (1#64 + (1#64 + (1#64)))))) = (v >>> (40 : Nat)).setWidth 8 := agreesBytes 5 (by decide)
  have byte6 : m.byteAt (a + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64))))))) = (v >>> (48 : Nat)).setWidth 8 := agreesBytes 6 (by decide)
  have byte7 : m.byteAt (a + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64)))))))) = (v >>> (56 : Nat)).setWidth 8 := agreesBytes 7 (by decide)
  change mappedBytes m a 8 = v
  simp only [mappedBytes, BitVec.add_assoc]
  rw [byte0, byte1, byte2, byte3, byte4, byte5, byte6, byte7]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  bv_decide

def writeOutput (place : Placement) (m : Machine) (dst : Address) (off w : Nat)
    (bytes : BitVec (8 * w)) : Machine :=
  writeRAM m (place.backing (dst + BitVec.ofNat 64 off)) w bytes

private theorem storeByte {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (off w : Nat) (fits : off + w ≤ 32) (size : w = 4 ∨ w = 8) (aligned : off % w = 0)
    (bytes : BitVec (8 * w)) (j : Nat) (inside : j < w) :
    (outputView place (writeOutput place s (destination initial) off w bytes)).byteAt
      (destination initial + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = (bytes >>> (8 * j)).setWidth 8 := by
  have grant := writeAllowed entry off w fits size aligned bytes
  have cont := entry.boundary.storeContiguous _ w size grant.2.1 grant.2.2 j inside
  unfold outputView writeOutput
  simp only
  rw [cont, get_writeRAM s _ _ j bytes inside (by rcases size with rfl | rfl <;> decide)]
  rfl

private theorem storeByteOther {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (off w : Nat) (fits : off + w ≤ 32) (size : w = 4 ∨ w = 8) (aligned : off % w = 0)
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

private theorem storeWord {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (off : Nat) (fit : off + 8 ≤ 32) (aligned : off % 8 = 0) (v : Address) :
    endpointWord place (writeOutput place s (destination initial) off 8 v)
      (destination initial + BitVec.ofNat 64 off) = v := by
  apply buildWord
  exact storeByte entry off 8 fit (Or.inr rfl) aligned v

private theorem otherWord {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (off wr w : Nat) (fit : off + 8 ≤ 32) (fits : wr + w ≤ 32)
    (size : w = 4 ∨ w = 8) (aligned : wr % w = 0) (v : BitVec (8 * w))
    (apart : off + 8 ≤ wr ∨ wr + w ≤ off) :
    endpointWord place (writeOutput place s (destination initial) wr w v)
      (destination initial + BitVec.ofNat 64 off) =
    endpointWord place s (destination initial + BitVec.ofNat 64 off) := by
  unfold endpointWord
  apply mapped_congr
  intro i good
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact storeByteOther entry wr w fits size aligned v (off + i) (by omega) (by omega)

private theorem highHalf {v : BitVec 32} {i : Nat} (hi : 4 ≤ i) :
    ((v.zeroExtend 64 >>> (8 * i)).setWidth 8) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit valid
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp [BitVec.getLsbD_of_ge v _ (by omega : 32 ≤ 8 * i + bit)]

private theorem lowHalf {v : BitVec 32} {i : Nat} (hi : i < 4) :
    ((v.zeroExtend 64 >>> (8 * i)).setWidth 8) = (v >>> (8 * i)).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit valid
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show 8 * i + bit < 64 by omega]

private theorem paddedWord {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (v : BitVec 32) (padding : ∀ i, 4 ≤ i → i < 8 →
      (outputView place s).byteAt (destination initial + 16#64 + BitVec.ofNat 64 i) = 0) :
    endpointWord place (writeOutput place s (destination initial) 16 4 v) (destination initial + 16#64) =
      v.zeroExtend 64 := by
  apply buildWord
  intro i hi
  by_cases low : i < 4
  · rw [storeByte entry 16 4 (by decide) (Or.inl rfl) (by decide) v i low, lowHalf low]
  · rw [highHalf (by omega : 4 ≤ i), BitVec.add_assoc, ← BitVec.ofNat_add,
      storeByteOther entry 16 4 (by decide) (Or.inl rfl) (by decide) v _ (by omega) (by omega),
      BitVec.ofNat_add, ← BitVec.add_assoc]
    exact padding i (by omega) hi

def clearOutput (place : Placement) (s : Machine) : Machine :=
  let p := destination s
  writeOutput place (writeOutput place (writeOutput place (writeOutput place s p 0 8 0) p 8 8 0)
    p 16 8 0) p 24 8 0

def finishIPv4 (place : Placement) (s : Machine) : Machine :=
  let p := destination s
  let f := fields place.mapping (source s)
  writeOutput place (writeOutput place (writeOutput place (clearOutput place s) p 0 8 f.port4)
    p 8 8 4) p 16 4 f.ip4

def finishIPv6 (place : Placement) (s : Machine) : Machine :=
  let p := destination s
  let f := fields place.mapping (source s)
  writeOutput place (writeOutput place (writeOutput place (writeOutput place (clearOutput place s)
    p 0 8 (selectedPort6 f)) p 8 8 6) p 16 8 f.ip6Low) p 24 8 f.ip6High

def rendered (place : Placement) (s : Machine) : Machine :=
  let f := fields place.mapping (source s)
  if accepts4 f then finishIPv4 place s else if accepts6 f then finishIPv6 place s else clearOutput place s

theorem written_rendered (place : Placement) (s : Machine) :
    writeEvents place s (programEvents place s) = rendered place s := by
  let f := fields place.mapping (source s)
  have accepted4 (r : RecordFields) : accepts4 r = (route4 r && (r.port4 != 0#64)) := by
    unfold accepts4 route4
    rw [flags4]
  change writeEvents place s (footprints (source s) (destination s) f (route f)) =
    (if accepts4 f then finishIPv4 place s else if accepts6 f then finishIPv6 place s else clearOutput place s)
  rw [accepted4]
  cases q4 : route4 f <;> cases q6 : f.presence[2] <;>
    cases spec : f.presence[3] <;> cases inherit : f.presence[1] <;>
    by_cases p4 : f.port4 = 0#64 <;> by_cases p6 : f.port6 = 0#64
  all_goals
    simp [route, tail6, portTail, q4, route6, q6, spec, inherit, p4, p6, accepts6, selectedPort6]
    simp [footprints, storeAt, writeEvents, Store.commit, clearOutput, finishIPv4, finishIPv6,
      writeOutput, f, selectedPort6, spec, inherit, p4, p6]

private theorem clearWord0 {place : Placement} {s : Machine} (entry : Entry place s) :
    endpointWord place (clearOutput place s) (destination s + BitVec.ofNat 64 0) = 0 := by
  unfold clearOutput
  rw [otherWord entry 0 24 8 (by decide) (by decide) (Or.inr rfl) (by decide) 0 (by decide),
    otherWord entry 0 16 8 (by decide) (by decide) (Or.inr rfl) (by decide) 0 (by decide),
    otherWord entry 0 8 8 (by decide) (by decide) (Or.inr rfl) (by decide) 0 (by decide)]
  exact storeWord entry 0 (by decide) (by decide) 0

private theorem clearWord8 {place : Placement} {s : Machine} (entry : Entry place s) :
    endpointWord place (clearOutput place s) (destination s + 8#64) = 0 := by
  unfold clearOutput
  rw [otherWord entry 8 24 8 (by decide) (by decide) (Or.inr rfl) (by decide) 0 (by decide),
    otherWord entry 8 16 8 (by decide) (by decide) (Or.inr rfl) (by decide) 0 (by decide)]
  exact storeWord entry 8 (by decide) (by decide) 0

private theorem clearWord16 {place : Placement} {s : Machine} (entry : Entry place s) :
    endpointWord place (clearOutput place s) (destination s + 16#64) = 0 := by
  unfold clearOutput
  rw [otherWord entry 16 24 8 (by decide) (by decide) (Or.inr rfl) (by decide) 0 (by decide)]
  exact storeWord entry 16 (by decide) (by decide) 0

private theorem clearWord24 {place : Placement} {s : Machine} (entry : Entry place s) :
    endpointWord place (clearOutput place s) (destination s + 24#64) = 0 :=
  storeWord entry 24 (by decide) (by decide) 0

private theorem clearRead {place : Placement} {s : Machine} (entry : Entry place s) :
    readEndpoint place (clearOutput place s) (destination s) = Endpoint.empty := by
  have h := clearWord0 entry
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  change (⟨endpointWord place _ _, endpointWord place _ _, endpointWord place _ _,
    endpointWord place _ _⟩ : Endpoint) = Endpoint.empty
  rw [h, clearWord8 entry, clearWord16 entry, clearWord24 entry]
  rfl

private theorem clearByte16 {place : Placement} {s : Machine} (entry : Entry place s)
    (i : Nat) (inside : i < 8) :
    (outputView place (clearOutput place s)).byteAt (destination s + 16#64 + BitVec.ofNat 64 i) = 0 := by
  have after := storeByte (s := writeOutput place (writeOutput place s (destination s) 0 8 0)
    (destination s) 8 8 0) entry 16 8 (by decide) (Or.inr rfl) (by decide) 0 i inside
  change (outputView place (clearOutput place s)).byteAt (destination s + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) = _
  unfold clearOutput
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    storeByteOther entry 24 8 (by decide) (Or.inr rfl) (by decide) 0 _ (by omega) (by omega),
    BitVec.ofNat_add, ← BitVec.add_assoc, after]
  simp

private theorem readFromWords (place : Placement) (s : Machine) (p : Address) (e : Endpoint)
    (word0 : endpointWord place s (p + BitVec.ofNat 64 0) = e.port)
    (word8 : endpointWord place s (p + 8#64) = e.family)
    (word16 : endpointWord place s (p + 16#64) = e.low)
    (word24 : endpointWord place s (p + 24#64) = e.high) : readEndpoint place s p = e := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at word0
  change (⟨endpointWord place s p, endpointWord place s (p + 8#64), endpointWord place s (p + 16#64),
    endpointWord place s (p + 24#64)⟩ : Endpoint) = e
  rw [word0, word8, word16, word24]

private theorem output4 {place : Placement} {s : Machine} (entry : Entry place s) :
    readEndpoint place (finishIPv4 place s) (destination s) =
      ⟨(fields place.mapping (source s)).port4, 4, (fields place.mapping (source s)).ip4.zeroExtend 64, 0⟩ := by
  let p := destination s
  let f := fields place.mapping (source s)
  let a := writeOutput place (clearOutput place s) p 0 8 f.port4
  let b := writeOutput place a p 8 8 4
  let c := writeOutput place b p 16 4 f.ip4
  change readEndpoint place c p = ⟨f.port4, 4, f.ip4.zeroExtend 64, 0⟩
  apply readFromWords
  · unfold c b
    rw [otherWord entry 0 16 4 (by decide) (by decide) (Or.inl rfl) (by decide) f.ip4 (by decide),
      otherWord entry 0 8 8 (by decide) (by decide) (Or.inr rfl) (by decide) 4 (by decide)]
    exact storeWord entry 0 (by decide) (by decide) f.port4
  · unfold c
    rw [otherWord entry 8 16 4 (by decide) (by decide) (Or.inl rfl) (by decide) f.ip4 (by decide)]
    exact storeWord entry 8 (by decide) (by decide) 4
  · unfold c
    apply paddedWord entry
    intro i lo hi
    change (outputView place b).byteAt (p + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) = _
    unfold b a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      storeByteOther entry 8 8 (by decide) (Or.inr rfl) (by decide) 4 _ (by omega) (by omega),
      storeByteOther entry 0 8 (by decide) (Or.inr rfl) (by decide) f.port4 _ (by omega) (by omega),
      BitVec.ofNat_add, ← BitVec.add_assoc]
    exact clearByte16 entry i hi
  · unfold c b a
    rw [otherWord entry 24 16 4 (by decide) (by decide) (Or.inl rfl) (by decide) f.ip4 (by decide),
      otherWord entry 24 8 8 (by decide) (by decide) (Or.inr rfl) (by decide) 4 (by decide),
      otherWord entry 24 0 8 (by decide) (by decide) (Or.inr rfl) (by decide) f.port4 (by decide)]
    exact clearWord24 entry

private theorem output6 {place : Placement} {s : Machine} (entry : Entry place s) :
    readEndpoint place (finishIPv6 place s) (destination s) =
      ⟨selectedPort6 (fields place.mapping (source s)), 6,
        (fields place.mapping (source s)).ip6Low, (fields place.mapping (source s)).ip6High⟩ := by
  let p := destination s
  let f := fields place.mapping (source s)
  let a := writeOutput place (clearOutput place s) p 0 8 (selectedPort6 f)
  let b := writeOutput place a p 8 8 6
  let c := writeOutput place b p 16 8 f.ip6Low
  let d := writeOutput place c p 24 8 f.ip6High
  change readEndpoint place d p = ⟨selectedPort6 f, 6, f.ip6Low, f.ip6High⟩
  apply readFromWords
  · unfold d c b
    rw [otherWord entry 0 24 8 (by decide) (by decide) (Or.inr rfl) (by decide) f.ip6High (by decide),
      otherWord entry 0 16 8 (by decide) (by decide) (Or.inr rfl) (by decide) f.ip6Low (by decide),
      otherWord entry 0 8 8 (by decide) (by decide) (Or.inr rfl) (by decide) 6 (by decide)]
    exact storeWord entry 0 (by decide) (by decide) (selectedPort6 f)
  · unfold d c
    rw [otherWord entry 8 24 8 (by decide) (by decide) (Or.inr rfl) (by decide) f.ip6High (by decide),
      otherWord entry 8 16 8 (by decide) (by decide) (Or.inr rfl) (by decide) f.ip6Low (by decide)]
    exact storeWord entry 8 (by decide) (by decide) 6
  · unfold d
    rw [otherWord entry 16 24 8 (by decide) (by decide) (Or.inr rfl) (by decide) f.ip6High (by decide)]
    exact storeWord entry 16 (by decide) (by decide) f.ip6Low
  · exact storeWord entry 24 (by decide) (by decide) f.ip6High

theorem rendered_reference {place : Placement} {s : Machine} (entry : Entry place s) :
    readEndpoint place (rendered place s) (destination s) = (reference (fields place.mapping (source s))).2 := by
  by_cases four : accepts4 (fields place.mapping (source s)) = true
  · simpa only [rendered, reference, if_pos four] using output4 entry
  · by_cases six : accepts6 (fields place.mapping (source s)) = true
    · simpa only [rendered, reference, if_neg four, if_pos six] using output6 entry
    · simpa only [rendered, reference, if_neg four, if_neg six] using clearRead entry

theorem readEndpoint_memory {place : Placement} {s t : Machine} (p : Address) (same : s.mem = t.mem) :
    readEndpoint place s p = readEndpoint place t p := by
  unfold readEndpoint outputView
  rw [same]

theorem finalOutput {place : Placement} {s t : Machine} (entry : Entry place s)
    (run : VerifiedRun place s t) :
    readEndpoint place t (destination s) = (reference (fields place.mapping (source s))).2 := by
  have memory := run.memory
  rw [written_rendered] at memory
  exact (readEndpoint_memory _ memory).trans (rendered_reference entry)

end Discv5.ENREndpoint.RISCV64
