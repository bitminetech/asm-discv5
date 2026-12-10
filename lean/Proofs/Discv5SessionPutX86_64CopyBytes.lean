import Proofs.Discv5SessionPutX86_64StackBounds
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (readBytes readBytes_length)
set_option maxRecDepth 8000

theorem read_index (m : Mem) (base : Address) (n i : Nat) (fits : i < n) :
    (readBytes m base n)[i]'(by rwa [readBytes_length]) = m.read (base + BitVec.ofNat 64 i) := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      change (readBytes m (base + 1#64) n)[i]'(by rw [readBytes_length]; omega) = _
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem copied_index (before after : Mem) (source destination : Address) (n i : Nat)
    (fits : i < n) (copied : readBytes after destination n = Discv5.Copy.reference (readBytes before source n)) :
    after.read (destination + BitVec.ofNat 64 i) = before.read (source + BitVec.ofNat 64 i) := by
  have eq := congrArg (fun xs : List (BitVec 8) => xs[i]?) copied
  simp only [Discv5.Copy.reference] at eq
  have h1 : (readBytes after destination n)[i]? = some (after.read (destination + BitVec.ofNat 64 i)) := by
    rw [List.getElem?_eq_getElem (by simpa [readBytes_length] using fits), read_index _ _ _ _ fits]
  have h2 : (readBytes before source n)[i]? = some (before.read (source + BitVec.ofNat 64 i)) := by
    rw [List.getElem?_eq_getElem (by simpa [readBytes_length] using fits), read_index _ _ _ _ fits]
  rw [h1, h2, Option.some.injEq] at eq
  exact eq


theorem first_copied_byte (base : Address) (s t : Cpu) (i : Nat) (fits : i < 32)
    (copied : readBytes t.mem (firstCopyInput base s).regs.rdi 32 =
      Discv5.Copy.reference (readBytes (firstCopyInput base s).mem (firstCopyInput base s).regs.rsi 32)) :
    t.mem.read (s.regs.r14 + BitVec.ofNat 64 i) =
      (firstCopyInput base s).mem.read (s.regs.rbx + BitVec.ofNat 64 i) := by
  have h := copied_index (firstCopyInput base s).mem t.mem
    (firstCopyInput base s).regs.rsi (firstCopyInput base s).regs.rdi 32 i fits copied
  simpa [firstCopyInput, firstCopyReady, Regs.set] using h

theorem second_copied_byte (base : Address) (s t : Cpu) (i : Nat) (fits : i < 32)
    (copied : readBytes t.mem (secondCopyInput base s).regs.rdi 32 =
      Discv5.Copy.reference (readBytes (secondCopyInput base s).mem (secondCopyInput base s).regs.rsi 32)) :
    t.mem.read (s.regs.r14 + 32#64 + BitVec.ofNat 64 i) =
      (secondCopyInput base s).mem.read (s.regs.rbp + BitVec.ofNat 64 i) := by
  have h := copied_index (secondCopyInput base s).mem t.mem
    (secondCopyInput base s).regs.rsi (secondCopyInput base s).regs.rdi 32 i fits copied
  simpa [secondCopyInput, secondCopyReady, Regs.set] using h


theorem spill_apart_call (s : Cpu) (q : Address) (apart : SpillApart s q) :
    ∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j := by
  intro j hj
  have h := apart 7 (by decide) j hj
  have sp := (find_input_registers s).1
  simpa [Discv5.Bucket.X86_64.spillAddress, sp] using h

structure CopySources (s : Cpu) : Prop where
  id : ∀ i < 32, FindUntouched s (s.regs.rsi + BitVec.ofNat 64 i)
  endpoint : ∀ i < 32, FindUntouched s (s.regs.rdx + BitVec.ofNat 64 i)
  endpointFirst : ∀ i < 32, ¬(firstSlot s).Contains (s.regs.rdx + BitVec.ofNat 64 i)
  halves : ∀ i < 32, ¬(secondSlot s).Contains
    (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + BitVec.ofNat 64 i)
  firstCall : ∀ i < 32, ∀ j < 8,
    Discv5.SessionPut.ExpectedX86_64.selectedAddress s + BitVec.ofNat 64 i ≠
      (findInput s).regs.rsp + BitVec.ofNat 64 j

theorem copies_bytes_of_execution (s u v a w : Cpu) (source : CopySources s)
    (findFrame : Discv5.SessionFind.X86_64.Frame (findInput s) u.mem)
    (findMemory : v.mem = u.mem)
    (v14 : v.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s)
    (a14 : a.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s)
    (vbx : v.regs.rbx = s.regs.rsi) (abp : a.regs.rbp = s.regs.rdx)
    (vsp : v.regs.rsp = (findInput s).regs.rsp + 8#64)
    (asp : a.regs.rsp = (findInput s).regs.rsp + 8#64)
    (copied1 : readBytes a.mem (firstCopyInput s.rip v).regs.rdi 32 =
      Discv5.Copy.reference (readBytes (firstCopyInput s.rip v).mem (firstCopyInput s.rip v).regs.rsi 32))
    (copied2 : readBytes w.mem (secondCopyInput s.rip a).regs.rdi 32 =
      Discv5.Copy.reference (readBytes (secondCopyInput s.rip a).mem (secondCopyInput s.rip a).regs.rsi 32))
    (frame1 : ∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
      a.mem.read q = (firstCopyInput s.rip v).mem.read q)
    (frame2 : ∀ q, ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
      w.mem.read q = (secondCopyInput s.rip a).mem.read q) :
    (∀ i < 32, w.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)) ∧
    (∀ i < 32, w.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 32#64 + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rdx + BitVec.ofNat 64 i)) := by
  have stackV : v.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [vsp]; exact BitVec.add_sub_cancel _ _
  have stackA : a.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [asp]; exact BitVec.add_sub_cancel _ _
  have dest1 : Discv5.Copy.X86_64.destination (firstCopyInput s.rip v) = firstSlot s := by
    simp [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, firstSlot, Regs.set, v14]
  have dest2 : Discv5.Copy.X86_64.destination (secondCopyInput s.rip a) = secondSlot s := by
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, secondSlot, Regs.set, a14]
  constructor
  · intro i hi
    let q := Discv5.SessionPut.ExpectedX86_64.selectedAddress s + BitVec.ofNat 64 i
    have call := source.firstCall i hi
    rw [second_copy_final_read s.rip a w q frame2 (by simpa [dest2, q] using source.halves i hi)
      (by simpa [stackA, q] using call)]
    have h := first_copied_byte s.rip v a i hi copied1
    rw [v14, vbx] at h
    rw [h]
    rw [first_input_read_away s.rip v _ (by simpa [stackV] using spill_apart_call s _ (source.id i hi).1)]
    rw [findMemory, find_final_read s u _ findFrame (source.id i hi)]
  · intro i hi
    have h := second_copied_byte s.rip a w i hi copied2
    rw [a14, abp] at h
    rw [h]
    rw [second_input_read_away s.rip a _ (by simpa [stackA] using spill_apart_call s _ (source.endpoint i hi).1)]
    rw [first_copy_final_read s.rip v a _ frame1 (by simpa [dest1] using source.endpointFirst i hi)
      (by simpa [stackV] using spill_apart_call s _ (source.endpoint i hi).1)]
    rw [findMemory, find_final_read s u _ findFrame (source.endpoint i hi)]


theorem entry_copies_bytes {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : StagePolicy authority g1 g2 stop s) (source : CopySources s) :
    ∃ w events, Replay s.rip stop s events w ∧ Cursor s.rip (37 : Site) w ∧
      (∀ i < 32, w.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)) ∧
      (∀ i < 32, w.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 32#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rdx + BitVec.ofNat 64 i)) := by
  obtain ⟨u, v, a, w, events, child, firstTrace, secondTrace, run, findDone, findFrame, findMemory,
    done1, done2, cursor, selected, sp, r12, r13, r15, v14, a14, vbx, vbp, abp, vsp, asp,
    copied1, copied2, frame1, frame2, frame⟩ := selection_to_copies_from_entry p
  exact ⟨w, events, run, cursor,
    copies_bytes_of_execution s u v a w source findFrame findMemory v14 a14 vbx abp vsp asp
      copied1 copied2 frame1 frame2⟩

theorem tail_memory_frame (s : Cpu) (q : Address)
    (apart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ i < 8, q ≠ s.regs.r14 + off + BitVec.ofNat 64 i) :
    (tailMemory s).read q = s.mem.read q := by
  unfold tailMemory Mem.writeSize
  simp only [Size.bytes]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8 (apart 64#64 (by simp)),
      Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8 (apart 104#64 (by simp)),
      Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8 (apart 96#64 (by simp)),
      Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8 (apart 88#64 (by simp)),
      Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8 (apart 80#64 (by simp)),
      Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8 (apart 72#64 (by simp))]



theorem tail_marker_byte (s : Cpu) (i : Nat) (hi : i < 8) :
    (tailMemory s).read (s.regs.r14 + 64#64 + BitVec.ofNat 64 i) =
      Discv5.SessionPut.scalarByte
        (Discv5.SessionPut.saturatedMarker (s.mem.readSize .q (s.regs.r15 + 24#64))) i := by
  unfold tailMemory Mem.writeSize
  simp only [Size.bytes]
  rw [Discv5.Bucket.X86_64.read_written_byte _ _ _ 8 i hi (by decide)]
  rfl



private theorem offset_toNat (off : Address) (i : Nat) (fit : off.toNat + i < 2^64) :
    (off + BitVec.ofNat 64 i).toNat = off.toNat + i := by
  have small : i < 2^64 := by omega
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [BitVec.toNat_add_of_lt (by rwa [index]), index]

private theorem cancel_offset_base {base x y : Address} (h : base + x = base + y) :
    x = y := by
  have same := congrArg (· - base) h
  simpa only [BitVec.add_comm base, BitVec.add_sub_cancel] using same

theorem slot_words_apart (base off other : Address) (i j : Nat) (hi : i < 8) (hj : j < 8)
    (inoff : off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64])
    (inother : other ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64])
    (different : off ≠ other) :
    base + off + BitVec.ofNat 64 i ≠ base + other + BitVec.ofNat 64 j := by
  have smallOff : off.toNat ≤ 104 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inoff
    rcases inoff with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have smallOther : other.toNat ≤ 104 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inother
    rcases inother with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro same
  have offsets := congrArg BitVec.toNat (cancel_offset_base (by
    simpa only [BitVec.add_assoc] using same))
  rw [offset_toNat off i (by omega), offset_toNat other j (by omega)] at offsets
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inoff inother
  rcases inoff with a | a | a | a | a | a <;>
    rcases inother with b | b | b | b | b | b <;>
    subst off <;> subst other
  all_goals first | contradiction | simp only [BitVec.toNat_ofNat] at offsets <;> omega


theorem scalar_read_byte (m : Mem) (base : Address) (i : Nat) (hi : i < 8) :
    Discv5.SessionPut.scalarByte (m.readSize .q base) i = m.read (base + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold Discv5.SessionPut.scalarByte
  change ((m.readN base 8 >>> (8 * i)).setWidth 8).getLsbD j = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [hj, decide_true, Bool.true_and]
  simpa [Nat.add_comm] using Discv5.Bucket.X86_64.readN_bit m base 8 i j hi hj (by omega)

theorem tail_key72_byte (s : Cpu) (i : Nat) (hi : i < 8) :
    (tailMemory s).read (s.regs.r14 + 72#64 + BitVec.ofNat 64 i) =
      Discv5.SessionPut.scalarByte (s.mem.readSize .q (s.regs.r12)) i := by
  unfold tailMemory Mem.writeSize
  simp only [Size.bytes]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 72#64 64#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 72#64 104#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 72#64 96#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 72#64 88#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 72#64 80#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.read_written_byte _ _ _ 8 i hi (by decide)]
  rfl

theorem tail_key80_byte (s : Cpu) (i : Nat) (hi : i < 8) :
    (tailMemory s).read (s.regs.r14 + 80#64 + BitVec.ofNat 64 i) =
      Discv5.SessionPut.scalarByte (s.mem.readSize .q (s.regs.r12 + 8#64)) i := by
  unfold tailMemory Mem.writeSize
  simp only [Size.bytes]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 80#64 64#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 80#64 104#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 80#64 96#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 80#64 88#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.read_written_byte _ _ _ 8 i hi (by decide)]
  rfl

theorem tail_key88_byte (s : Cpu) (i : Nat) (hi : i < 8) :
    (tailMemory s).read (s.regs.r14 + 88#64 + BitVec.ofNat 64 i) =
      Discv5.SessionPut.scalarByte (s.mem.readSize .q (s.regs.r13)) i := by
  unfold tailMemory Mem.writeSize
  simp only [Size.bytes]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 88#64 64#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 88#64 104#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 88#64 96#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.read_written_byte _ _ _ 8 i hi (by decide)]
  rfl

theorem tail_key96_byte (s : Cpu) (i : Nat) (hi : i < 8) :
    (tailMemory s).read (s.regs.r14 + 96#64 + BitVec.ofNat 64 i) =
      Discv5.SessionPut.scalarByte (s.mem.readSize .q (s.regs.r13 + 8#64)) i := by
  unfold tailMemory Mem.writeSize
  simp only [Size.bytes]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 96#64 64#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8
    (fun j hj => slot_words_apart s.regs.r14 96#64 104#64 i j hi hj (by simp) (by simp) (by decide))]
  rw [Discv5.Bucket.X86_64.read_written_byte _ _ _ 8 i hi (by decide)]
  rfl

theorem tail_counter_byte (s : Cpu) (i : Nat) (hi : i < 8) :
    (tailMemory s).read (s.regs.r14 + 104#64 + BitVec.ofNat 64 i) = 0#8 := by
  have apart : ∀ j < 8, s.regs.r14 + 104#64 + BitVec.ofNat 64 i ≠
      s.regs.r14 + 64#64 + BitVec.ofNat 64 j := by
    intro j hj
    exact slot_words_apart _ _ _ _ _ hi hj (by simp) (by simp) (by decide)
  unfold tailMemory Mem.writeSize
  simp only [Size.bytes]
  rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 8 apart,
    Discv5.Bucket.X86_64.read_written_byte _ _ _ 8 i hi (by decide)]
  simp

structure CopiedTailApart (s : Cpu) : Prop where
  first : ∀ i < 32, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
    Discv5.SessionPut.ExpectedX86_64.selectedAddress s + BitVec.ofNat 64 i ≠
      Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off + BitVec.ofNat 64 j
  second : ∀ i < 32, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
    Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 32#64 + BitVec.ofNat 64 i ≠
      Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off + BitVec.ofNat 64 j


theorem offsets_apart (base : Address) (i j : Nat) (hi : i < 64) (hj : j < 8)
    (off : Address) (inList : off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64]) :
    base + BitVec.ofNat 64 i ≠ base + off + BitVec.ofNat 64 j := by
  intro equal
  have bounds : 64 ≤ off.toNat ∧ off.toNat ≤ 104 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offsets := congrArg BitVec.toNat (cancel_offset_base (by
    simpa only [BitVec.add_assoc] using equal))
  rw [index, offset_toNat off j (by omega)] at offsets
  omega

theorem copied_tail_apart (s : Cpu) : CopiedTailApart s := by
  constructor
  · intro i hi off inList j hj
    exact offsets_apart _ i j (by omega) hj off inList
  · intro i hi off inList j hj
    have h := offsets_apart (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)
      (32 + i) j (by omega) hj off inList
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using h

structure ClockSource (s : Cpu) : Prop where
  untouched : ∀ i < 8, FindUntouched s (s.regs.rdi + 24#64 + BitVec.ofNat 64 i)
  first : ∀ i < 8, ¬(firstSlot s).Contains (s.regs.rdi + 24#64 + BitVec.ofNat 64 i)
  second : ∀ i < 8, ¬(secondSlot s).Contains (s.regs.rdi + 24#64 + BitVec.ofNat 64 i)

structure KeySources (s : Cpu) : Prop where
  untouched : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
    ∀ i < 8, FindUntouched s (src + BitVec.ofNat 64 i)
  first : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
    ∀ i < 8, ¬(firstSlot s).Contains (src + BitVec.ofNat 64 i)
  second : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
    ∀ i < 8, ¬(secondSlot s).Contains (src + BitVec.ofNat 64 i)


structure FrameRegions (s : Cpu) : Prop where
  findStack : ∀ q, ¬(Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains q →
    ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q
  spills : ∀ q, ¬(Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains q → SpillApart s q
  call : ∀ q, ¬(Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains q →
    ∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j
  first : ∀ q, ¬(Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains q → ¬(firstSlot s).Contains q
  second : ∀ q, ¬(Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains q → ¬(secondSlot s).Contains q
  tail : ∀ q, ¬(Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains q →
    ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      q ≠ Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off + BitVec.ofNat 64 j

theorem entry_return_copied_bytes {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s) (keys : KeySources s) (regions : FrameRegions s) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      t.regs.rax = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      (∀ i < 32, t.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)) ∧
      (∀ i < 32, t.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 32#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rdx + BitVec.ofNat 64 i)) ∧
      (∀ i < 8, t.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 64#64 + BitVec.ofNat 64 i) =
        Discv5.SessionPut.scalarByte
          (Discv5.SessionPut.saturatedMarker (s.mem.readSize .q (s.regs.rdi + 24#64))) i) ∧
      (∀ i < 8, t.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 104#64 + BitVec.ofNat 64 i) = 0#8) ∧
      (∀ i < 8, t.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 72#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rcx + BitVec.ofNat 64 i)) ∧
      (∀ i < 8, t.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 80#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rcx + 8#64 + BitVec.ofNat 64 i)) ∧
      (∀ i < 8, t.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 88#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.r8 + BitVec.ofNat 64 i)) ∧
      (∀ i < 8, t.mem.read (Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 96#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.r8 + 8#64 + BitVec.ofNat 64 i)) ∧
      Discv5.SessionPut.ExpectedX86_64.Frame s t := by
  obtain ⟨u, v, a, w, t, events, child, firstTrace, secondTrace, run, findDone, findFrame, findMemory,
    done1, done2, pc, sp, result, finalMemory, selected, r12, r13, r15, v14, a14, vbx, vbp, abp, vsp, asp,
    copied1, copied2, frame1, frame2, frame⟩ := entry_to_normalized_return p
  have bytes := copies_bytes_of_execution s u v a w source findFrame findMemory v14 a14 vbx abp vsp asp
    copied1 copied2 frame1 frame2
  have apart := copied_tail_apart s
  have dest1 : Discv5.Copy.X86_64.destination (firstCopyInput s.rip v) = firstSlot s := by
    simp [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, firstSlot, Regs.set, v14]
  have dest2 : Discv5.Copy.X86_64.destination (secondCopyInput s.rip a) = secondSlot s := by
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, secondSlot, Regs.set, a14]
  have clockWord : w.mem.readSize .q (s.regs.rdi + 24#64) =
      s.mem.readSize .q (s.regs.rdi + 24#64) := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    have hi' : i < 8 := by simpa using hi
    rw [frame _ (clock.untouched i hi').2 (spill_apart_call s _ (clock.untouched i hi').1)
      (by simpa [dest1] using clock.first i hi') (by simpa [dest2] using clock.second i hi')]
    exact find_input_read_away s _ (clock.untouched i hi').1
  have keyWord (src : Address)
      (member : src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64]) :
      w.mem.readSize .q src = s.mem.readSize .q src := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    have hi' : i < 8 := by simpa using hi
    rw [frame _ (keys.untouched src member i hi').2 (spill_apart_call s _ (keys.untouched src member i hi').1)
      (by simpa [dest1] using keys.first src member i hi') (by simpa [dest2] using keys.second src member i hi')]
    exact find_input_read_away s _ (keys.untouched src member i hi').1
  refine ⟨t, events, run, pc, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [finalMemory, tail_memory_frame w _ (by simpa [selected] using apart.first i hi)]
    exact bytes.1 i hi
  · intro i hi
    rw [finalMemory, tail_memory_frame w _ (by simpa [selected] using apart.second i hi)]
    exact bytes.2 i hi
  · intro i hi
    rw [finalMemory]
    have h := tail_marker_byte w i hi
    simpa [selected, r15, clockWord] using h
  · intro i hi
    rw [finalMemory]
    simpa [selected] using tail_counter_byte w i hi
  · intro i hi
    rw [finalMemory]
    have h := tail_key72_byte w i hi
    rw [selected, r12, keyWord (s.regs.rcx) (by simp), scalar_read_byte _ _ i hi] at h
    exact h
  · intro i hi
    rw [finalMemory]
    have h := tail_key80_byte w i hi
    rw [selected, r12, keyWord (s.regs.rcx + 8#64) (by simp), scalar_read_byte _ _ i hi] at h
    exact h
  · intro i hi
    rw [finalMemory]
    have h := tail_key88_byte w i hi
    rw [selected, r13, keyWord (s.regs.r8) (by simp), scalar_read_byte _ _ i hi] at h
    exact h
  · intro i hi
    rw [finalMemory]
    have h := tail_key96_byte w i hi
    rw [selected, r13, keyWord (s.regs.r8 + 8#64) (by simp), scalar_read_byte _ _ i hi] at h
    exact h
  · intro q stack output
    rw [finalMemory, tail_memory_frame w q (by simpa [selected] using regions.tail q output)]
    rw [frame q (regions.findStack q stack) (regions.call q stack)
      (by simpa [dest1] using regions.first q output) (by simpa [dest2] using regions.second q output)]
    exact find_input_read_away s q (regions.spills q stack)

end Discv5.SessionPut.X86_64
