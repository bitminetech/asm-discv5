import Proofs.Discv5EntrySetARM64WriteCopy

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

structure WriteReady (initial s : State) (index : Nat) : Prop where
  pc : s.pc = sitePC initial.pc 61
  live : s.status = .Running
  frame : DataFrame initial s.mem
  aligned : s.sp.toNat % 16 = 0
  slot : s.readReg64 (.gpr 26) = slotAddress initial index
  key : s.readReg64 (.gpr 20) = (keyLoan initial).base
  keyLength : s.readReg64 (.gpr 21) = initial.readReg64 .x2
  value : s.readReg64 (.gpr 22) = (valueLoan initial).base
  valueLength : s.readReg64 (.gpr 23) = initial.readReg64 .x4

def installMemory (initial : State) (index : Nat) (m : Memory) : Memory :=
  let p := slotAddress initial index
  let withLengths := (m.write8 p (initial.readReg64 .x2 |>.truncate 8)).write8 (p + 1)
    (initial.readReg64 .x4 |>.truncate 8)
  let withKey := withLengths.writeBytes (p + 8) (Discv5.Copy.ARM64.readBytes initial.mem (keyLoan initial).base (keyLength initial))
  withKey.writeBytes (p + 24) (Discv5.Copy.ARM64.readBytes initial.mem (valueLoan initial).base (valueLength initial))

theorem stable_read_bytes {s t : Memory} (a : Address) (n : Nat)
    (same : ∀ i < n, t.cells (a + BitVec.ofNat 64 i) = s.cells (a + BitVec.ofNat 64 i)) :
    Discv5.Copy.ARM64.readBytes t a n = Discv5.Copy.ARM64.readBytes s a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have front := same 0 (by omega)
    have front : t.cells a = s.cells a := by simpa using front
    have tail : ∀ i < n, t.cells (a + 1#64 + BitVec.ofNat 64 i) = s.cells (a + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)
    have eq : t.read8 a = s.read8 a := by unfold Memory.read8; rw [front]
    change t.read8 a :: Discv5.Copy.ARM64.readBytes t (a + 1#64) n =
      s.read8 a :: Discv5.Copy.ARM64.readBytes s (a + 1#64) n
    rw [eq, ih (a + 1#64) tail]

theorem DataFrame.source_bytes {initial : State} {m : Memory} (entry : Entry initial)
    (frame : DataFrame initial m) (r : Region) (isInput : r = keyLoan initial ∨ r = valueLoan initial) :
    Discv5.Copy.ARM64.readBytes m r.base r.size = Discv5.Copy.ARM64.readBytes initial.mem r.base r.size := by
  apply stable_read_bytes
  intro i hi
  have readRegion : r ∈ readRegions initial := by rcases isInput with rfl | rfl <;> simp [readRegions]
  have under : r.Contains (r.base + BitVec.ofNat 64 i) :=
    Discv5.Bucket.ARM64.offset_in (entry.readValid r readRegion) hi
  have notStack := entry.stackApart r (by rcases isInput with rfl | rfl <;> simp) (r.base + BitVec.ofNat 64 i)
  have notTable := entry.tableApart r (by rcases isInput with rfl | rfl <;> simp) (r.base + BitVec.ofNat 64 i)
  exact frame.outside _ (fun hit => notStack hit under) (fun hit => notTable hit under)

def installTrace (s : State) (i : Nat) : List Event :=
  [.caller ⟨sitePC s.pc 61, none, some (slotAddress s i, 1)⟩,
   .caller ⟨sitePC s.pc 62, none, some (slotAddress s i+1, 1)⟩] ++
  ([63,64,65,66].map (marked s)) ++
  (Discv5.Copy.ARM64.callTrace (copyPC s.pc) (slotAddress s i+8) (keyLoan s).base (keyLength s)).map Event.copy ++
  ([67,68,69,70].map (marked s)) ++
  (Discv5.Copy.ARM64.callTrace (copyPC s.pc) (slotAddress s i+24) (valueLoan s).base (valueLength s)).map Event.copy

theorem write_slot {initial s : State} (copy : CheckedCopy) (entry : Entry initial)
    {i : Nat} (fit : i < capacity) (ready : WriteReady initial s i) :
    ∃ t events, Replay initial.pc (continuation initial) s events t ∧
      t.pc = sitePC initial.pc 71 ∧ t.status = .Running ∧
      t.mem = installMemory initial i s.mem ∧ DataFrame initial t.mem ∧ t.sp = s.sp ∧ events = installTrace initial i := by
  obtain ⟨lengthRun, lengthFrame⟩ := write_lengths entry ready.frame ready.live ready.pc fit ready.slot
  let withLengths := storeAt s (lengthMemory s) (sitePC initial.pc 63)
  let k := copyArgs initial.pc withLengths 20 21 8 64 65 66
  have upper := key_args (s := withLengths) entry (lengthFrame.caller_image entry) ready.live rfl
  have ka : CopyAuthority initial k := lengthFrame.copy_authority entry ready.live ready.aligned
  have kd : Discv5.Copy.ARM64.destination k = (slotRegion initial i keyOffset (keyLength initial)).base := by
    change s.readReg64 (.gpr 26) + 8#64 = _
    rw [ready.slot, slot_region_base]
    rfl
  have ks : Discv5.Copy.ARM64.source k = (keyLoan initial).base := ready.key
  have kn : Discv5.Copy.ARM64.size k = keyLength initial := congrArg BitVec.toNat ready.keyLength
  have kl := key_loan entry ka fit ⟨ks, kd, kn⟩
  have keyBound : keyOffset + keyLength initial ≤ slotSize := by
    have room := entry.keySize.2
    change keyLength initial ≤ 16 at room
    change 8 + keyLength initial ≤ 96
    omega
  have keyWrites (j : Nat) (inside : j < Discv5.Copy.ARM64.size k) :
      (table initial).Contains (Discv5.Copy.ARM64.destination k + BitVec.ofNat 64 j) := by
    rw [kd, kn] at *
    exact slot_subset entry fit keyBound ⟨j, inside, rfl⟩
  obtain ⟨v, kTrace, keyCopy, vPC, vLive, vMem, keyFrame, vSP, traceK, kKept⟩ :=
    transfer_payload (s := k) copy entry lengthFrame ready.live (site := 66) (next := 67)
      (.inr (.inl rfl)) rfl (site_add _ _ _ _ (by decide)) kl keyWrites
  let av := copyArgs initial.pc v 22 23 24 68 69 70
  have afterKey := value_args entry (keyFrame.caller_image entry) vLive vPC
  have vAligned : v.sp.toNat % 16 = 0 := by rw [vSP]; exact ready.aligned
  have va : CopyAuthority initial av := keyFrame.copy_authority entry vLive vAligned
  have vd : Discv5.Copy.ARM64.destination av = (slotRegion initial i valueOffset (valueLength initial)).base := by
    change v.readReg64 (.gpr 26) + 24#64 = _
    rw [kKept 26 (by decide) (by decide)]
    change s.readReg64 (.gpr 26) + 24#64 = _
    rw [ready.slot, slot_region_base]
    rfl
  have vs : Discv5.Copy.ARM64.source av = (valueLoan initial).base :=
    (kKept 22 (by decide) (by decide)).trans ready.value
  have vn : Discv5.Copy.ARM64.size av = valueLength initial :=
    congrArg BitVec.toNat ((kKept 23 (by decide) (by decide)).trans ready.valueLength)
  have vl := value_loan entry va fit ⟨vs, vd, vn⟩
  have valueBound : valueOffset + valueLength initial ≤ slotSize := by
    have room := entry.valueSize
    change valueLength initial ≤ 64 at room
    change 24 + valueLength initial ≤ 96
    omega
  have valueWrites (j : Nat) (inside : j < Discv5.Copy.ARM64.size av) :
      (table initial).Contains (Discv5.Copy.ARM64.destination av + BitVec.ofNat 64 j) := by
    rw [vd, vn] at *
    exact slot_subset entry fit valueBound ⟨j, inside, rfl⟩
  obtain ⟨t, vTrace, valueCopy, tPC, tLive, tMem, tFrame, tSP, traceV, _⟩ :=
    transfer_payload (s := av) copy entry keyFrame vLive (site := 70) (next := 71)
      (.inr (.inr rfl)) rfl (site_add _ _ _ _ (by decide)) vl valueWrites
  have copyKey := lengthFrame.source_bytes entry (keyLoan initial) (.inl rfl)
  have copyValue := keyFrame.source_bytes entry (valueLoan initial) (.inr rfl)
  change v.mem = (lengthMemory s).writeBytes (Discv5.Copy.ARM64.destination k)
    (Discv5.Copy.ARM64.readBytes (lengthMemory s) (Discv5.Copy.ARM64.source k) (Discv5.Copy.ARM64.size k)) at vMem
  change t.mem = v.mem.writeBytes (Discv5.Copy.ARM64.destination av)
    (Discv5.Copy.ARM64.readBytes v.mem (Discv5.Copy.ARM64.source av) (Discv5.Copy.ARM64.size av)) at tMem
  rw [kd, ks, kn, slot_region_base] at vMem
  rw [vd, vs, vn, slot_region_base] at tMem
  have keyBytes : Discv5.Copy.ARM64.readBytes (lengthMemory s) (keyLoan initial).base (keyLength initial) =
      Discv5.Copy.ARM64.readBytes initial.mem (keyLoan initial).base (keyLength initial) := copyKey
  have valBytes : Discv5.Copy.ARM64.readBytes v.mem (valueLoan initial).base (valueLength initial) =
      Discv5.Copy.ARM64.readBytes initial.mem (valueLoan initial).base (valueLength initial) := copyValue
  rw [keyBytes] at vMem
  rw [valBytes, vMem] at tMem
  have lengths : lengthMemory s =
      (s.mem.write8 (slotAddress initial i) ((initial.readReg64 .x2).truncate 8)).write8 (slotAddress initial i + 1)
        ((initial.readReg64 .x4).truncate 8) := by
    unfold lengthMemory
    rw [ready.slot, ready.keyLength, ready.valueLength]
  rw [lengths] at tMem
  refine ⟨t, _, lengthRun.append (upper.append (keyCopy.append (afterKey.append valueCopy))),
    tPC, tLive, tMem, tFrame, tSP.trans vSP, ?_⟩
  unfold installTrace
  rw [traceK, traceV, kd, ks, kn, vd, vs, vn]
  have keyBase : (slotRegion initial i keyOffset (keyLength initial)).base = slotAddress initial i + 8 := slot_region_base initial i keyOffset (keyLength initial)
  have valueBase : (slotRegion initial i valueOffset (valueLength initial)).base = slotAddress initial i + 24 := slot_region_base initial i valueOffset (valueLength initial)
  rw [keyBase, valueBase]
  simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

end Discv5.EntrySet.ARM64
